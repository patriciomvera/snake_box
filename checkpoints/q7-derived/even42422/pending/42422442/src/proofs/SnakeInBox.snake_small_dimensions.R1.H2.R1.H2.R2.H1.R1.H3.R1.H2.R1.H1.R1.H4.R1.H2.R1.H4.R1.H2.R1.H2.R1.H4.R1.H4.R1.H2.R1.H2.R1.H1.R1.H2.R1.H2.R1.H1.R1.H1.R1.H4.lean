import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 127556637229126) (lf 57349)) (node (lf 57728185999397) (lf 810727102998806544) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309039) (lf 8264961099116549947444) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 8707754992490189996044) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609028) (lf 878285499884830736) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511117) (lf 7379508360984463310872) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 1135012667535769664) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 882795691481792544) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 11543273516) (lf 1220755) (lf 1220755)) (node (lf 12282405043) (lf 98967321215016) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182758551622) (lf 8707493781512778776584) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577880279) (lf 7305658340891777351716) (lf 16577880279) (lf 16577880279))) (node (node (lf 35736342700049) (lf 1135019269370642508) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737953558553) (lf 112161729380396) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650887) (lf 108860778528776) (lf 16577650887) (lf 16577650887)) (node (lf 3277077) (lf 8781478938181588418608) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3473751) (lf 1153055658985029712) (lf 872488965)) (node (lf 101716168319113) (lf 8265006115321614434320) (lf 101716168319113) (lf 101716168319113)) (node (lf 140750441906352) (lf 9298077846437966217268) (lf 140750441906352) (lf 140750441906352)) (node (lf 15906709733) (lf 936830091722489876) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 1134996725959720976) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 8265006119719660945432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 138551887888456) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930598604) (lf 936845484885409824) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235091) (lf 918833290969448500) (lf 117108257235091) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 7822338313941447966760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 101553310987325458780586000) (lf 792708304429383688) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007731) (lf 1153022670682914852) (lf 1007731) (lf 1007731))) (node (node (lf 88255274378863047984037892) (lf 1008923975214694486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101717107974313) (lf 7084360467899201519662) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1153049057083326472) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 1153049059767681072) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 7181017131) (lf 117657408552976) (lf 7181017131) (lf 7181017131)) (node (lf 125907840344261) (lf 8265006136212335362102) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 9002758786880050085908) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401540) (lf 954870333587488792) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189365777) (lf 1134990677303214104) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388872717) (lf 14227767374) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 891820483057057824) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905049) (lf 12215148598) (lf 14429905049) (lf 14429905049)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 9002749773083725561864) (lf 14295916691) (lf 14295916691)) (node (lf 17249001711) (lf 96768163708966) (lf 17249001711) (lf 17249001711))) (node (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 499763) (lf 864786791201767470) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 1044912086343483404) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 1153035866164822072) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834057990151) (lf 9298113876334496874550) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108474212521) (lf 7674737328758622568468) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035244966473436856328) (lf 11274838056) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 97318524493969) (lf 9297933724652820332584) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306960662733) (lf 138553498501216) (lf 130306960662733) (lf 130306960662733)) (node (lf 112434676543674628493180980) (lf 1098992666072973344) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416393365) (lf 954873085252239432) (lf 12416393365) (lf 12416393365)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 1153018270757289992) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 114360350015526) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981531652258) (lf 7822176171160722800656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8389140541) (lf 1135002771931119662) (lf 8389140541) (lf 8389140541)) (node (lf 17181712592) (lf 7674638245168773726220) (lf 17181712592) (lf 17181712592)) (node (lf 3408193) (lf 8707800059272789360708) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 135253218738246) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 7084369458605781860368) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 7896071253637961613364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155211) (lf 819744752043212816) (lf 1155211) (lf 1155211)) (node (lf 130304812884109) (lf 7084369463003828371480) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845590604) (lf 1098968476816801824) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161436819) (lf 810743601377476654) (lf 14161436819) (lf 14161436819)) (node (lf 16308953267) (lf 8264961092519480180776) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 6124985639985762959368) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 9002758795676143108132) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625756967207516176400) (lf 1335374) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 3825655833) (lf 11543363628) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 114358336749576) (lf 761931) (lf 761931)) (node (lf 3490073) (lf 7674737344151785357360) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 17181802604) (lf 1409392645)) (node (lf 128105521225897) (lf 7822320286348798918672) (lf 128105521225897) (lf 128105521225897)) (node (lf 614467) (lf 12080234548) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1098959680723746836) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 878296495538143256) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 7822320290746845429784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249747592) (lf 1135019264605536332) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298226494919463764140) (lf 1098975073886666784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 954862082686738484) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 963862685006020648) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 936823494652723208) (lf 123709085556881) (lf 123709085556881)) (node (lf 14020088513050138345532) (lf 114360215797796) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95119098552453) (lf 15033172003) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107875993) (lf 98967723868206) (lf 101717107875993) (lf 101717107875993)) (node (lf 794717) (lf 81373255860236) (lf 794717) (lf 794717)) (node (lf 3309863) (lf 7305793459875714990136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 6715371531134182948888) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 918834384776822838) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 8707655917696434176020) (lf 15638257831) (lf 15638257831))) (node (node (lf 11678122122) (lf 10939990040) (lf 11678122122) (lf 11678122122)) (node (lf 35737416605737) (lf 117657945423896) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344237589254090412032012) (lf 15033172046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309182643) (lf 1062957271447273504) (lf 16309182643) (lf 16309182643))) (node (node (lf 117659959230610) (lf 954868679756505152) (lf 117659959230610) (lf 117659959230610)) (node (lf 9002857885867424759972) (lf 783720898397323308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (node (lf 2015470) (lf 7305739406784581795878) (lf 2015470) (lf 2015470))) (node (node (lf 56628540137479) (lf 684626313432203280) (lf 56628540137479) (lf 56628540137479)) (node (lf 516139) (lf 7527172397661583638574) (lf 516139) (lf 516139)) (node (lf 6376054863) (lf 6493992581253686394892) (lf 6376054863) (lf 6376054863)) (node (lf 3408183) (lf 8707908139066776682552) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014209028) (lf 3539321) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90673421238059478307651596) (lf 9297933715856727310360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 127553281785876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731940489) (lf 810742501865848876) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 7527055300772736909352) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886822541) (lf 1044925281758674980) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461493) (lf 15972810784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2214764557) (lf 13423370312) (lf 2214764557) (lf 2214764557)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 101164197019656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 9076734924254977064998) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 6641602564839673528336) (lf 22542605918217) (lf 22542605918217)) (node (lf 499757) (lf 9298113871936450363438) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 9002803818478277361676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 129755526299716) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 129756331606096) (lf 1597573)) (node (lf 101716705222823) (lf 7822239221555506102288) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806208974138999439392) (lf 7822320306140008218676) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7047258181) (lf 8707908114877520871436) (lf 7047258181) (lf 7047258181))) (node (node (lf 1663115) (lf 107212048023568) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 7896026202248525037592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 9298167925027583557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944442740780) (lf 882796790993436704) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1677893637) (lf 1008901984982138926) (lf 1677893637) (lf 1677893637)) (node (lf 31339638579221) (lf 864783492666884136) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412361) (lf 7674512142180183867400) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986815033) (lf 8560081973902582349860) (lf 7986815033) (lf 7986815033))) (node (node (lf 417827) (lf 138551552344142) (lf 417827) (lf 417827)) (node (lf 31339638497305) (lf 116559775957036) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007711) (lf 1153035862943596552) (lf 1007711) (lf 1007711)) (node (lf 3473693) (lf 8560226095687728234544) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 7822338300747308433424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 90169885884436) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 819744752580083736) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 7822338305145354944536) (lf 16040468655) (lf 16040468655)) (node (lf 15772262603) (lf 9298113888429124780108) (lf 15772262603) (lf 15772262603)) (node (lf 61029808201775) (lf 891813885987192864) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 954862087250813074) (lf 1008913530995081268) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 8265096200508301541416) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912656949392) (lf 1071931485487104008) (lf 114912656949392) (lf 114912656949392)) (node (lf 141304224719037) (lf 8707908128071660404772) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413499013) (lf 1135030262339436640) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288604825) (lf 7527091332868290822190) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369933) (lf 738667307118886924) (lf 8389369933) (lf 8389369933)) (node (lf 3506477) (lf 8781532985775163473976) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 8264898033328603856920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 112162400469046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 8707691946493453205524) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 1135014318682636312) (lf 44531361882121) (lf 44531361882121)) (node (lf 91880723694654925561987088) (lf 138548666662936) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912724082885) (lf 117661971955796) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679253) (lf 13288128544) (lf 7852679253) (lf 7852679253))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424645268) (lf 95669054717996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544200348022960848916) (lf 8781397851398063046664) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141304224555201) (lf 8707691956389057855526) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100617059377319) (lf 9297843639466133225488) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548467) (lf 918829986730311726) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348640) (lf 8707601870102859120652) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522871) (lf 1153055657374416952) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292621) (lf 783709903281045528) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 918839882334961728) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315742763) (lf 9003056024455457079316) (lf 7315742763) (lf 7315742763))) (node (node (lf 14026940553) (lf 900814494413422636) (lf 14026940553) (lf 14026940553)) (node (lf 797232803100295312) (lf 8264925063722461151272) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707800064226900869260) (lf 5460866824533992112136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135041812513980596) (lf 1071984262045827104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1279072875734892556) (lf 954875276826345539) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 16577388711) (lf 7896071249239915102252) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 1153022668803866632) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 8707908129171172032550) (lf 3227913) (lf 3227913))) (node (node (lf 57727649128487) (lf 9297933711458680799248) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559213) (lf 123156980039726) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 8707691942095406694412) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 8781695121958818873412) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 17181573200) (lf 1335443)) (node (lf 128105521160359) (lf 7379562399781945344016) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197695665) (lf 7822338320538517733428) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 1153055654421626892) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167489035) (lf 1008913528579162128) (lf 5167489035) (lf 5167489035)) (node (lf 26941189349415) (lf 7527136356769936703512) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 116561655005256) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590605) (lf 1044926379994693664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941829) (lf 864790095440904244) (lf 3556941829) (lf 3556941829)) (node (lf 31339638464533) (lf 900812289685913640) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 8781316786604770230280) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693418338862825528) (lf 101166076067876) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 4362543145) (lf 123156845821996) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 134149546344456) (lf 1810643) (lf 1810643)) (node (lf 3244321) (lf 134152230699056) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 9664315408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1153011674492731412) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 918817891968114712) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953480082866342) (lf 9298077831044803428376) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1679437) (lf 123158993305676) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 1062950674377408544) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175635) (lf 864791194952532022) (lf 12282175635) (lf 12282175635)) (node (lf 134702859493557) (lf 117659019165736) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 90169080578056) (lf 5839167571) (lf 5839167571)) (node (lf 1153060609204256956) (lf 1153055656032239652) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8412526040113757855906) (lf 16913031292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 833265998702641304) (lf 8264961095818015064110) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101305037) (lf 882782497342226444) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 114361557975096) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 6715389545532692463640) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834058006599) (lf 1135007169977630774) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841))) (node (node (lf 26940249612297) (lf 918826693899681832) (lf 26940249612297) (lf 26940249612297)) (node (lf 97318524526761) (lf 7527046293573482151976) (lf 97318524526761) (lf 97318524526761)) (node (lf 112713566560397) (lf 138552693194836) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566517) (lf 13959299104) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683667202056) (lf 1135012667535679552) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 93696104730989123407855654) (lf 810742496161595436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 7674638242969750470664) (lf 134704470319301) (lf 134704470319301)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139))) (node (node (lf 819750800968704162) (lf 7084306408210998558736) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1548349) (lf 9298077843139431333934) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 91268860657676) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473723) (lf 8781541999571487998020) (lf 3473723) (lf 3473723)))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 95667712540696) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 9298077853035035983936) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1153055654958497812) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 963864889196724268) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 7084360464600666636328) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 6789032397843495747592) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 140753863868448) (lf 2023543) (lf 2023543))) (node (node (lf 6509830169) (lf 13690830915) (lf 6509830169) (lf 6509830169)) (node (lf 31339772813353) (lf 7896107278036934131756) (lf 31339772813353) (lf 31339772813353)) (node (lf 1540295949585891398) (lf 8707745983091911983112) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3244301) (lf 7674674293757002055728) (lf 3244301) (lf 3244301))) (node (node (lf 31339370061861) (lf 6715425569931664982032) (lf 31339370061861) (lf 31339370061861)) (node (lf 16980091053) (lf 7527091336166825705524) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 8560172032700990390284) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 8781587036667273412678) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 129755660517446) (lf 548869)) (node (lf 57727112224777) (lf 7822230214356251344912) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 114358605185036) (lf 1990851) (lf 1990851))) (node (node (lf 900812294115631236) (lf 756694357259911184) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304007577741) (lf 7527082313574408159256) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 7896161332227578953792) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 11006148640) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 13087637548) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 9297969753449839362088) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407095882) (lf 8781280757807751200776) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16577880247) (lf 91270471270436) (lf 16577880247) (lf 16577880247))) (node (node (lf 53328528744465) (lf 116553870327875) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362543159) (lf 9298077842039919706156) (lf 4362543159) (lf 4362543159)) (node (lf 135254360342726) (lf 8707754990291166740488) (lf 135254360342726) (lf 135254360342726)) (node (lf 3375385) (lf 1153022671488221232) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 129757942218856) (lf 1409359877)) (node (lf 128105521160357) (lf 105562780467216) (lf 128105521160357) (lf 128105521160357)) (node (lf 140750441873584) (lf 954862082686828596) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443580645) (lf 9932374036) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167489029) (lf 1135014318145765392) (lf 5167489029) (lf 5167489029)) (node (lf 11142328842871013457958) (lf 105563317338136) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 936859236700815496) (lf 954875276826361932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930598572) (lf 11811553312) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283283) (lf 918841538447507508) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 8265060171711282511912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396644407632502259728) (lf 828737101985218568) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2072701) (lf 107763145932836) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 14362001443) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 101717107974297) (lf 7379508373079091216430) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 1153055654153191432) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 9003074054247129382960) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 7181033515) (lf 123154966773776) (lf 7181033515) (lf 7181033515)) (node (lf 112713432342661) (lf 105565330604086) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 7305703368091958116372) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187979) (lf 963853888912908312) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 8265096191712208519192) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162573) (lf 1135023662652096590) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 936856480001851424) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499283) (lf 12214362166) (lf 1499283) (lf 1499283)) (node (lf 134702859460757) (lf 6715398563727063498796) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 1153011673687425032) (lf 16309215443) (lf 16309215443)) (node (lf 17181884654) (lf 8560081975002093977638) (lf 17181884654) (lf 17181884654))) (node (node (lf 30239724216359) (lf 7084234350616960499728) (lf 30239724216359) (lf 30239724216359)) (node (lf 499755) (lf 7822284274044454305838) (lf 499755) (lf 499755)) (node (lf 1135030266232471756) (lf 1062926485121400844) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3506485) (lf 127555697705016) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90671650296583557193433100) (lf 7895981166252251250712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821735768226848834) (lf 117659958689846) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108541542600) (lf 108861583835156) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389081661512712200) (lf 13087604776) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 106114751783057) (lf 6715398561528040243240) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510062301325) (lf 792710508485935116) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104664576213) (lf 140751447654432) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416393353) (lf 1008916280780783688) (lf 12416393353) (lf 12416393353)) (node (lf 12416639155) (lf 9297969755648862617644) (lf 12416639155) (lf 12416639155)) (node (lf 134704470204565) (lf 7231952413996934955016) (lf 134704470204565) (lf 134704470204565)) (node (lf 3449251) (lf 8560226090190170095654) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 8264898028930557345808) (lf 1384489) (lf 1384489)) (node (lf 4094074925) (lf 7896161322331974303790) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 96766418878476) (lf 876645) (lf 876645)) (node (lf 3440961) (lf 9002947964452679057476) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 17181491270) (lf 1138821)) (node (lf 57728185999369) (lf 7379517363785671557136) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568160) (lf 8265006135112823734324) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 7527091320773662916632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532530700077023300) (lf 8265105220901695832128) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13429720636300764741676) (lf 140748494503968) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 100066832859176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 6789068426640514777096) (lf 44535523156041) (lf 44535523156041)) (node (lf 1112522164304265398) (lf 1153012775078117412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 303139) (lf 639043) (lf 303139) (lf 303139)) (node (lf 35737953542185) (lf 1135001672419491884) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 8560226073697495678984) (lf 1007709) (lf 1007709)) (node (lf 3375389) (lf 108863462883376) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 135256305746036) (lf 2483134469)) (node (lf 128104984289417) (lf 7896107262643771342864) (lf 128104984289417) (lf 128104984289417)) (node (lf 680003) (lf 1135006070466002996) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 140747420729364) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 783715955561054232) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702699) (lf 8265042148516679974936) (lf 11879702699) (lf 11879702699)) (node (lf 1044949476249731208) (lf 7896161338824648720460) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413527748780) (lf 1107982273275625504) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283269) (lf 963869287243235380) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1008898681950814248) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085524113) (lf 9127067656) (lf 123709085524113) (lf 123709085524113)) (node (lf 114852565098911132447113276) (lf 127554355527716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692598437) (lf 15033720928) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288703145) (lf 9297969756748374245422) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 8559955859918876213260) (lf 6241820749) (lf 6241820749)) (node (lf 3375405) (lf 7674728341350577111096) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 7084306412609045069848) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 7822338321638029361206) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 9002803822876323872788) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 9298122867041077215256) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827885064449117683724) (lf 1135030259721961550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1108019665060905138) (lf 1071964470836232224) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1253401) (lf 963875884313002048) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 7822203208151649861676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 91268592222216) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249050849) (lf 7674674288259443916838) (lf 17249050849) (lf 17249050849))) (node (node (lf 88858040197222780681601030) (lf 7822104113566684741648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1007679) (lf 900815588220796974) (lf 1007679) (lf 1007679)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 8781695115361749106744) (lf 3424567) (lf 3424567)))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238057828838834188) (lf 6715398552731947221016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035945575462789314) (lf 138550679928886) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541313192) (lf 129752305074196) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11879456909) (lf 878300894926897196) (lf 11879456909) (lf 11879456909)) (node (lf 106114751733905) (lf 783718699374067752) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306960629901) (lf 828759096714264624) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664330421) (lf 16375513120) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279055281669701644) (lf 1135017068199903304) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 16577405111) (lf 100067101294636) (lf 16577405111) (lf 16577405111)) (node (lf 1098995421161226388) (lf 8560117987306438590472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 1153035864956862502) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241189) (lf 774698305979777040) (lf 57727112241189) (lf 57727112241189)) (node (lf 8389107757) (lf 8265105211006091182126) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 7674674273965792755724) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 130855037943876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 130855843250256) (lf 1204363)) (node (lf 97318121824393) (lf 8264961079325340647440) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 7896107282434980642868) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 1153049057351761932) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 954842291477438480) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8264961083723387158552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 138551351017536) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 891803990382395424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3556974613) (lf 1008913530592428078) (lf 3556974613) (lf 3556974613)) (node (lf 29140480991253) (lf 7822284270745919422504) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 81372987424776) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852597305) (lf 9002803831672416895012) (lf 7852597305) (lf 7852597305))) (node (node (lf 1351843) (lf 963886874261880899) (lf 1351843) (lf 1351843)) (node (lf 3825639465) (lf 8265105209906579554348) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (node (lf 3490077) (lf 9002947953457562779696) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 112159850332176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 8560027921910960783380) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 878301993096364056) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 7896125281440327368728) (lf 11745452199) (lf 11745452199)) (node (lf 13758980235) (lf 8265105227498765598796) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 936849882931986464) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087049461892) (lf 12080021539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573461) (lf 116559507521576) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734800) (lf 6125057697579801018376) (lf 123159329734800) (lf 123159329734800)) (node (lf 141304224653533) (lf 9003056033251550101540) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 7084382990303170461848) (lf 819750794927980590) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 761933) (lf 747674506507845644) (lf 761933) (lf 761933)) (node (lf 3359023) (lf 7674737348549831868472) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 9298077847537477845046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 8781478922788425629716) (lf 16577781927) (lf 16577781927))) (node (node (lf 26940249612301) (lf 774711505823563816) (lf 26940249612301) (lf 26940249612301)) (node (lf 11215841098488869093392) (lf 6715389554328785485864) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306155323595) (lf 9298122900026426048596) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852679221) (lf 1044943972181000224) (lf 7852679221) (lf 7852679221))) (node (node (lf 31338296188937) (lf 12885450816) (lf 31338296188937) (lf 31338296188937)) (node (lf 1499191) (lf 9297942734051098345516) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 9002758780282980319240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141304157438144) (lf 8781478932684030279718) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 127005338443943) (lf 6346436645261274316816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548459) (lf 7896125293534955274286) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600452128) (lf 9002749775282748817420) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 7822203197156533583896) (lf 130304007577771) (lf 130304007577771)) (node (lf 126458200121538) (lf 7822338327135587500096) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040960235) (lf 1153049057888632852) (lf 16040960235) (lf 16040960235))) (node (node (lf 14027202705) (lf 94568939372588) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 95668786282536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 630578716770140168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135041812513849524) (lf 140753058463776) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1279072875734794252) (lf 954875284275494988) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1107986675685277862) (lf 8265006130714777223212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12618104422856248672326) (lf 7674728314962298044424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260681) (lf 1153049059096592422) (lf 3260681) (lf 3260681))) (node (node (lf 31338833174537) (lf 7822203192758487072784) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980123837) (lf 9298167915131978907694) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 8781478918390379118604) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 114362497499206) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 8707908152260916215888) (lf 1597587)) (node (lf 128104447402121) (lf 7527136352371890192400) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115490054320) (lf 7896125296833490157620) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852564549) (lf 738671705165398036) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140957189) (lf 10939924496) (lf 1140957189) (lf 1140957189)) (node (lf 61026184060967) (lf 864774696573861912) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 9298113886230101524552) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 140748628738080) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704687637) (lf 900818892459933748) (lf 5704687637) (lf 5704687637)) (node (lf 64325255864357) (lf 8265042157312772997160) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 9002677715489687502856) (lf 53331750395921) (lf 53331750395921)) (node (lf 206716105719864) (lf 8560118002699601379364) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 4362543129) (lf 9298167914032467279916) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 17180983304) (lf 1810635) (lf 1810635)) (node (lf 3178789) (lf 135251742343216) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1134986279256702992) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 138550545711156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 6494001592850987663380) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046280383705464964) (lf 83568118751256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 954846689524039704) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 9298167931624653324364) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 1071957873766367264) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659283) (lf 954863182198366262) (lf 14429659283) (lf 14429659283)) (node (lf 101716973625493) (lf 123156577386536) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 8560027915313891016712) (lf 7718232147) (lf 7718232147)) (node (lf 1153060609204125884) (lf 6789194543922755797030) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8412490009117514285188) (lf 6346364587667236257808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864792845495894168) (lf 100067235512366) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980386013) (lf 891789696731185164) (lf 16980386013) (lf 16980386013)) (node (lf 3244337) (lf 8707800052675719594040) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 7896161326730020814902) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047028777) (lf 107762072190996) (lf 7047028777) (lf 7047028777))) (node (node (lf 44532435656713) (lf 1008898686447255592) (lf 44532435656713) (lf 44532435656713)) (node (lf 106114751783085) (lf 7895981175048344272936) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 123159664394326) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852564533) (lf 1044949469739221024) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261038684137005064) (lf 918844288233209928) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 11437512784544570728498) (lf 7822230229749414133804) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 117112149942421) (lf 96766150443016) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 8560172046994641551398) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707362447522) (lf 7379454313390888255504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362575925) (lf 954858784151945262) (lf 4362575925) (lf 4362575925)) (node (lf 15101296848) (lf 8560036924712169029644) (lf 15101296848) (lf 15101296848)) (node (lf 3522875) (lf 9002902928456405270596) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915728511141) (lf 9297942723055982067736) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 954868679756595264) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 747687700647411744) (lf 16040943787) (lf 16040943787))) (node (node (lf 936845489248239752) (lf 1008900885470511148) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 810740297138339880) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556295) (lf 7674476113383164837896) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896951) (lf 6494001601647080685604) (lf 7986896951) (lf 7986896951))) (node (node (lf 4362346513) (lf 13691805772) (lf 4362346513) (lf 4362346513)) (node (lf 31339772813337) (lf 109962706092076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1540295950055694406) (lf 8781532959386884407304) (lf 1540295950055694406) (lf 1540295950055694406)) (node (lf 3408145) (lf 101166881374256) (lf 3408145) (lf 3408145))) (node (node (lf 26940786647049) (lf 7084360451406527102992) (lf 26940786647049) (lf 26940786647049)) (node (lf 1135012671898681516) (lf 819754093462863924) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892515) (lf 7674737324360576057356) (lf 1892515) (lf 1892515)) (node (lf 3375433) (lf 9002947965552190685254) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 130855172161606) (lf 90119)) (node (lf 31339370061833) (lf 98965710602256) (lf 31339370061833) (lf 31339370061833)) (node (lf 35737953509409) (lf 7527136372163099492404) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990819) (lf 8707800028486463782924) (lf 1990819) (lf 1990819))) (node (node (lf 900812294652502148) (lf 774708755769425936) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915460010125) (lf 8264952076524132401176) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792429645) (lf 1044925280483049504) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1466515) (lf 1135001675037114412) (lf 1466515) (lf 1466515)) (node (lf 16308936883) (lf 7084369471799921393704) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407095878) (lf 1152998479547695112) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 16577781975) (lf 8560036937906308562980) (lf 16577781975) (lf 16577781975))) (node (node (lf 53330676293657) (lf 117653516173379) (lf 53330676293657) (lf 53330676293657)) (node (lf 31339772715033) (lf 954857684640317484) (lf 31339772715033) (lf 31339772715033)) (node (lf 778333) (lf 8781541966586139164680) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 7674728336952530599984) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 134155988795496) (lf 2483101701)) (node (lf 128104447385737) (lf 9298023783451228373008) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 963869282075787316) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1044916484389994516) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167751181) (lf 756694357796782104) (lf 5167751181) (lf 5167751181)) (node (lf 11142328850567662002218) (lf 9298023787849274884120) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8560226109437932765320) (lf 963882476215320652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 1044931877552914464) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 98961281540148) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 112161460944936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 882780298318970888) (lf 123709085556937) (lf 123709085556937)) (node (lf 14020088513050675347516) (lf 108862657576996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414894044026257412) (lf 14362001475) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288719529) (lf 7896017207143898185774) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 666609712812425228) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 1153055656837546032) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 138548129792016) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 109963377180726) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 96766955749396) (lf 16577798375) (lf 16577798375))) (node (node (lf 1433745) (lf 1008895936929988632) (lf 1433745) (lf 1433745)) (node (lf 26941189333009) (lf 116558433779736) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928551661581) (lf 14362001486) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 13153894432) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761427) (lf 1135007172595253302) (lf 1761427) (lf 1761427)) (node (lf 134702322458773) (lf 7379481350381815316524) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 6494001586253917896712) (lf 14430134419) (lf 14430134419)) (node (lf 2097398) (lf 9002803832771928522790) (lf 2097398) (lf 2097398))) (node (node (lf 30239724199943) (lf 7379382255796850196496) (lf 30239724199943) (lf 30239724199943)) (node (lf 1007677) (lf 8265006131814288850990) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 1098955282677235724) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 134152767569976) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90673421238059478307651620) (lf 8264916047727113371672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 9298122883533751631926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542568) (lf 114359142055956) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10035389090458612408332) (lf 1134999476013858856) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 106114751766697) (lf 7084333443002902364200) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323533) (lf 96765278027808) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664576181) (lf 15570108448) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094446217) (lf 13423108168) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669491) (lf 7527091331768779194412) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 7305739390291907379208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3482023) (lf 8707800042780114944038) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 92368640737296) (lf 26940786663461) (lf 26940786663461)) (node (lf 499765) (lf 8265096203806836424750) (lf 499765) (lf 499765)) (node (lf 827459) (lf 8560081960708442816524) (lf 827459) (lf 827459)) (node (lf 3473729) (lf 1153035866970128452) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 8781695123058330501190) (lf 1204357)) (node (lf 92919941079177) (lf 7527091316375616405520) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238779502624) (lf 105565196386356) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 864770297789153296) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 819738700300075032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101424440460528091144) (lf 117660629778496) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13429788191944845393964) (lf 792724797103849504) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1677893651) (lf 864786796906020910) (lf 1677893651) (lf 1677893651)) (node (lf 1482805) (lf 7379562412976084877352) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 7231790284410349322248) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986913385) (lf 6789194542823244169252) (lf 7986913385) (lf 7986913385))) (node (node (lf 319523) (lf 1597518) (lf 319523) (lf 319523)) (node (lf 35737953542169) (lf 7896161321232462676012) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 8707800026287440527368) (lf 778323) (lf 778323)) (node (lf 3391773) (lf 8560181059691454447664) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 1153055660595642472) (lf 4630618117)) (node (lf 128105521160329) (lf 109960827043856) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 7896161325630509187124) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 6125057704176870785044) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 810737553325326360) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702695) (lf 109961363914776) (lf 11879702695) (lf 11879702695)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 140749299908640) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 963869282075697204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025331) (lf 11274928168) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 1044909887320227848) (lf 123159329734856) (lf 123159329734856)) (node (lf 141304224719085) (lf 129753378816036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517145063557) (lf 15033172035) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288703129) (lf 7084369475098456277038) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 8707529812508821061644) (lf 8389369941) (lf 8389369941)) (node (lf 3391789) (lf 107764488110136) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 7379454317788934766616) (lf 15772016811) (lf 15772016811)) (node (lf 125908377182341) (lf 7896125297933001785398) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 1153018271562596372) (lf 16040911047) (lf 16040911047))) (node (node (lf 18143082815497) (lf 13087473688) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737416605713) (lf 123155503644696) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 16912449614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 140750642249760) (lf 2007157) (lf 2007157))) (node (node (lf 18143619751945) (lf 1008911880586788928) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002839869819446395028) (lf 7895990184446622285868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 8560036922513145774088) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249050817) (lf 101166210285606) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811084653856798556166) (lf 8264825971336519286800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 417835) (lf 109962840309806) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 90169349013516) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473719) (lf 9003074058645175894072) (lf 3473719) (lf 3473719)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 90673421238059478307602444) (lf 7084333434206809341976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117661167575234) (lf 109964048269376) (lf 117661167575234) (lf 117661167575234)) (node (lf 128108407095464) (lf 134150351650836) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14026940557) (lf 819749701120606252) (lf 14026940557) (lf 14026940557)) (node (lf 7084346957107568115856) (lf 7822203205952626606120) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8707854109071898132676) (lf 936849885817864248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134705544077493) (lf 16509747232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279072873855746060) (lf 1135017070347386952) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 135801968418983) (lf 7527136367765052981292) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 8707691939896383438856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))) (node (node (lf 31339370061863) (lf 7822194185559232315408) (lf 31339370061863) (lf 31339370061863)) (node (lf 1024061) (lf 117659421818926) (lf 1024061) (lf 1024061)) (node (lf 1925349) (lf 101164465455116) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 134153572876356) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 134154378182736) (lf 1335435)) (node (lf 128104984289447) (lf 100065222246416) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728441) (lf 109963242962996) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 9003074034455920082956) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140957195) (lf 954870333050617872) (lf 1140957195) (lf 1140957195)) (node (lf 8707709976289488437388) (lf 100065759117336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 112163608428616) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 936839987327189024) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704458261) (lf 11678277678) (lf 5704458261) (lf 5704458261)) (node (lf 64324987412517) (lf 8265006128515753967656) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412305) (lf 8559955857719852957704) (lf 53331750412305) (lf 53331750412305)) (node (lf 1693418338862825528) (lf 1153018272636338212) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 3825639449) (lf 117659287601196) (lf 3825639449) (lf 3825639449)) (node (lf 1007699) (lf 129751499767816) (lf 1007699) (lf 1007699)) (node (lf 3522845) (lf 127555160834096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 9298077826646756917264) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8707601874500905631764) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 8265060162915189489688) (lf 16040452267) (lf 16040452267)) (node (lf 15772246155) (lf 117661435084876) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 12348489760) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087250813060) (lf 12080930868) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447589) (lf 9298113868637915480104) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329702032) (lf 6493992579054663139336) (lf 123159329702032) (lf 123159329702032)) (node (lf 141304224653501) (lf 1153049058962374692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229436549) (lf 16912769148) (lf 125906229436549) (lf 125906229436549)) (node (lf 864792845495992488) (lf 7822239238048180518958) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1024093) (lf 792710503452639244) (lf 1024093) (lf 1024093)) (node (lf 3457327) (lf 108863999754296) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (node (lf 24741897609229) (lf 9297915701458217795608) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 954863182198456374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 9002839851673342902292) (lf 15503777959) (lf 15503777959))) (node (node (lf 44532435656717) (lf 810740302842593320) (lf 44532435656717) (lf 44532435656717)) (node (lf 11215908654132681310224) (lf 7084324435803647606824) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912724082829) (lf 123159530176596) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566565) (lf 1071965570347876384) (lf 8389566565) (lf 8389566565))) (node (node (lf 1261025489527668744) (lf 13087801408) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308434414017740820) (lf 1153012773199069192) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162371) (lf 9076626837863919976486) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 6641584550441164013584) (lf 127005875314855) (lf 127005875314855)) (node (lf 1466539) (lf 8265060175009817395246) (lf 1466539) (lf 1466539)) (node (lf 1585320401457250336) (lf 6494001588452941152268) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 108864805060676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119232770189) (lf 7895990173451506008088) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 7896125303430559924288) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 9003074038853966594068) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 954857689941966892) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912512144) (lf 9297942731852075089960) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8707854107422429315212) (lf 6124949611188743929864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1103514964915290292) (lf 1099008059235991584) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2214797329) (lf 963882476215304259) (lf 2214797329) (lf 2214797329)) (node (lf 1515577) (lf 105564659515436) (lf 1515577) (lf 1515577)) (node (lf 1540282755446358086) (lf 107761266884616) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3293449) (lf 9076897053841562697766) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999399) (lf 95667175669776) (lf 57728185999399) (lf 57728185999399)) (node (lf 12685058221) (lf 138550143057966) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 9002839847275296391180) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 8560226107782356140102) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 873787397950750852) (lf 3408215) (lf 8781713142954398154832) (lf 873787397950750852)) (node (lf 101716705222821) (lf 864770298527350800) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620096901296) (lf 8265060178308352278580) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 792714901499150356) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020038157) (lf 9664225296) (lf 3020038157) (lf 3020038157)) (node (lf 61026049810471) (lf 7822284261949826400280) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 117661166649416) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 828759092217905184) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840614172431630340) (lf 900827139937992756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 109962437656616) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 738665108095631368) (lf 53331750363153) (lf 53331750363153)) (node (lf 206715971502136) (lf 8707691955289546227748) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 29140078370853) (lf 1135023665269669972) (lf 29140078370853) (lf 29140078370853)) (node (lf 3825541145) (lf 138550008840236) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (node (lf 3195173) (lf 17181311024) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 116557896908816) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 7527136373262611120182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 6789149498030877360148) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401546) (lf 954852741401444376) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189365801) (lf 963853888912998424) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928551710733) (lf 138552156323916) (lf 59928551710733) (lf 59928551710733)) (node (lf 111830139851395719213236274) (lf 1098979471933243424) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1499289) (lf 1008906383028650038) (lf 1499289) (lf 1499289)) (node (lf 134702591025317) (lf 9298167911833444024360) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 8707601867903835865096) (lf 14430150867) (lf 14430150867)) (node (lf 1153060608667254972) (lf 7231916401692590342182) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8412526037914533249156) (lf 6420151563962208682000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 864792845361676440) (lf 9297978763947629002798) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832804045) (lf 936825693675978764) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 8781587028970692018232) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 7379472332187444281368) (lf 59926672416805) (lf 59926672416805)) (node (lf 47833655336967) (lf 8265096208204882935862) (lf 47833655336967) (lf 47833655336967)) (node (lf 13282128667113555558440) (lf 8781532965983954173972) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398537) (lf 1008913530189774888) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524526737) (lf 8264916056523206393896) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323589) (lf 9298167937122211463254) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852433461) (lf 1062963868517138464) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428900450345582600) (lf 109964249645128) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11437512781245968695334) (lf 7896017206044386557996) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 134704470319253) (lf 8560081958509419560968) (lf 134704470319253) (lf 134704470319253)) (node (lf 3293443) (lf 108862791794726) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583082487970) (lf 7527028265980833103888) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 4362575917) (lf 963865983540903982) (lf 4362575917) (lf 4362575917)) (node (lf 17181712604) (lf 6789194529629104635916) (lf 17181712604) (lf 17181712604)) (node (lf 3350935) (lf 114362363281476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 6715425574329711493144) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 963875879145553984) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 792723697592205344) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 11543085091) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 7822230227550390878248) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929465414) (lf 76974940848136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798647) (lf 6789149506826970382372) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830161) (lf 1135019267223158860) (lf 6509830161) (lf 6509830161)) (node (lf 3825655861) (lf 7896125292435443646508) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 9002893888271801679880) (lf 14430134471) (lf 14430134471)) (node (lf 3457297) (lf 8560118009296671146032) (lf 3457297) (lf 3457297))) (node (node (lf 57727649128485) (lf 7379508356586416799760) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592311) (lf 7822239241346715402292) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 9076734941847163109446) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548871) (lf 3359055) (lf 134153707094086) (lf 548871)) (node (lf 57728186064937) (lf 9297969740255699828752) (lf 57728186064937) (lf 57728186064937)) (node (lf 96716463925156082222497824) (lf 7822284277342989189172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1597603) (lf 1153035863212032012) (lf 1597603) (lf 1597603))) (node (node (lf 900812294652559497) (lf 810737552788455440) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 130304812884133) (lf 98966247473176) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 1062939679260966944) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1728659) (lf 1135014320024813612) (lf 1728659) (lf 1728659)) (node (lf 12282388627) (lf 7527091329569755938856) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339946054) (lf 6051198663690790535176) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577781943) (lf 8707610890496253411364) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293649) (lf 117660831105102) (lf 53330676293649) (lf 53330676293649)) (node (lf 3825655849) (lf 963864884029276204) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 9002902895471056437256) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 107763951239216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 135255500439656) (lf 4630585349)) (node (lf 101716705222793) (lf 7527172381168909221904) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 1008905279020580916) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1062930883167911956) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 774708756306296856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567662002214) (lf 7527172385566955733016) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1044945627757707400) (lf 13690847308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930401964) (lf 1062946276330831904) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108257235077) (lf 954862087988478004) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593222676) (lf 9298077839840896450600) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 891787497707929608) (lf 114912724066449) (lf 114912724066449)) (node (lf 14020088513050675216444) (lf 8560181053094384680996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413531813) (lf 1135024764781297750) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288719513) (lf 8264952088618760306734) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 6789068428839538032652) (lf 8389402717) (lf 8389402717)) (node (lf 3162407) (lf 1153056756349190192) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 6641584554839210524696) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 9298059833138968330294) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 8560081965106489327636) (lf 15638257863) (lf 15638257863))) (node (node (lf 1433739) (lf 1008913529116033048) (lf 1433739) (lf 1433739)) (node (lf 35737416622097) (lf 9298113859841822457880) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947140) (lf 1135024762163740750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880243) (lf 1044942872669356064) (lf 16577880243) (lf 16577880243))) (node (node (lf 1761463) (lf 954868685058244672) (lf 1761463) (lf 1761463)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 6789149491433807593480) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2097390) (lf 1153018272770555942) (lf 2097390) (lf 2097390))) (node (node (lf 56628540203047) (lf 7526956208386795044880) (lf 56628540203047) (lf 56628540203047)) (node (lf 516147) (lf 105564793733166) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 140746883858444) (lf 6510338127) (lf 6510338127)) (node (lf 3359031) (lf 135252279214136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014209030) (lf 3506553) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421184014633310388236) (lf 94568200896536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 123157516910646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 8707800032884510294036) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035389090458612408328) (lf 783720904101576748) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 97318390276241) (lf 7379481348182792060968) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306960629957) (lf 101163324604448) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664461525) (lf 15838576672) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101165338624136) (lf 13422362691) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639143) (lf 7896026213243641315372) (lf 12416639143) (lf 12416639143)) (node (lf 990909030104334484) (lf 7674674271766769500168) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3514795) (lf 9002947947960004640806) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 9297915697060171284496) (lf 31338833174565) (lf 31338833174565)) (node (lf 8389107765) (lf 116559910174766) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 8707655913298387664908) (lf 843843) (lf 843843)) (node (lf 3506497) (lf 127556503011396) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 127557308317776) (lf 1335429)) (node (lf 128104447402149) (lf 819734302253563920) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238511067168) (lf 9298023803242437673012) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852597349) (lf 17181016076) (lf 7852597349) (lf 7852597349))) (node (node (lf 1400971) (lf 900827137522073616) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 7822239225953552613400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 123158187999296) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016824868412175078228012) (lf 828753594659684384) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3556941843) (lf 954858784151855150) (lf 3556941843) (lf 3556941843)) (node (lf 31339638579237) (lf 7527136365566029725736) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523155985) (lf 7305577260705321746440) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986913337) (lf 96768029491236) (lf 7986913337) (lf 7986913337))) (node (node (lf 352291) (lf 138549404860494) (lf 352291) (lf 352291)) (node (lf 4362543157) (lf 8265096202707324796972) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 9002947931467330224136) (lf 778315) (lf 778315)) (node (lf 3440925) (lf 114361021104176) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1153055660864077932) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 9298059812248247402512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 6493992585651732906004) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 878300893584719896) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221927) (lf 9298059816646293913624) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 116561923440716) (lf 5302231115) (lf 5302231115)) (node (lf 61030076637231) (lf 882806686598234144) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 954846693886673028) (lf 1008905283517022260) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 7896161319033439420456) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 1062924286098145288) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141304224719069) (lf 17181212708) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (node (lf 101716973658265) (lf 7379517380278345973806) (lf 101716973658265) (lf 101716973658265)) (node (lf 761941) (lf 9002677717688710758412) (lf 761941) (lf 761941)) (node (lf 3457325) (lf 8560172056890246201400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 7822176175558769311768) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172896167502018) (lf 8265060179407863906358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 101165002326036) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 1134996726496591896) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 9298167903037351002136) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114897932) (lf 8265105231896812109908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389566579) (lf 936857579513495584) (lf 8389566579) (lf 8389566579))) (node (node (lf 31338296188949) (lf 1008913531800387648) (lf 31338296188949) (lf 31338296188949)) (node (lf 9002857884217955877012) (lf 8264925065921484406828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879364) (lf 8707610875103090622472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248821441) (lf 8560118003799113007142) (lf 17248821441) (lf 17248821441))) (node (node (lf 88859811120682653817520134) (lf 83572547584016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11585104751533025017898) (lf 9298059828740921819182) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12986944728738600452128) (lf 8560027917512914272268) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506487) (lf 1153051259327840312) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292645) (lf 7527055291976643887128) (lf 97318390292645) (lf 97318390292645)) (node (lf 126457260597442) (lf 9298059838636526469184) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449976939) (lf 17181081620) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879456905) (lf 864785697394393132) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544936) (lf 7895990182247599030312) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8117504253868195217548) (lf 2097275) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135041812513980628) (lf 2097184) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1279072875734892564) (lf 112155421147203) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 16577388723) (lf 864785691690139692) (lf 16577388723) (lf 16577388723)) (node (lf 1098999269653250196) (lf 8781478916191355863048) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 17181229094) (lf 3211529) (lf 3211529))) (node (node (lf 26940786663433) (lf 94567664025616) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953559221) (lf 9298122879135705120814) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 8560117989505461846028) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 135253084520516) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 135253889826896) (lf 1597579)) (node (lf 101716168335497) (lf 9297978747454954586128) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197728433) (lf 918833285265195060) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 1153051256375050252) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020005387) (lf 1008895936393117712) (lf 3020005387) (lf 3020005387)) (node (lf 1433647) (lf 7379562404179991855128) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 13422411848) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 11140382752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801155093) (lf 819754099167117364) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 105564391079976) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 8707529810309797806088) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716105818168) (lf 7305739405685070168100) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 35737953443865) (lf 9298122878036193493036) (lf 35737953443865) (lf 35737953443865)) (node (lf 12765696389844770111562) (lf 130851011411976) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3211553) (lf 129754184122416) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 954842291477528592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734412161093) (lf 117659824472116) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 9002749779680795328532) (lf 7047274567) (lf 7047274567))) (node (node (lf 774698310208405636) (lf 900827138058944536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 112160387203096) (lf 16040452263) (lf 16040452263)) (node (lf 1053954476615417994) (lf 9298122895628379537484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 1044936275599491104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1253523) (lf 1135006073083625524) (lf 1253523) (lf 1253523)) (node (lf 103916265447573) (lf 8265105207707556298792) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 6789140484234552836104) (lf 1728595) (lf 1728595)) (node (lf 1153060609204256988) (lf 9003074047650059616292) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6641602578041397330052) (lf 16912449603) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864792845495992472) (lf 7896026214343152943150) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 828739301008474124) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 8560181064089500958776) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926403964965) (lf 6420241640352802766872) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 12214452278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 7305793440084505690132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 900827139132686376) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215908654132547092496) (lf 7379472340983537303592) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130305886871749) (lf 9298167936022699835476) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389566549) (lf 1107994367903711264) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261038684137005076) (lf 1135012670153392192) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 11437260579666835947558) (lf 7527082324569524437036) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12544308438262509764628) (lf 6789194527430081380360) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3187075) (lf 1153022670817132582) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 6715371526736136437776) (lf 127005875364007) (lf 127005875364007)) (node (lf 12617924778) (lf 112161863598126) (lf 12617924778) (lf 12617924778)) (node (lf 1585320401323032608) (lf 6789149493632830849036) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440955) (lf 8707755023276515573828) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 8264925054926368129048) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 9076897043945958047764) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 954857684640227372) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446778294416) (lf 6715425583125804515368) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707854109071898083468) (lf 6493884492663606050824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041811574325428) (lf 140753326932000) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4362346521) (lf 13691543628) (lf 4362346521) (lf 4362346521)) (node (lf 35737953558581) (lf 9298023798844391161900) (lf 35737953558581) (lf 35737953558581)) (node (lf 1540295950055694418) (lf 8560172030501967134728) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3326217) (lf 7305739412282139934768) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 9297942718657935556624) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980091061) (lf 7084369478396991160372) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 107761535320076) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 8707800060372300988486) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 9003074071839315427408) (lf 1089541)) (node (lf 97318121808009) (lf 7822284257551779889168) (lf 97318121808009) (lf 97318121808009)) (node (lf 140750441906360) (lf 112162266251316) (lf 140750441906360) (lf 140750441906360)) (node (lf 6778560549) (lf 828743699054985236) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167521805) (lf 13087408144) (lf 5167521805) (lf 5167521805)) (node (lf 11142112670088899674150) (lf 7896071238244798824472) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 128107132035209) (lf 123158724870216) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127393965) (lf 891809487940616224) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 918833285130780707) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 9298059825442386935848) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632502292552) (lf 747672307484590088) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1024123) (lf 8781478931584518651940) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044227608610) (lf 1135023662652096579) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288719541) (lf 6715425586424339398702) (lf 106115288719541) (lf 106115288719541)) (node (lf 14765670602) (lf 8781695088973470040072) (lf 14765670602) (lf 14765670602)) (node (lf 3227941) (lf 8707908134668730171440) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 9298113855443775946768) (lf 3020251147) (lf 3020251147)) (node (lf 117111747322053) (lf 864791189248278582) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 91269397528596) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 954846689523949592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 10201186328) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 963886874261880910) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 140749836845088) (lf 16577896691) (lf 16577896691))) (node (node (lf 1761433) (lf 1008913531129298998) (lf 1761433) (lf 1761433)) (node (lf 134702591025301) (lf 138549740404776) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 8781388844198808289288) (lf 16309199059) (lf 16309199059)) (node (lf 1139544861982818492) (lf 7674638259462424887334) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516157) (lf 7527136368864564609070) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 9395503116) (lf 16980353237) (lf 16980353237)) (node (lf 3391797) (lf 9002947957855609290808) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 774702704026288152) (lf 59926672416781) (lf 59926672416781)) (node (lf 56630687948871) (lf 116560447045686) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608430249) (lf 9002893894868871446548) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509529617) (lf 11275624488) (lf 44533509529617) (lf 44533509529617)) (node (lf 106114751783081) (lf 94569274638376) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329169461) (lf 1071971067906097184) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268876937) (lf 954873077803057219) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544570728486) (lf 8264952087519248678956) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134705007206597) (lf 9002803816279254106120) (lf 134705007206597) (lf 134705007206597)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999074) (lf 756683907470262288) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 532541) (lf 11677581358) (lf 532541) (lf 532541)) (node (lf 140752589652176) (lf 7305703363693911605260) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375425) (lf 8560226106682844512324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 756688309946753156) (lf 734170311808974864) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130304007577765) (lf 7084360455804573614104) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 12885540928) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 828752495148040224) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3422724115) (lf 11544059948) (lf 3422724115) (lf 3422724115)) (node (lf 7717969971) (lf 8264952085320225423400) (lf 7717969971) (lf 7717969971)) (node (lf 12322848423588720623686) (lf 8559919828922833928200) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 7986667575) (lf 7231871364596804927524) (lf 7986667575) (lf 7986667575))) (node (node (lf 6510092321) (lf 1135019264605519939) (lf 6510092321) (lf 6510092321)) (node (lf 35737953558569) (lf 8265060173910305767468) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650899) (lf 7674737322161552801800) (lf 16577650899) (lf 16577650899)) (node (lf 3522833) (lf 8707691961886615994416) (lf 3522833) (lf 3522833))) (node (node (lf 31338833158153) (lf 7527082309176361648144) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592303) (lf 7896026217641687826484) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 8560181039900245147660) (lf 1925315) (lf 1925315)) (node (lf 3375437) (lf 1153035867104346182) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p37556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45440c681f12166067a8a8c4250c22120c21c514f9cca05a4701514d8ef21e7a8a5ce971d46388c77281f11666045452951498bb61d4c1f891478d6e451612283d6a2871cb431486ef0de216f41fa85db09de1d4c2ce8567067e0ccc20d914184e60f5a89fc72d0c52135c273859f0d821564377513d8d82167a89dc3190c2600bc0d151398dd61cea89bc101025d030625785a5099102f605e800b018144ae89585d0a26b16f421f84eea2671c243a2510787fe441a898c6e70dc61822897c3eb0d0e1ca2896c5d3225710342c4c83910761f9a267c74f0e8a192c1f985bb0e7a19cc09a44cb8996162426751298b461732893c74f0e8d44960ba817b1541448e2e0873c826b1cec39e86bf0c521822098c131001a04d2890c04508a11d66004875b0eb1447e33c84b6a23b15fc2cf511b85b6422a3c3c8650f0d11ce21785810ca211ca88ccf7b0e223e6a866c625089d3b5e0ca83670432077a32ac04b009a033406786551d3e3a4c156819522263b4c86686531dae1c44758821106ce0762866d1131da6065486681e11d620dc43888ed6a22f184c0d04655819e03340258ea31d2e0ab432a50cd832a445a32ad0cd0caa10bc0a38472a22f08441b381de8abf15642af859ea22b19240ef5113832a192410a81dca223188c332510f8d7e0dac385510d86120f5a885c5bd09e544261808372a20f0f842064fb99f72403c3889016a20b0fdc1fc81bea20704040a451018a7a167a87fc633008e114a3f9c82f0fe543f6436879ca1f71afc38550f986ee291a87bc49521eb191c87947a582060f5a3afc75f0f4911b6217846ca1e710bc23750f18c9a195415c50e5885e4392877c1a9003943b62da85a9173543ae31686a4a1d3078432790e78ca61d22872c65508dd438e32981dea1c306540f050df8a4a176a090c121024e007286ec6c70e15436e2fe86f0a1b316f42b350d7885e11ca86ad0bb0ba5434e1d890d187e20b9420d50cf885e195423950cd832a19540f050cb8b72149427750c98a7a15b23bcc85d0ef1431e3a68c76a18b32e43a78c76a18732e43a58cbc900f21f4403478190aa1e02427c85d109d430635f86ee8f8b338434f8b988ed31da43e250bf8caa077a85ec831103721f440d480d8f1a20ca3b2c76510191eb643987aca177410c41950b9903621f443748239076208a40fc763103d42de411883b0f9d42d616f841ca1671fcc41787a2a163170427a50af87e22712856c7c110ca1e3a855c7ef10da2122854c6d907ce1c9a853c6730d45429616f9060a1471f044328874a143091415c509f8c8a198a84ec2450d3a06ac146509b8c461bc42fb86628cdb3b943898eb48cd719ac2f5866ca1330a2c84bc3d703360be419150958ece21e2849c0930d022712848c0591a41423e8219082a1170fc420d508387ca422a830c3b10835414e1d6903a9457065c0cc83d6938b09141484871945a0b345bd47938e1e3ad23b5c3f90d3e1cfa3b0c5290a4a16e4284874b0e9e414c8308c6d0f2627148418c450732078c1ef83fd1456102c3f0876110e21dac37c87490d6a19ac8468ca120a31c7c828508d8e1a3b923b5c3fd07320f7c4e28a2b08161f7c3b587c7182a41ae1ad82f920d128ae0bd8a2c94171dac3e3835a938b0f7c1c7906b145e282c38f85b50db20ff4393886f10e21dac3b087c70fc2102c4e2813f20aa1bfc515506b82f641aa845c71f0b6a1b64393505587fa4152835c38f07be3284622871f0b6a1b641fe906aa113415c20550838a4a14a43c98b1d210630523c9c3df145a32846228b7b02f616d41fe8383059a02743c98408a10f1f843c6c8730f19421682b8408a1070fd412282d9034e41fc272828ca1030edc74e507f834e0fd4145507d8dae154a83dc7e10f7f21cc3df5079886210cc2cf507785f60c9283ac5390aa541ce29c8576a0e302d40d88292a0cb0ca4834506198da41844b28969145a328409e8143018e2ab400e839b1d6a41941b582bb059a0b3c3a48b7b163a1acc35a82b520da02d40d48c15051e1b64269869d1dd6167c3608608a0df042c3668568a0db0c04834506b8816415c3935069848a0fd41eb50678b6a05ba832cea31d6a0ac4831c36b0e91415e82187e0a0a7415c829506198da28b40c0813d1559417e3b5881b0aed41760d382f4938b05dc0bd89c4975f0ffc1fe8baea0b737740668d56a0b30a941e6835aa0af28b40bd8c6ca0a728b46368bcd19420b1c1ff83e1081a1f7c3f187e50ed61d8c3b287c70f0e1df40739053188a03241c180130122023c2cf9059027e327437f905b06b6415c17c82fb1d3a0f5c60a83f505e5416e6228bcd12ca0bd458e81d903863a3282ccaad0292055c29e81151931415e09f83af193a305437f905585f60d6a829c13d155a0e6c02c81571d6a2c741d08113182941462da8726a09f04a40b3504d84520bd2825c62f08a941263cd883f90d61e9a3f4c7690fd11d5e3ab883f0bd11ed642b87b48f6721f43d9504782020072822c53d0ad1410e4398870a083024c148503f88360f441b9503d875640ee1f7841aa0730fd4146503787fe0f7c15f840d013a1e4e3f381710ecf1d9c3c95035813a05c4819c0e50ef71e34439877a8823171c2e9440f8bfa17d409f813d0e150efe20883bf081d40c62d483df02fe05ba2ebc07d02cd17562eb85850ba9) (ReplayFast.packedGroup 6 0x1dfa402c83b10711f7641d88048f1320ec3c447778fba1dda3aec82f0eb9200e42b88028ffb215c3fe477d90ae1df23e0c8650f811f5e43987d68eab21cc3aa480190e6200235ec87d0d791f6643e87d88f8f21f43e3481190ba20423ccc85d0f31002643580088d7b216435e45e9908a17a2415c8430bd120a642085e88b2f20ac2cb4827905a165a3ecc8270b2d1f5e4148596879f1f5c1e747d58fb20f3a3aac7d5079d00263aa80088ebb1d7400451c78e5a18a48e352278bfa1a8a8e0c42f238106fe0c981be834318640d0511f8862447a89dc201227544862169120a20b064c88250cd885a4332128c19704a107760ca81dc83b706540ed44b7886212da0dec193037906e60c981b88377064c0dd41d9832a0762228c42d08a1115e21684568617066418545478866151a0dbc193036d41461f6905088a710b4229444f885a113a238c65108e1475e0cb91d6a1ff10b487f476b8b821daa912c4df08a5488e1dc83ef0775488629e8582a43f04dc00e521d8186007214ac19504260ab40ee428f851e0f4c14a516f83e245ba90dc64d21e5486633986a089d318ac274521785ea41a417b436186c20f5a8b7c18d053645ba423c8470cb9485632586730c11484e20b83d6a42301fc907c00b0191438e0ca837121c50da60ca83690ca6076a8e7c195239d20564398814a41b421c2034561a27a167c08385468ab715842ad443b884a10ea0e7c18d039d482e308865ca3af19dc8eb520984220d9c1dd5207855e0782902c64b238907860ca837103c1480e022801ca17f065485f51c9831a472285fc367217d473e32991cea40319d42cf4471885e160423851ff8456199a8fec25f0c2e131434547a78f4e0b4a16ac18d05a947ee32486628fa721f43e983cea3f30fd41a740698c8a01a28efc64923bd47de35b85fd0e1547d62fe86b6892f00dc040446f885e191c24b846ea3e7065485f51f182be021288ac195222915be01b807e8ad715ac2cc856ea3df08b43354455885a11528f6c66523d717b435b51e98b3a160a034c0690e151ede322911085ab073416a87a78f6e1e9a274c42d008213a28f3c2ab07ad47961b583baa3c70cdc19583d680cf0634033468b8cde1a2a8f0c6c707ad477e332866b0c4a128a8eec5410b3d444e1569112a3b70d8c1eb51d9852e0322274c4e908a5475e1558273011e09428eac6490cc9474e1b683d6a3a3191433241df832a077a248c647092218943344355811203ac06440698bde1992033c63f06a90006033800100d1473e1b481dea39b1094013843aa38b19cc35b510382c2440a76bd1c50d411fbe12683d68edf1dbc3f7484b8c923b5a140c7770fba212c32e4271850209c41eb51cb8e16192c89351c9853607328e3c6a3238b17f437751c38e6a0f5a825c42d20951dd64178774a3831944238513b831644ea8dfc18d03e607343b6806488d710bc2354351835a04ac1a6c35107a20d328dec5250de546ee24c86250cc546e675a91b782a2388a8dac38b235546ce8d991b51d0a07fc75b51b58406082c73f51b39a5a348c1008d1ca3633be4745831f1c5546be0c9803f036d46b61c8837907162a228d5c39d073229fa37bc10102591bce2db85da8d571bdc2f786f28d4f1aac2f686a6a3531c7c2d880a1225e1a1c13491a790ee1ebe42b87aea34b1b6436e8c88a3472afc2878ab6a34308f415241bf8c6606fa2adc55b0b3d467e04480b6a33b1afc378519b8d7e18bc3785185a30a176a8ccc143020a0d3c1db519786ca0f5a8c9d1931bd9465631590a6a32738343898e088343062c01582610341464604480c8a31f022405d518d94560f5c363830aa317041c2cf41e18ca607828c4c74f0bc1461e064824701120a4a8c2c42d0b6e16e422b518385ca46061f884208fb70f3c3f587da8f9721943e5517f851a0a5412380b8a24b05f4892517d811202e288cd1191f2945ee0cb8247003945ae026916aa05740f41d8812c86ab0d540e74465884e11927e3d02b0e263f1a436c02510d9216e30e81a50dc21e8442ac85510b545e618083d6a2ef1c3c7e15175808a04ba3b6c83f0ed945ce081812ca2e345c450386d7140545c636c86dd147d21b60c5847f03d2012c0d080630f3b1e743b7c86d0edd1eee42e87baa2df19740e68847907e211a3dbc86b0f6d45b68a8880ea2d7109c23280630fef1fdc435876ca2d3091435b51678a9e21d440bc865102d459630486c50b3d44fe2e5875284f318a439686a1227e09e28b1c6430cc9458628a8cc4a2bf062c85981a4a2bb0ffc204515b906617428acc65b162d455e529865b155945561ff840aa2a71bfc431c8750e2e1d8e3b188628873109421c4463884e118a8a8c86b0fed453e8a791511d320794742515183fa07c473d514f9cfa3a940f58e8ca297062c0d0475b8fde1d6c424865ca29305ec0ba8aa28e4b1c7c392514382ee288a6ecc0cd01b603646f04da98c86198a360c65b13c90a0e19683d684f318a439686a30d4236a414184db09d609e414485db0b3e0f5c3a986c108360cb43784da98c521cb435086a304a612e48a185f70c0a1b0c8a485b90b7a1d4c37b83f1061a41a41eb827304ee106c81e9053067e0e7c33281db2296453c6ec8e5b1cd239146d48e3f1c62184401691509bb337640b48e089bb305a46fb8dd91b9a378c308803122a3)) (q (ReplayFast.packedGroup 6 0x4c4e36f92f6a58716b438b92c30e4d4c4682b8728a61b16ec98644c78fba131a987c4af098d4c363a585dca6170bec97bc3e725ed4c263178452a60f193c0ed53058c9604d2981c74b0bc14c0629485daa5ff07a47a152fd8f2a206297dc7e910d14be631681bca5ef0c943e088750e4d4bd61f685b50d021ca2979c1a725de4bc6396828ca5df069c1a452ed87e20b6c21052eb8dba1c5a974c6cd06954b9e0e18358a5cb06dc2f052e3895e140a8abc5ef22ad4b861f892c4a5bf1ed43e652dd90f24b6e40285cca5b302cc14852d78b5a1faa96ad1a704c906de0db92d387e20ba496252d1822605ba967d0a306494b3682187eaa5970d3c1ea828ca59314f42b252c7812605ca962c74f084106de3a781b6a56f16b436b8726a56b11642b951f58dae41428e5d1cb0c9647d20dbc1b707de4a8607984209b9f0fbc2104d778a6e1f5a0dbc529036e16ec3a883f30e761cf431486a50bfe1804267471988b215ea265c2fb0fa506de38c85290a5614243a781b7192e329c9508c29199a1a1c26592a51981132e21b83cf257e132a3e1d2bf09910f3e1f185ab014a096608d8172836f1d3c38c8d770a5206dc6288c1f197a0bec1f485b506fa1c7c36c8dcf0f861f043b388750e564ad40b98259079e10040628bd6a56b046c6fcd2a5195d373e1f483250646044c0ce8ab7164a0ec41758422836f1c6428481b7095e30ec2d992b6836f12bc3a787190a5614241f192b5194216cc05281b705d6108c1d88ad1022605cc3c88803099210dc9528cd8836f14ac650874f0e8a449c32587190a5219ac59f819d0cb603b46e781b721fe00e46fc90f319fe4b0623d9000a56b1a1c2d883e30db24ad439552a58b6e177238ccd770a5214ac2848b8116d62dec5c48b9d16c212bc17d83e7254a0bac893874f0e8a1ab421186f906ea0ec453386d902260c943de87c30f7e201c3c488610e3214042408158a54b14ac335852b254a1d3c96052c38ec621d2960cb61173a1b642ee85b70d56409295fc8030f211f763ee8878a57b18c40dc52bb90ea1d8c38e52b9896e167a95bc68710724ad605292a990ee200c26652a78f1a1e126bbc0f3255214a429580ed01e24a9c3a78d76a5670a2c958c2490d414abe2b48565255b01148bb52039d8a05a472d51578bfa1a82708c39f207535de210842307b20fbc1f883f306ea0e9c1d286a70b6638446bb8b1d182a2dec65086d9022606740528173215a0c9a708ca6715a2455c7084d779aee017c56f8b3f014a1a1c7054d779aee4a940528d010d0e196c59f4d779a5a33fc6ce80a502d2131406188ff120634546bb814324054a9e07892a901e614a42958c950e9e108421183ef07e20e9c1d28c1f17022adc59292a7033a044c02f8d3b1a2a4aae02181b6a55303cc295912f074a19aa953cc950cb62c92952cadf0cb62dea951c62703714a865c480a5194d384605286871c214a7e3138655807206ea081c64103990196081830a8003019432a8000a53b0bec200929b854a1ed43ea52298a9a48a294cc503252f1d9441352958bee47d2949c03f037549de3199276a16f42dc2bb52918d860c2a947c1dd20da077a946c36703bd4a2e0218631068a06f2944cabf0a1a2b32943c04108a149b6309926ca50b18cc0238456a507023488f52818fc2102a93fc637090200943098280a4fb19ec128527b8bfa17b437a527988260f5a93bc04708a90a06140806293c701144f1485980822162107c649041e49ca8e4c63d239149d618d861d034549ce3138664a2d718ec01080d109f245aa3c0c4b10cfd04763c0811ca4e311d492d476d8eda0732937c26f07ad1d6e3ad843885af101416b526d8056096c8a5526b80620c640d15269902e165a933c631037949961fa89c4a4c702cc27852618252411292fc7f50ebe068a92ec50d1391496e30f914b216610ea92cc6330379495e01d849b0105495631981baa4a7058c03f5251807206da3c0c7810f41493e31c81f7039913de3e4835a89e313c42cd84f6a3b31904027883f23b20732926c2b70c9e438290ec1012439492e15b90a8a4930e9c20d523b8cee48ea923c7af0fa949162e887d71065490e1808346a4830934304523f8ac6115a91ec5f50d4148ee0458250a473190c8e252378c42458a91ac6210cc948ce83683baa46316ec39b522f86c60522916c64d21ad48ae2db8566a453186c21d52258076189422951ff86020d228dfc6430cd136a63128da8a36f28041c78a1ca22f445c78d8efd03e23c328dac5bd2353159c8ccc59d09dd412e10990e893c7158c82549df93be14444f146678c8a199a3d4c75d0f5145de3158452a2df081c795512f8e9e108a88bd1171e2207b4782511783ea081c77d50e9855e42a632781dca13b05fc55150558202466281bc5a90ba1158683c8560a06b012c8df485b8316216a43ec3e9206921ce31c916e90d70fac8d442798ce609e2432c19521d119b63368eea90bb05ec81b4859885a489242bc64323fd211620191b490871c348bb48418316445a41dc153236d20e638f912e899f133c89340c18a1a0302395c71f0e55067e0c5819e834b062c0d241a38316068a21ec425087920be1bb9054839706340e54467884e119a0e6c18d039920b616c909c8fd71c7c85447278e3e1c9a394c71f0e511f463f587d08f2b1fac3ca477f8fd6) (q (ReplayFast.packedGroup 6 0x942a29c7070e064906515924107ad514616382cd169d513e01f919ea8870ffca21544d8fc2410c9e5544ba10e0efa435c2cd10d551260e182c51d19511e11d8292a88b069c119544387fa2ee2a20c0d11b6950fe00b80c8a87b0f5c194828aa8770c141eb4cad89ce32b2a1cc5ef0bd61c2aa1bd3f7069d50d61eb8a2b04921822a19c4e7164550c612380c8a85f0b1c756526f87ea0ca4937542d80260522a15c2cf058e2bc2832d065191d412682481a2a8534ed43a2532d8a663b8a832c37507c24cb43409065280250a2832c68107c20dd48329429877e1f8482193aaa0cb0f841ba82bb058e504c5f883a118ce41941fe809308161f843c693c8a0cb09141fa90650515509e1e682a0a65b1d4c1ba932d28020efc3f0878d27f62e62a12c2f71d59507e0478250a8030b345cc532d87c20dd49f583bf0fc21e34821932d2802078c0d3941ea8471d14a10d3b50e8d507e12983e108ea4adc66a84e7197210fc76684391d1550760d8828ea65b09149969418a83710fc2b5532d85b248cc95b8cd50252506c21f932d0ad5506e6648cb90a66143c80c541987ea0a34a0bc32907ad4fae1fa82bb058e504c5f881a727d5505635a8608a8270b3c59d541186520a4aa07c2c7220d50363818608a817028499ac50f266950261248780a80f0ff484454058fd2102aa01d05102161b342b5540185ea3ab29ffc6b30f0121ae1f0933710d621ec1e487e908194ff62ce84eca7f716d49b953f9860249fa9fbc3d505254fd61978292a7e70a3c149824505e94fc60cd8266a7df0be41a553ed834e08e29f5c24505194fa609f93e88cbb18e432e4001805600029e1c5c520e54e8630e93c2a71b0b1c9d053858a1a4e12977c17927194b461f292d0a4ff0fd4977525b840649fa917c03324b51c86082922e8d7b1c8435e53e785b24f9a9cbc3e9272d4f261f693c8a73318c49cc4103809e040a9a8c3f326a93f1e7e3870d0e223f1291fc62f247d49560239254a53f0fcc9a85225844a4a7a24ec49d244906fe02381bea42b1d1c90a8744a7d31d1c3a2813d0c961c2a9f3c6b503a642829cbc5b3272d4f962d9920d272d4f8e2d9840b210e4e5a9f0c5a907ca05e42e8880d27194f7e87f84e905154ba61f685b50f1a410c0b792e920a14f762d6811507da05ba9edc3f702521bac1a553d987ba0b3420353d78b5e4dca273c5b309cd4f563a98746a7a7171481b53d187360efa9e7c2e908414f361ea83d1034e0a329e5c3e1256d4f262da8170a78f1a7c89144e7813e05c226bcbcd18da0b1c516435f89ae139c2cf435d86be0f1c1ae48218b9214e44108574a49f012c927523f808a48fa76bc6291dad4f1687082e103bd4f0e18f81a2a73308749cc4847908e07329e0c3b1045d10e630f8438a453187c0199228a4bf02cc3504439806610e2914d229063e497a859c0330c3e452a21cc4392166452a935c61f24d54efe08d8115137d4ef63088438a1ab435439453bb89ba43fa9dcc621246e4ede8e88748a76b192c35b49e993d202944ff53b3a092452a9d8c03d016d4ebe07b80350105197630681f70cb94eb62da83ed0e514eae2da8728a4db1ebc3f24bdb822a2f6a3dcd26d0f720b4a8b5c47f22d51e9e14d87a723914ea632691c4897712ec3ec47758c5600ec24d8774a74f127c33549dd80f219a24e9c9dd014a274a9d2c6450e914e8e4fa8a2327430afc4f750dba1b61a8a8a6d14d014d49fe026927ea4db07f4936539f808a1bda233c04d08cd4e76216842f094d1e760d8828a8eeb137422941a18f3a0182000c00103410a0631b828080031e8c3ba8000a73710e43b7806290a321443f984388f7343f43dc46498c92077289cc5bf07ee44e29ccc33d03714e5e0528170a72b18ac3148564a7270ff41ab840b27231f2c3f1538f8cf2167a9c6c5a925a14e2e0a2801ca71314f42b35387885a10c427653858b4a4cd29c1c6e50dd218229c0c5f70bd61bd29bfc4ab0946191c86b537d8b5205f49b9482189fe1d963b28820a6f716a40be9373101a17429bcc5150b8e4dde2d4817d26e61dfe40685d287871754072826d8efe20f2133c26d0786099a9b9c3e9013a05c27fac17d11153f7e29a84f09b173f7c6c5847b1fe94b761ee82bf26e520e62d292dd10714dd615e9373847a09a29b8c5390fb14dbe3b08530a6db1d842ee52eb871e4baa64dc6d90dba326a9b5c74f26b14da63a792e4a6a316ec9a853678f660a7a0edc65303b54d962d387eaa6c70fcc3a68420a6c308f4160886aa6bf1b7c192535d87e61cf29adc74f0bb94d661f783ad083d4cc69988874a6af1f0419153558e9a107a9a9c3e3033a0e4c193533985c6106a974c10b25d10f3e1f483cf0dbe1e5443d9338a6a31d4439e534f8d8a151a9a6c3ef083d4d2e4319050a6931d3c2ef53478c5a06e29a2c31302e54d0e99c909502e54d0617d837d06454cfe3d8876702e54cf616f8420a6770b8c82953398d0e16c439553378b6220e299ac4af09994cce03b83af02cd1da63b48868a663205c2a9532f8eba20aa996c6cd20a14cae29492b8a65321ec8fa532785ca0e9420d4867900a219a992c52d01f54c162dd83f90e961cf43a287470d2a4c12991c529264316e42ed531f815e02a400e531d85ce069c117531b86020d2a98cc7c7262f1bfc4175315a10a1c9a40cc7691031) (ReplayFast.packedGroup 6 0xe7c20c93070e8553f6a7e8d54a7b746cc9ed83a1073e54829edd3db2a5e46cc06582f52a63106474d8bf10386319aa97d1b32a0e0fd40658b15083249bca91c7450e8e192ca9151b3a7b646cca97837121d343a43a4552fa7b607648d9552d80b20e14691552b8cca458c3228742a6530fb48338795265154a62a3859eaa4f4f243bd80e0aa1b54340ff81f31cf5543668f81e71a3953d6a7a81f503e634b2a7ace990416347a8d9d3db01965434180813d29ea0fd418083730e0e0f5c1378349167644448d9550daa4e319c5f881c32a19549e9ed8b3a865f0cbc1eb552586060f5aa91d1c5230d548606582f4a9eb0fd4a7a807eaa3f3d5c6aa81ff1e1554761008e7aaa371d9c9e454f5836253d29edc2e527b55466a768148aa2f0e245505515806a0a2aa89c3f50841544698381db0e85543e0068148aa1b0e1c747550b85ca40f2a84c0370699541e201946aaa0b0e6c74e550380b22cea848cacd21222ceaa80c05b02b953fe2d884c30e512c6e02c805b163553f66a181eb1b4153ee28980e6a9f30ff41c0840aa8b7419c828810b28b553de14f83cd06ad53d601b8346a9e753cc1cb8381161153ce549837f14a12aae02c805d155553c63a98eaca9df1d4c75f54ed860604041a354eb87aa0d3a82cc7470e8a1ab437c9058a9d30f8439346918e121d22346d3351991178e34885e30d19526e1ef949aa9cf04a41a653f787ea4fdc1a354e58d6a1d22a71c6b50d66517aa6fc64b23d5417682e8292a973143c66453dba9723382979d4791d5904d6a4484e681ff04f407f411da0f204d207fd4b901fe047467080cb075e4bcc17b837528260efc3f0878d27b5535e04e8db4a7b70f7c9f583af28260dd4a6b948116764f6c64f866b0cb63a92979c24506ea0ebca0983bf0fc21e34a5c83df04a60fdc1ba94810f8a1dac375833d29bd0476a71811d1d7e538c97954dd835a0d1aa6ac1ad06994bce3a99401077e4bcc3f054d38d6a439c15c53eb821604a49f553f1a0f251c29f5c16f02d616bc04e8b8ea5e71eb43c683f728022e64a6b809d29a61bac09493f0823b03fc979811d28264fac4d793e70d2a1a6ca2f411da9c60fd407f811d25e64f1ca40c3df18ce32e41fe920d09cd4bcea5c80ff2902047612283f50ea6047415d941327d64f9c97986950d360c14a3153758d2a1a6c304411d8ea609141fa80cb023a3a74a4593e720fe4bcc9e68199060a1a7c34a872d0d361824a528017017104761ef8753048a52e416c948b077e1f843c684e720d20fd41298cb90f8a1dac375833129bd03fe07f94b901960bcc08e94d526ea3382a6ad479288653541ef948922723e0c1c18b6927ae3172a6bcb9927ae3352a6ad4bb18d104763a9811d26eb2fc4a3c944306ea535c3f0878d07be1eb41d79374a9a717042df94d4a6eb139c1fb8b99167632e404e93d726ea170466a868129a504763a9947928860f7c20687e10f1a1eb408e8bd50b82537208ed44328f20f7c20687e10f1a1f7c3a994e507062da49eb9373047a31742c5811ca9cb032c1798e9ca9bb0fdc5a7809d27ae05ac5f2810b0dd64fc639f834d0d024fc208ec11d0fa54f6e375941a823b0be49ed40ff87ea52e4a6e837501fe33849e3947928860f7c20387e10f1a139c65c40ff819653741d782f528f21d4c1ba83bf0fc21e343ef94432972052c1ef84e7218633941fa8253061a1dac34f833d067e0a341478ea71cfa387411d80930c3200bc3e98171034a03fc2d7811c99671bfc65954dda9ba0fd4a3c944329720f7ca4093c729ca3afaa40d48118d153961c194892935538e1c18c66a9c30a4c396834ca9bb510ca3c83df081a1f843c6875329ba069ca7083df28f210343f0878d09ce52e486154e187ea1dac34f86eb29c2537e149809329be05c2a70c3d5068e042c0b794df8b5e3352a6ed4790196522c17a8e9ca9b716bc42e54d9824a0d1aa6bc3df080d53561ef8cad09ce4f5c5bf54d38dd61cfaa68c6ad299f1be43a454cd88b23e2aa65c24b07ad53262cc859d09e952de3c682cd296d531e13194c583360d32a61c199127d530615893d4a97f1ca484a93c8a97b09241eb544d87c2513420654bb87063e0aa5cc72328d552de3f0840ca96b1be43a254b38a26116427f54b18106059aa57d2e9295b0be43e954ab879a0a741ac54a9860641a2a53c5b507da527c0b754a5836204941a654a38ea61d12961c6d72585528699b87dd2815527e84a9050a93b1ebc3c8549b89ce313a5eac4e717a952660d8917ca92f03440ad549587ae524e04780c8a9231bbc1a5548f87ea50c41eb548d8dde0d32a45c39907062c22a44d0870819521e1cc839b14a1502e2d8868728155216339828ca9070fd41ea832f051552061c18ebea8ff0f5c12493b4a8fb0e6c53b547b89660322a3cc2c717e151de2f591eaa8eb0f5c12486b6a8e70f541e98348a8e3031c00e546f89521374253546da3160522a35c7531ddd1b2e18286caa8d30d241a580430375519e0ab87890fcd519663383811599518e4d789ab0c1124fe181801c91bb0ac49f586b30d6a09141fa828d034e3a74836945f127e0dfc46e546183ce10e2a2fc3f520d228ac1828608a0cb419461c53fd8b7a10fc9fe8564a8bb0fac2da93fb212a1ca2a2dc6cd069d5166094941aa81b1c1ca06545783be0ae2a2ac4b10966)))) (q (q (ReplayFast.packedGroup 6 0x52b6aa68a7696ff027404f8b7ea4fb023c93e54499b6a10646e34ef79dee2b3a56eca6500b22b72953cb6915ba0764a2448c7918e0eaca0951238b82448c349953090b72d3c53b8af117ca016408a93d7254e216aa4fc6cf0ead527637f835aa90f0f74206547d8f0e055a949d45125260d1aa34d45509e551461a386310695504ea28948717894fae1a483d7033608ec132532f869218b4a344ef780b22cf266ed0e104611f56a2a83d68f631a1c77b41c7838e0fdca4f832901964cbca3e948705e652741f4809d047a3374a0982f9295a1cfc34082690f621ebc3b393730b164fac1ff87d4a95b08f404e83e9290e032c2d085c110ba02f467193eaa93b4cbca825487858e0b045b9547da65e0ca40658bc501fe5144179947d1d394cbe0e3874d06522fc40e383f7293e44e439c873b0d0217045cc83e9013a0b0411e9521293a09a2642c12929892e6e09294d4838f541c6478c85293e0ca41f78bf1290e071c5cd9059159e0fa411e941319ba0be418094db18d1071e1948bf1290e0fbca4f948f013a08f4a568301282507160e381c5265d536e200838919ce1f4a66ec3e90f161eac0b58cdd04c5504e1f483490696066c085941282bb0e7402c815ca98f08f413154ad847a02741f48329290e1c7c9fd878b0f221ebc131819b18ce0d2420094aca827504c0b54cdd82165312642d49f065233746488bc516e60fac9fd809d058208f43c887950f5e21ec131819b069a04a48fa8c84a7d70be418087d30802310266ed49f06520fbc5f89487291e0fa411e94db27d60be4180881b027e531c6348cdd08021bfc3e985910b2a15daa63c23d0e3e319c20087d2a7d702741f483290f161eac9f594c6a9b702741f4832906920d2c0cd941327d5527ea4f83290196555437582f32a0a553c64794791d3a51f4a6d9558aa0b032c19482f316e603fca3c950514c955661cd8ac2aaaf415c2065555a93e51aaaa9d05720a155462d781150aad553602c8af0aa931c2c3a4552d8b7a13b2994c1152651549e1ce815aa93f4d44a4f552187d24f5c656549f8d9a523ca4dd48119c1523e1948b98a90f0b045cc5481a93e4feaa2fc1c1045d504ea4e8262a7f308047a153a58f2a523a919c09d2a4d416604e8b9aa0ab351c69982011a993beea7a8d231d1e07dc75b48c7918e0b041628adc918f2bc41658b4e90b7057453b46b98736231a346c64327490cce28780e486530ca4a0986950d3648cc3b5833301961ae434685bf10b64f9c834945f065610cc216856c90b70fd412281a705b20a2c1a8917c8d1b0ca435c94130d020ccc16c83f5048a069c1458093290e48cc3b595491df61e444018cb90b661a3235cc3292466032c82c95490666069c1fa93f90b7e1ae41d09055029214f42cf809101911ae619493f90a92521ca3c83df24661dacaa48333034e1c8c129830d24fe0d3417c83010216510c20687df0fc21f1c3c6949b09ce05ac55a809b07023af473f885b0d720d6a9fcd487065251e41ef92330ed655241998efb0f1a1f841df840d06ea4fe4a215233865248cca09906d0e5a4164aa48c8f28ca3afc1969068a4670ca4a09869f20b2323ca3c9232a8270fd419981a711ba032c8c352ffa10e102a919c3290dd655241ef8efb0f1a1f841df840d07fe51f246ec24505b20a32199c33320b22374aa4923291bb548446e4f118b5e54b277dc3df2aa216bc65648dd91ba55241999059246534d6a098c8e8f3b1e7455048dda0b250ac751479d867e1bac70e811519091a3e3478f1125fe3572347cd3503ee080c77d433386524164aa695492a261c8c129830d290e1e7425c876b0d3e1ba475c906906620ccc73f8e1f0c3200bc0d2879f109e1a3c33788dd1d751e763ce954d2a924164a89948720da0aeca40555187be32b40b784e7022a2ad2aa7c0ff191d55363ce9521a0b25482a79d4f32a822c52aa5c5af07be54b608a816ea36707ac747479da36641b406591b32a921e7482c952d29e6504c74e552d962a2a84a968c408f3b09143ce5549a0b203fca43d059191d46ce82c942b23663a7407f9486aa870f54198828caa631d143a3864b0239544ea438b15073a2a82a15d42b162a0b145e2505987ea416417283ab0835544666a8acd071216bc0ae92a702d9416619490590e9a4bb282cc3290e9a54445789543073e2c2420083ad14a20dd419483f522724f1c5988b230b56544c15d8115013e05b43c587b30f8e4162a88d543073e552420c95112a8655241cf9530aa930ca43a69512aa8f35847a381e91e2934d669a81eb1a89551608a9074aa2b0fd40d89514aa874d441945541870e0e74549553f87ea1ba434d8738aa7b027c0b6553b87da139aa9cc205041207bc7a7528f87da419a6d0d0e30e910ca6a838329191d0da66d081fd1a850ca61b483292a720b6c1d5928e8f3b0fd4a99879ca51f0914a69928e9aff11e46bf432986d20b6c81e83289aab35546b081f11b411e763ce807e865354e41b4824505b6534c8349419065248d48a78b3aaa73446c1b4553787422192a97c05b02b5516e1f6945aa97f0fb42da94beaa37024ca8d548f90f61caa8a9d15320a10da6065948f06d254bc1fa83d506520a2ca9ac0cb232154ce01a807ea76f458c9db552faa0e0da48d953db806a02028d9c3f50836323a1b4d1b327b60844a90821106d2) (ReplayFast.packedGroup 6 0x5122accd35114c9565e02880e0ab2b0fa43c687ad0eaa05ac189c31304c51ea602787a9020551f6a3e878e839b18fc0e65593a11e1f84ac8c38f081555d61f69574ab1f0ac4179558d8a8214fc185554faa9a0bcaa4dc3d724fb0ad493e4a6594ca33825afd49b1c390c3e3c587910fa61ebc1874a6594ca2d7c9fd879510f6420cabe503f83a20b7c81f430f879a0c3c131549b807a467a5afc08b16be16d43f588790ece04f4aa751538e8e1d145c9c40f27692996a4d808b16be2da436c837d14ca04fc8a98b92a937526cabe558b872a0df4549549b8db2526a86dc62921b529960458b6916be29941f2954f02260bec36c8dc0ab130bec36c81130649561e8418afeab0b09144e2828d2b0700fc31381bcab03080c7be42a783360c8a151c2a707920a8aabfc6230ad555f60458c38aaf7189c1475579a9b6167489a55778f2a21ec841479d8f3a420aabac78d2086419c18e9050aae755c4417535f82364d7aaa7c5b52a9d55c69c88406aadf2f14a21956b080d55b61f285af023605baab5d08f0fc14c4e2da811b262555a63f0955187fa102a849c3ed0b6a1e348219092aa9f4b449fd8a64aa0700dc09654f38f1e1e543e0887b06421ca40cd86810519532e36c9480a91f17ac3785093a792424c3945453862e024c34087d304760a429d2c13706154a4e082830aa49f011c92c52418f1e1f0419051e7880e41ec19151b38c461bc2848d09118020e2c620509186f20dfc605506585b610726e0d0ad06491e7643c876725a11ae6006807e865316d497b421d8b6a0fb49d293c8835f0a44146803f24cd03fe8d98eb68117087419480cb01160e7c1d0950705ee3a8a045d06507ee03fc0459551043903fe194808b043a37048489507060207441b980ff019641941fb879d1d3a36d4ab491e7069206bc35c51e786020fdc37486b98d72514a848c2df1c21370607f80cb06520bb4927808b20ca0874708830107ee479a07fc08b20ca0fdc10e83011b824294a6c80ff0272253c4a694cb003937060658329011641941fb821d06021e749a8832905da032c17b80ff2ad236d23cec79d252536ce01f803d068d1cee0659502843b022c14b8329061a36cc39d95071b82519410e809d291d370639d954e9b67022c83283f714560ca406580bd2aca17048488dc128ca467ca83800d007e00f40a48db324821cfc1a786990d260c143049415209149061fb8a2b0dca1ba419694152482412638287489b67467c01f803507ee28ac05e91232aca3a746d994f305560ab4158872d0f0208d43a4864527053706848954e9b67216c8cf421d9b6e36d41dd821d042208a411381e31b6236cc6e0904919e555a604e8b72aa0714cca5c8eb28e774194ab595030e9a0ca483283ab05da0fdc39d85c128914246194956b07564194176956907ee032c05e95330b82540c848873aaa070ca483295692ad60eac3759502aad74d448325569aa9e41941d69350a527532c949556787ba0992a0ac6b32829540e5cc8c67013a540a997c3f7265e1cfa9d8d137171d37861a5804306912dfe5bf8de0a5274ec49494de1819614cca5c8de0aa2314fc2cf54b9a97232e2a81d50319aa544408a8accaacb005c00880b68f3b1e741eb54d9835a5362ab1c3f70dd655862df873ea0cb3384045832920ca541c919d3d5056253c2832d06506520eb41d592331731424620c9090aabf5534210523385da2b3459d80592465512606580bd16fe5122aaec05b01cd556e225812b21b155662de84f50b3a15b2832cce120ca51aaa56d4ad1991555622c8ed0aa9b0ac43a35465a8ca5532832c08b07de106c83295518602479a832c3ef0116106c16f955120ca3ad2aa8c08b07de106c15582b10e9250ec15682df057604fc633870b0d1a523c59d83871d1e3adc0fb9232a9eb543493994f4aa2f2e3c01c8346a49f0bdca898e9ca093493c3098025209153cea7982f71d395196a329516aa9b519462055418d0e32e2a9ac5870aed540ea818accaa43189c311834caa0f500464755058bfa17d438554dd8a7a536e21f90d8a95b144c64f523b8c521a8a434c7d110d1194e329870aa16311647da4725a34e1c92832d54116120e2452850599efe3c341308ddc971f0d1ca2881ba84d7469c1354b1b8a7a16f421f856495bb17d43514aab82860072463c53d0291216e01e803f06991e761ea824b016e00f4a6e42ed96760b2c5cc41c78c9e077a045caab07ee0ca40e388c701962c6c1cf83a105da0c041eb808b1b6a2dfc2e0879d0e7e1a4ca0f479d8652071c46380cb16360e7c1d082ed15560fdc18083d7011636d45bf945507460dd4366833d0dd61e7473e885b07be0ffc20387e1102a3ab43968ea72162098421a8a652aa22e3a045c329038e231c0658b1b073e0e841768aab07ee0c041eb83a3017a54cc91d808b0b82348439f825115ba52b419e86eb0dd21e742fa885d0cca07742d7914f16612aae19481c7118e032c58d839f07420bb41d1830d155634840439065019654cc82c8db496370ca40e388c701962c6ca6ac2f31d452c6e58d83f7038e0ca406583ab0e9a0bc42104b1b8652071c46380cb1636531617994f0a54f16f48804b1b81960ca40e383ab05e2231ca9a8db5075a2c6c04e92a69def34b468f81eb1a392c6e5f98b4f295a48ca555c0cb1dee41945558b1b14a1)) (q (ReplayFast.packedGroup 6 0x2fcc36c838f26954e4e14586730c5a1a8290ac3e524294c9e0cd9446a42b3704ab65099871e485259bc08b166e30e2199c33309cd333e37f8716966f2cdc18782bb083a022c1f2903f264e510c9ae8ccf1802319c20382fb0fbe1f843e3878d09ce32ce09f8cb306b5333e187841d05762cdc81f932726ba510c1f2808b081a30043ef87e10f8e1e34ab6909918ba0bec09f835b0dfe333a84cd03f05760c3c20e8b37264e022c2e090790ed642649aec08b0196425c60083b70e75425ea2183e50d3e1dac366840d18021f843df9096a64f0aec55ac13d1569491e51593270e792ad6a2f8ab507fe29dc0899467077d2ad61f280cb080e1f843f1878d0f7e1e1c273921523062ad290ac69f0ed61b3484bd493212e461a8c1c11302ad004e00980c8a13328ac09b929107ae09c4123826f22f60484038844b009140fe20e8c8e966f022c61c8b37057610741f2903f17e632446348401081a1f7c3e387530e8a1be4417503f883a2cdc3a983e50576107404587450df23004ab78ccb08020bec8418a0b10dd332eab58bb9220e3102613c4cd0e892cde0458c39083a1d4c567c41d01161d1c3a28703099a0ea45678ce0965710fc29a4acf81161b645678fd1071e323a567d4df0de11336a2f8ce31d7d1076187808b07e2107412282db099a1d349e3918315fe2cac59183e50b66027c273879110064cd434095c68fb72cdc1eb44db905a56ea266c30f083a2cec1f882db20c21f6c0458c39048a0f5c17c808b07ca562c26d946529721e443c7879510061f0443d90832b92332c65d8113095e16cc04f83212b66133226dd58b09b656c40499099159d136eac583e507ae0be43c787950f8221ecae4811327260c841928acf0336136c6134b37ab720914a6987470e8a1acc3638609061620b40d58013001a02e414547db85b60fc41d295c328921d0481f441d8fb60c3c045935d0b4216fc20e8b3115fe55b408d83e50f1e1f0440b8b3716120bec1be9246966f1d348998b37195b1b7483a441d811630e43a683f105ca10741ba944920c24d742df93c707ca32b4acc878f0f8248545dc8be505f6491a90ac3f105ca1d34a248c67080248529aec3f114561d349ae93278d2a54c290ac2fb07ca1d341f882e5083a0dd48308a2b0e8a4f1c56689af1972044c273878b0f1e1f1c3e0949d064a336c36687010e721a6c90a47db8fb62bc49938b090802022c57f8b0905f62cf42da86d906fa420c97b886f02261f1c528835b027e1bfc59b53278fb62cf42da808b15fe04f4ad047db861e4c9c3ed50ad8e8e1d147d2864b0d7e1adc66bc5ed0de113662de859f09b215b2613c6dd19ad1f6e670808b187216d41f882e520c242b41f882e520c2309c3ed51738d020a3a265c4010995309e1f882e520c2024cad8878f0f825732199c7910efa0ccc6134acf98d20bec567958b05220a2c1eb869d033606a492085a10b5e335cac4958d06be45cc2b655898d861bc2856ca772b12428e85692d08fb7562c84c823b0b6a1c7c1f295772b5e4b4420082fb0fb621ecae450998b6a0f9414583d703360be492086d92b92428c84c524187ca044c92092d089b716f41eb828d09b6573eac6859eab13562c1f28a772b122ee2ae6d58b07ca319cac48acca64f0c3c1f89326ab9702d414555c9a1062b3a2a2c6c90a8a0c2aae3c1af0e713006ae38c011815571e1c7837d18810c261848372ab8b0bec19155c385b2074485055c19b6e3acc06b8e9cab7f027c60e55bd8db20872addc24503a60adc30486970f0156e6301801b061556de009800d017156d636f85ad022e4bdaad9c68103362372a32c3e509ce32eca328ab4ab630f949e4816b02262b3aad7c3e518d251945494cad87ca55b465655ad858e04d61ef8134a3cf0bec1bb91e6ab5755b484a92d6ab530e3497f92d0ab4f55d4a0255a58326065411855a3a8f2323aad0c79d14a15676257850f0a05370608d8dc0ab3706a405a828ea9e704c408a8e1ea95b00d405c54658226419a9c9c3e50b6a53cc8334b5f8b6a1e72187c30f17312996aa68eac861f568404e8a6516be022cace82cd28ca30e41c7809d059a0fa41df87e10f1a4dcc0b5858b021e046463383fd061e063c11f82fb077e1f7c3e38297027e20bc9c986f90e921ad486b87a905623a7a3d4c4270f51519604580cb076e5194acd8db7077e0ac48cf87e50e9200d4020877d08e6039428484a329595686532808b2b3a30e4a83809d07d20e3c1df87e10f1a05ac089959f827a2b32aceca65191d566e1db94651d395656a838eaca8bf0e3c1ca8aa0a247044c0b54a6594ca1d34891533d8b664cd2891ca6516be2cec1f9933c862328ac891430f813a56543f093d9061e0c42a24c3a50839504e08d92478dba0c925afcb5f17310a9e36682a699c70dac1db4b5f81162d7c61c4c01870630025afcbf1013a512406582f32826338c92383ff08022c5462083a9154236d40898b5ea48f0dd411e83e92826491c3f08407191d491e04e878d2b2a162c9b94ce3a892032c179941319c60ffc6474ce3847a02741f480cb1d3a0c443c687e1081a338c58a4311813a0fa49b9816b0b160c42671c23d0f160c3c3d98ce3233e0a7c01f803528bd0c4618c8311248e098a187c3e3061d5126a248b98ab33044c08d8ac2a8932fc453283f30e9a28ac89195990582) (q (ReplayFast.packedGroup 6 0x34d409e87450e8e192c09f870b0d7e04dc2079105294a30047c140db95e20c3c1b2894f06da449409b813d0e8e493409f87450c960bb4065840f0e1644142f781a900e24bcc11981610cc62cf49bf804101b52cf629991bb016a0122584cdd919f6034c6ac4af1861e0d9489287450e8e55345c940db81b6364406a8d0481b7036c0668e06929f05ec4a6436d82f6253a1b2c30f05da0fc420f92ed08420aec1ba87450e8e1be4356836b06ca2bc49ac836c95e332cc65d82a383860a8c96f835c86db0bb43a283f1083e0dac3a392ed211e51fa1b2c74507e2107c1b587470d5a4bb421082bb05ca33745848af1212e4d641b68401167a2bfc11d871f07da0bec94d430f861e078c1b2910f1a6a3ab2887c36523020bb25bfc6b902911cde01c807e86cb032c1b2830f03c62dfa1b2c2ed0e6e09bc16d83f1061e0d943a281e301160f5c363830b001a06f42f6942086db47849f4436585da1cdc137836d07e20f5c1b28744a12f1d143a3864b07e204fc9f4910f0d8e450439c5091a0f2459239bc73705d9416e32191ea8e6f0b6c1f880cb2a450db618782ed0e6e09ec137841f01160f5c75f90910e8a078c383836d29ea3a6c01c81f5037a189c7794737861e078c065873705ea3afc74581e7055a3a6a617c1e71e512dfeaa682f496e70454617473785da0fc420f42ed81960bb484b9507234e44945b987450e8e49f4325813d027e553c39b90990e1617bc36383d707ee0ed40dc92cf2122067478647378196425c8d3954f0e8e449409e924d026e04fc3a2864b24fa541c176840f0e1617bc30186050d8e0f5c1fb8c0120b6058c8828737007e06fc1118b7f21ae4d36253853496ff37646b04737a12e469c3a28747224a04dc207864b027a04fc38586030c0a44141769507249a032caa785ef24fa1b1c1eb83f71802416c0b181610d7e08cc33190d70e6e01242218b7e8e6f02f402085c10946139439b5105a8e24ed282dd2f3220a01c401f905aa5e708c4117807d0cc54b3e0bd8c0aa53b0c6c18c8e4aa34f425c065830f03c60bdcaca509785da0fcc06587450e8e4d44210836b24fa425c1eb8ccb211f04145b442ed85da42b4847509982f62c52847c7470e8a0bb4847808b027a49f409b909896e705ec5b9518d875e06b4038822ea15b05ec647509987f646325b4c6c706150bb68479359187233845b482ed211e4d640658747212e492c211816327d217bca9581b90d1e2cea5b4d08f076242643a2813d16d24fa435f86d906fa3f4284cd08f0762108c16f82bb07ce1c7c5f88747047a1ab409e929d18cd425eaa682f0a11f032c84784032802449418781e32849423e647908f02ea2b32847c745061e078c84b955f2a9a423c2115097861e078c3a280cb05e2108c210908f86d6488a12cc3e50b5e0962833c1c3070e509c973503fa5be0a8a77cd1a704cd33760ba8a5099970eac9a64cbb82ea29da659c175152532460fb8f4698d32cec0ce8b98989f4af49a391af037e4aacaac4c1d88063072613c3db06492fce1f0872897734b3c416429985320d5a59bc11720e926ce11e83e30ea920b61f3872a8e7717ac3168cdc89b70ec421143158f5a1d5418a8264899b3384aa08b98883b0fe49e3430f861e2cea199c38d28964b42187c4cd06660c3c122841d01162cdc5dc8bf31366022c5f98c01048a032c3a983f909b60f5c0829291105a1ceca38853329720edc0b081a91dc23884794831f18712fce122808b2b8604f40a3875307f20f5c3908bf30e763076a2f839b15091cee39d89af10592fce0458c0b129e517c416873a89b709141fc83d727ce0b643a490a10d8e031c26d830b001a02e49ba89c4905b0fe43b5882d0d86505259bc4cd083a2cda5ead55127220d7259bc7230ea51f6e0d495ca899b107404587450fb6133461c47db827a032c045830f06662cdc5dc87db07f233823edc2d9048a1f6a5dcca2b07f226c24d9c9b32b722e9e1fc83d6966f55f4045841d0e8a40fc1f086f9166e319c417837727225542199c41d06662c5457883ff01162bfc1f2942b061e032c20687e10f1a1efc82194332b0e2cf41fc9098959f0f94ac94333959e0c3c19983f9083a1d4a595d08f0fc20e3c1df4acf883a022c5678b2b174e50bc6054b2b959e0ccc187841d25e62caa59bc745027a1332595c3f91922022cad186d921592b3e0458c3906660c3c1fc83d9083a022c56782bb0e8a1be4266813d28862ad46658c68959f0ccc18787470e8a192c1fc841d011632445678c27027e1c2c35f86d91df12ad61bb9572922716f427a8b2b09e50cce81f83df166e1074187808b12262ad45d395bf183a0b1c1994ab587be2ad45ea838f0f1a1f84a3c83be956b2ee41ef83ff058e10343ef87e10f8e1e34273838f156a313c9ae82fb19652ad61638ab497730f7c5dc8bd50f2a21ec8418bf297730b1c1ff83df081a1f84833878d09ce32ea489c08b187228ac81f83df166e0c3c045944910ca510c84b891317720ddcaa887e10fca419c3c6877d17e655b434f876b0b822f9436694790dce1b8ca2991e70c12066c346828f0466024cacb5097a88e40fca24841d061e022c06582c7212e1d4aa29c4b12b9e52f2833c71f0fc2410c3c687df2792419c82894532755512681f841d061e511c3a994791569511e81f8b37061e4f1c3a286f9285e) (ReplayFast.packedGroup 6 0x25ca4c3c42f0b8e142421684a1094617e42f889871122585e03d8664930f261c284851b12f6585c09f899b265223324c3c5c70b8a261ab12c5b50ba153fe1f6878d208653fc9e45403931a14344bd495d8f1a410ca01928e92b7256c286895cac47130425f94beac431e34821928f0a9a4142b0fc42d086616dcaf085672c3b1b3408594a6abc310b421995e0a70f10c4216938709de1a04b0dc093297d58662168eccac2f10c421684330b7a1594a9684ef0d9a1a04049821ca39b153421e476f8c22121c3b791ccac2b058c0a456139b2634e40fe8d5aac2318a4396919ca613159c9848568ac1f3b9475182071d69583628b8511194d527e59d865b193d49a6a4f884ca1130fb484493ac8f4f012c0f787a68edf1dbcafa476d83de033c025876d2be941d629c926920e9582e07c8086ac1344949e389cd02ee28823d4c18d0f51581e8c88b08a31f00fc13e80eb231d581693b8525250918e60f8804f0c71580e12e914a9b9b09746e65601948a1a1c51955ff8c86193c1195199a33215b2423c9ef13ca0b2451146398c72211a73dcef7040607dc73d55fd822a51f478855fb82f6139aafcc3832aa157de08a8179251e20349e950218c3e4082a3ac3f520d251d28f8c03723e1547ea8f81f303ce350aafac04b03de018a428c4c5005a21448fe55f38c761d5aaf8c31b1fc557be73f8e8f03d2348aaf6c033034957ae06286b6abd340c40bf9488abcf0dfc1c08a52abcb421c94755e38b7a13d2634cc69187157862db8564abbf16742cd8564abbb2e443438caeabb72adc0528a66abb3576469e8d6d03ce353aaecd5d903fe07cc78355d99e3a07a47a8515f8b7a1592810d15f08793f06794902106363f02aebc0f90845575605982e9051d574e3bf816caba30fcc39c50458b6e4112a1bc3f5034e50daa08c3f507aa50429cac5b50b9a42ec8285201a72a480435055cf87e61d4421055cd90c653a2ae5c13728e1572620595c78b121752adfc377081156ee3498780ab731a64373873eab230f6cac85331a5ae1b7c998553d87ca05ba9ffc5b32a792dde1ef8b7697370ebc5cd53a1849a4ffa017c02f27414bbe1f292eeab43009479453e587d24f9286ac5a721a952e61ef95a09ec707f40f28f62a9235244a5c55b3a5825124ad8cd750906364aad7c3eb0e4d568e1f481709a77081c10281f91a752dde1f48b76a85f06c4a1755a1a5fe05c2acccd5903d23cfaacbc62f08ad425684a9336a0834ba49e483d5208119fe8718582849f093c33f4d639ac611e46b24faf9f5e11ec7db5595a6ea1142a98d2c12a61564e1ef912caa6335d4a988d92a9bf537c6c981f11a9556362ce859b0ad1562e1fb873eab131a1c70255878baa55f62c483beaae713146de556f83ca07ec6a45539832654e2a4cc3f5051a5264148556b811e0f5aaabc3d50602515a5bbc3ed16ed553e006830302462e3aaa1cd211d4a07dc7465541890e3f729f1c3e927c53d0e97488329a9b35347a142d585360b52a95c3df02e14b06a9592c11fcd54e60cb828caa6b54ac6ba953188f23602a95c481090e3f52905c85b231d42ae90590ab2779548e87f844f224218bc1a655079ab207cc79f54f58c46189c1a454df83de08247b642d58c7a0b529d5c17d14114dd602393aaa5cf33e46ab80d71acd37661fa954299ef0fdc9c1873e96134b9c5848dd901aa037c67b52e7a6ea4b9aa5ccf0f1e8207a46ad4d4daa7235340f882071a8d3536a9c8d4d03da35aaa52c5c109d95246a488d4b03ca34e2a48c1fb03de3c0aa28c19328a151fe0d68048a8f30ebc09485d69b6736cc05f546781620072a32c5f30c021aa28f5c33b23d503fe07f8e7e943305fc0be8a18a8bf05fc0be89d8a8a711c43a4543587ea50d2a28c195045d51267f9900f09023622a23c2c30d1d4b2e1fa92ca8c6f3b9431b8ed0a88318ac2275433806e0d3a184c703061150be0928048a85750343a454278072020aa0bc335282d5096a1c90c0a84317142e8540194920e0c5255055a8025094a1081eb04064152a12d401041607d482a54219a6e07dc77e5401a80250840f381ff20a950867a781e91ad5500678d8f0503e634ea9e7d3cf280207ac1018d4aa80334e40fb8f02a79f3cac6c981e91ed94f1e2e5817f224a05e44e153ab87ea01040229436a6eb4dd46de80cf1a514dd606b80dd19e54d761ea83d3069d4b9e75094411a413d0e9738f3b1e86082c6a252e7a5ce35740fa8d56a5cf07dc0f98f7ca59f17dc2a352158c4e188c8bf828f051a00f4a7551eba1fe0cf42b551a78b4e169463c493f945624fc1eb51738bee17ac377516587c2555ca7451418cb61c72887d3cb07c2422285ccde304c23c3a78ccf4d1f8607ac0fb8f19007235a284cc40125cd425ea289490a11f20142ea4f83a1724f0a703d397210e521a69ac6030be21bd2682c3f1279d0a8615e82a099f754d43f542a1847a0a8266ed255268e32ee8d784f099670fb43c6904327924eac0499172983b1b7490a43298db20ca259ec6b50e152bc631886f0956b0e941d5830a86df0d941eb436d8c4208c21b2c36f211d0c3ea2f8c1d18150bb61fe8ab481b70bb41878365224a1d143a3864b027a04fc926813706da253c57880db213234d4207870b220a17bca958b3d02c60ed40d8868e967b0c3c1b280db05da44941b6894f15e2))))) (q (q (q (ReplayFast.packedGroup 6 0x58a4440496d9e2a258e79a81f11e15256e0bc95d325dd255626084bf1b85238ea0189ae89c717fc2f884e30d4922be218842d2bc5226644c896c91470ffc206489f8e9a1072448cec32ae63b72447c10b012605b23adc3e904be05c231cc1151cdd18de2ff85f1086210b4ab284ef09e2138e2e086a2841b22544d7820d0c6e22cc31c90790b8217c430185bd0dde4e1c3ad84e309c205f444888a28eb7181c2fc85f1085e006c008842d094612844578665025e078c11290151fba39949148f288c7317fc2fc95ea8c6f22cc10688950bfe17e431b96570d6d18de2fc85f1085e10b425184a1115e1994115822d00f641e444a89af00360044301842d278e4d4481e85c3025a46cc2b546118c0e22544d7896302fa5884447420d8c0e256c10690790b8224c44b6420d8bfe17e435b82b1041a256cb2c85270c2224c445185c120f1184683c84e31b7e3a8c0678d2a841b256cb2c8527002217fc2fc86b7052e083403f849f0c0e10bc2168ed11d8a3a8c7728611113e238c31c82cf2c1e3a5c4aa83a703bd083624f84b90c0e10bc21681e31da23b147518ee50c6e184431c875b1d2e00cc1068e82acb33b6444a89af0bf217c4217842d0a12596c459495b912a26bc303965912b6142444a89af0bf217c4217842d2cb7128c250866500f64e1ab2cced90bfe17e435b88952caf031429948af8bf217c4217842d115e1282b2ac3e12255173e2d485ceaca714cc80c56519262228ab27c4811ae559362c4840aac9714342e94fa9827a3ea22e7c1790b9d4b362e692cd106521f62d4817d10f9173e2e79649901a4bbab23c5bd0ad959163a2836b0845590e1cf841eac4317fc2fc813d018a1adcb104cad8b5e32b27d7c6590e39154eab692fd0aa5358e6b18faf1ad559061c786d907c21fac97b887b078e5012b1fc6f10db23aa2a4dc30b293558f62998ee0ac77096c0b956398e9a108ab1bc74d227158d62fc85f1085e10b40788665094158ce1d58422ac634bec38e562f8d6e1d227d4c5f90c0604fc3854d639ac612042438fa8ac4f11ec6965617870e070c7aa4d419e263c240f78d40a62b0f8498a508587ce421496b561380f2059a219c42d0866580e2df8566abdf4f3493f5087a10e05baaf0c3e129f120e62868838aba720342ea4963916e25b44b18179126154d6ace88070f155436a8695eea70f227c28a898ca15f05e408a95d29a6b05f42e74969844a06f244ac8950b7641e24b0c52b0cc522563038969112a17e42f8842f085a25cc4b0860302f605d44aa88cd13731d3c9f44973926226e24b0c89f0a56585c251490385b642ba457c07d0cc922564578895261a255444f89b902f624c2457c42f085a22cc29584a0912b22543a785e111ae177420f85bb2a6a0fc44dc88af2051235e3a788c18b721772457c97b0d0e240a44ac607085e10b444a84a112d122562178011085a225445780cb1166129c11392529167181c4b448af8c0e25a4295889e912b14241ba85f1085e006c008842d0866005c46b84a70a56058c03f83ab074a58542c180c92b9e1be48ce874f2abe41e4af083d9115e258445192c3112922be45788b311a2230417d931292c305d44b9491d83fa07947b648d78c0e17e42f88011123a0ec41d683a711ae06f40ef8163279d24763039603036e223c4b08607116e247446b80590be200440de961292c30fbc962491d8c0e22dc00d8011075624740968113270e34d44b086dd1cd9580e00880f1010154d62ff85f109c2589a9c3c42d086648aa8aac6192c05087612d821c8c0f10b48aa8607270e54d2b16c25d21654b0615b80c88c0f4b0407884750c0d4556217842d1faa11d42fc85f122aa3fcc24186632001455621792c108ea03c48aa46078c0e006c00880170a6a14c406485b927e1455680591550a6958ae12d8e0aaa6b54d47ee8479201d54d623e84771fcd4b06216842f2a6a4e1c960502180664082a9ac42d085e11d42fc85f12a6a198c6c9562982fa24c2b13c5bb0d41588e7628ed108f634aab10c5f90c06552609f9548ac3f0ba420d56198bb2167a498c42d1d8a24c49c3961908f23b92b0cc42f1da153ae08a8e22a70f11d42fc85f10cc535fe2438d7ea12b0fd40d394eb20fd261e84a9396898f16d426393ac8a97152c3ec49739db21764777493192e624c44cd49738c061c8c49885f10dde1b5c7754931ac3e2264498495d85ce069c1474899913217544b9895d130e10b4419878d2086588494793c920a24eb408580930d9a1a04aac899a92e7261c4b988330f1a410c9e484c5275925ce44c85d492bb22642ea8987085a20ccb10895d12e51f0e04f87c2930f22644c3893107da16d4216898d0b8e174c419878d20864a3c82892b702161b342b5899a912310c44898891112a1b5c2e39394930f261cb0c91558bb241e24cac10b251d261e2168ec2926317fc2fc85f10c06518a491c39b22a922664b489870a1210b421784a109461c8c2fc85f100360044301866500fa08b403d82251246226404589310de204b4ad5856b1329248e28487230bfe17c400d80110c06005cb0f812f0dde0d349c386a10172588c4b995ab12454e1e2dc9386ac47588cb1349319132022c4985627885a589c764c4c31d91589e2168db8930f142421689872c4a20cc3c6904312ba53fc9e49051275a024c34084f10dae) (ReplayFast.packedGroup 6 0x640c983b12056370c713965f2cd55a5eb4c8ea69c2b28ac1f7800f002a032c05b85f30c0a1bc4b4c969701a65a4c70a56998c0217cc35156978be6181437896931f455a560cb819907e20f5ab49c9350db226d2b48c92f0db226c2b47c8a10db2221ab46c69f07f254e2b45c3f314555a260fd81e51aa55a1e08d88acad0b05e40bb894c907720ec6b4814f1a2520ee41d814d1c9d5a0e0bb8956ad0305dc4454ef782ea05ec45a4e7b9cf63bdc74c81e91d0959fe1bb8e58acfb0b3447f5569818a1adc3a34e6180ee514272cccb32ad134461fe83ff1215343e04f93349a1b34346878e61090a395a687c47b08fe3962686cd0f1a1a11dc688567b84b659aab3cc3e502ee56a2b3bd67706f60ddc45a5677915a0e0448c56758b5224bab39c5250bc1598eb3180b71b8959c6065800f002a598c05b8dbe8b1316241df566f91d21b64482566d915a1b64467566b91d2044c453566982263692b33d6632cce235447285f30c0a1bc436c8dc4accf032c0078015016d599646a86d911c9598e04e88feacc31cd4515565facba3a1c12d8ea6acbb098412f8e7cacb724dc36e899cacb31b5c4935657813a234ab2ac071035208ba930c6eb24c1594651696378a3a144451c563583a24422b14c51517115886b0089eeac17273c28a8abea513172c9448ab6abeb20143e7426d81ce09b42e955f38a1a28e2af1d47d251d432e2db843f219616742b355cb82524112addc17b0b66027ca5c4761a37a1d8423684592011566638f85ad0fad55ce1ff82bf1c0d54d6a9a84e6aadf172428984590a09559612695baaa870ffc0628bbaa9d71a1c98854e3857e4572894d2d7217644a2a61c2df207952de13680e6a8e304743a254678b8a487aa1fc7050e0218222c4c5890ba14c461f09311081950d61ef809d296e568aa15c39b2bf950563a78744a81b1a04ab1540382161e34947539f8ad24e7c2b253f9876e3ad29d9c17707b616d4ad4539d8f1a410c947906f0e4d4e6e03b8166a72b16ec3a2811d0e8d4e2e1ef839b25fe02ea2a9c5af0236154a3fbc02503d2012c9d981ce84ef09dc14383d68c831914363860888cf190423387f72be94e0e039801ca68707bc8e45331804e1214025939aa63f022401e8010a60b0d3492a9558a4cb0b34a259372823b192c39e867302394966089838d289605aa3bdc6730c9a1822070c0e10ef605c290fc5a30ba148761f092b720ae57828dcc17929d5177e2dc85290bbd466e8bc870aa08f134c2cf40118022411a8bdc011285544c600895caa22f0044a1a4cf7802233da882c011298543be0089104927f004449f4aab80222aaa857c011243d41e600894149f530044a384e0b8022538a68fc0112819291e008938a8243004409049af80224e0a4cdc011263d26460089304931b004490e4981802245ea4b9c0112261133e00884ce8c130044304401d802200724b4c4272be524c60788082920f00e44b448eb8b5a4cc2471c03b08a12336355919b0acd22de61d8b610d0e307a457c6210d451db62e393e080430a6c010876c844f089cb0548a981ee4f6a44ccaf707062be244ac03702be0202208c515082105b608a816c91030044148828d011243ba3dcc3ed014a4d0a31cc3d507a60d1a308c04724aa499492c460383fa096c3dc40ab802202aca3345ff8bfe292c1c78a468bff0e541cd8af88bf30b245c045f1ac1a3252184c0110612505228bc5170a1a325a261c5f10986380c25f8df68987130c2628fdc8be3404470584c11fd113beaa184ef1a5a07bc74c44ef841207c468f44eb821640c2271c39908670b3c1df442f8fd210b61ef95f88023138c008420d8b4e595200dc3db071a102a00bd1b91a5500464668895135e10cc00b801b00223bbc3a990790b7e04bca75899a802f17e42f8842f085a005c1f884eb05d208348c0841b0e9a41e430885ff273a128c33280ed09de088c14745ff841a005c27582e923021d34308807b2c690836106897b12e513ae106874920f213aca1f44ef8bfe17c427086a089d7005c1f8820d0bf2006c008860305b6091427783d723a60c2c0ef907f279a13ac8be4607873e4422277c2db2141005e00b820d12f5005e00b84e3280626bc27789312ca2241c9bc899089df05e444084ee802f138ca0189af002e10ce0bc88cc802f181ca0189af002e14242718639113220cc3c6843311524bbcb1b88ea8867500c4d785a90c0e005c2848639113220cc3c683e902de042c2194899802e1424a0185d5135d18e62d485ff0be21a8c49889072ba64e5cad18981012622ba303c99b11c6138ca0189af0c0e006c008812f113222dc3a6863891c7500c4d78017133616a4106852711c624c4483897b8e9a1d1a471d403135e138c00b8509119a26344bd85c711c539961f48f1091c7029485748d1a9fa07a41018f7291671c841eb4637a22e18dc0fc81fd03ca3d3a31bce6503ce4fe2271c20d1f521d22218c6d92729005e00b8637002e22cc217842d09c610c2277c17911a1138e07484a2886310c421684ef09c613c205dc1791e21005e459842d085e1284471842d085e128c2ff85f10d4a11d42fc8011002e199403d822b017608342168fdd20223e3c8098e0310a3185c42848e391c6500e1069126a70f3ca4ab795989e1b1b5c70a4efd9dfa3c340f78d369ccb3cec0f58f7c9103)) (q (ReplayFast.packedGroup 6 0x64c7458ead1c5659ec6e34d43ad0a05fc4624d4192820e044644d07acbe2ee46e148af83263a7473f825d0c0256944578eb8977359745dc490b87fa0ffc062890a977336c412e8db493bb0becada49a78b4e53a24d0c2bf080d25b6aa9840a924f0f7c97f954a9243171c2e8491b87fe4f92478c9a11256269c2d386d929d123a60859044917b23a4b4388bc91d30454089892691cb102c97d871a91b72544b3e889a91b359dc48b8939071a22c210ec91511fe0afc4a8419d8a561bca0b2c197033205941f983d682cb17cc302821d033a28ac1f7841511b21bc40b29693119239e4089893491b306740b1821c82cb003c00c81650259067647f841b033a064c0ca88d38c6e221e0f1872a833b08740ce83ef11be1814ad291b30bf617cc0078193002a5a4c331888700f602da450c39502263952443c88704c2097c78948879ba609746f4421d833a0874450842307de221c46c85f3032a18140c986f10cd2234c7d2825d1e7123660ca81932cde5994aa3825d1a8607bc78548878be6003c00c860503264f0481586f1110e59bcb3688d91c72097472648d991b20974745814d1a852366756814d1ac1221e0c98fa51e72221c73c48d59c3a097470d48a1843a1082443c25d2cd508760cb819907ae105410e8193032a18dca28872b8bf617cc33246a9acb60c7636c9658843b1054a2888de833b28ac1ec83ef1a0e067410e841528a23cdca28831d11a6239430085f31c290c7630085f3032a064c35195d8843b0c7410e46699a825a247a281e91abd0c7630293e8843b0fbc18e8019001e04b410e842306ea0f6433483a511421aa47848887119e59b445885b50e560bec43a87c126be4a9445e48878c0217cc35181130be61814378800f002a39d4724968f1c32096c72846a98be618143788019001e04b43008015110e24dc47485df02921aa405f8921208a0294786892691430064007812d0c0217cc0c9801511aa228444388e90bbe1aa405f8921014a374246ac1930be61814378966d1e7122862f986050de2064c0898e371c6a5a3c70c9464863b0874211837507de0f642f986050de219a41d288a1063a18042f986a3205d228649788c52d2226c449e81130b6a0bec5dc46699e66108a18ec1792cd906765158d07043a0fbc1ec85fb0be60c7420a88a1033a08b433480791e65067651583ef1a0e08741ec831d082a22846d788d5033a241446985f3032a003c00c86050de21b6446c8079025a59ac7208e4b03e239c246cc8d311e2196c816419d82c60672452cf0303e23caa0cec5f30c0a1bc40ca800f0032064c096891b11b22294b36819d13ba3c4a46cc96d11ca236c08985b50db21ee42ef88d892db06740898195032638bc71681f11c65246e0bc88a5033a06540c9896c91ab0fbc46a86010be63ccc03c891b0cb61a8c0ca81931e623dc40f28f9e9e671054b2292229b5f28ac1f78d07043a0f6418e841511420dd4007801900ee0e9481589350be618143788a2b07b218040c98f091b5e3cccb368e1902261aa471a4f3383263ce2784c9052cd623b42da82fb0db22ee26d7c6010be6003c00a8daf2cda0c7c726825b1c321aa4728c0bf1b5938660bc85df2d2136be2f986050de218046d786a31f4536be2f986050de2096c0748e18914317cc00780190c0a064c00a80b7110e22144508e51076240ac43f86f12d1e044c6d78e3704b6392a728c8870be60654302819311060674378968f1e2a277679981f11e11228644385f30c0a064c11686f111060674b478f38863b003c00a831d016e221c450888307263cda450c8a1275a21e43b385b5110a221c30085f30c0a064cad286a3236637c4b4789dc9be33c747bf825b1be10c7630085f3001e00640c9831d1e6e01dc351812d1e3a3dfc728966b04b603a46f84f379e6e18042f9819503261a8c78e8f5103ca3dfa79bc6010be6181446a88e50de21b643518fcc863b18042f9819503260c74ad2863711ca234c70ad3ad10f21d9c35188e50b6a23542f9860503261b6437889dd9f463cdc18c963a863b18042fd85f30c0a1a8c8d9831d00ee277218ec00f003204b47358193029e22b418c831d1e6d087670a821c9deb3bf46ab81e91e7538560f185fb0be606540c98665229d08761f785f30c0a064cade8e1511aa239446986f10db2087270ac3ef1c2a003c00a95a51dea03a405b4e1587de003c00c84152056599c49b88e91c2a52fa10ecea9043a3a22b33c5f30c0a1bc40c991b0ab7b0fbc0ca800f0032064cade88e911a608bc9e0902b2cce229aadec3ef032a003c00c81932b7a08bc9e0902b1c2a52fc4679667126d385630085f303263852b33c6010be6044c3518e26ab7b0fbc1ec88d511ca16d4ade879510f61b6441655bd91ca16d430085f3032605c470ac6a32cbd341e51583ef001e006400a80cb016e3854b4b96672b7a04b468396992cae2354b3488a49a0f0064007812d032a064c16588a72cd6016468381e51a1156f69e095bd059623fa9e0c19503264f02b33d69707de06540c996992cce5a6c31b95bdacae2354ade88e4ad37032c0078015016e3bd63008ef4accf032c007807f07de17cc3028193082a05943789667059646c44744ef5915e3bd2b4cc00f002a032c05b83ef2d325a6cad28ef58c0a064c6e18eb91d0e597c8d988e906363bd2b4dc3ef001e) (q (ReplayFast.packedGroup 6 0x8ac9d34f338b8256e230fc61f2bd93c361ef95fa9e13188c8ce49078c4e241a18ac697281107161f18314831b06340e24f038802419a77ec3fd23cd3aeea20959485db0f6c176433382ee0cca39dc6210e753ac61c4949c9d570e240ab4ea78b9252ca74dc401295539f61fc92469ce30ebca6c4e558e925594a1f4e51a87e1d12726c3f31c971d34a38897a9c9314545964e398ea644ca71ac5a7167d38ce2a085669c5f59342e84e198e964e526e9c3f90d3e4b6244bc88b005e05fc44b4dc392d63bdc062802f1115350e0628709120a225c0bf888a922324340bf802f1221220e44188ff2d2a2544352802f1163065c0cc8ba6910723fcb4a888311fe25440cb8199174e22c448a82c7113522c615d81931a860f641fa831d122a0ffc16189b50b6a374cad48dc31191220e44188ff2d2a2542441c8ff1106031420188b10806065c0c982bb136a16d470c8681275a21e43b393c901260a2c1fa831d25a2232270cc197080600bc007801903260a3c81c8093025a0c749e4879510f6414436687532361385606b8602910723fc06288829b87237c4a083a91c29220e6e1840303260aec45883df136a38641ba8e591105386615d8e158bf617cc0ca819325e6237a6e9c3df2cfd370e16780c5113525862fd85f312c1350e30085f3032e064c145925f2a7100ae015914d22951cf629585da8bbf16ec49786010be6177a352c17f1355177e3a5873d0bbe1a926a0c5fb0be606540c98077046625842ed4ce58c3e4cc24cec5b3297125f60f281fd1ee525ae6a196851169253e77e81e503f6351a4a2c5fb0be6569470c9450927b5a540b249378c0217ecab4492f922e226a495c37705f6309a48bd30d2d1624140cb819907ae0fe4b38487f832e064c43f4905929e032c0c38ff491f30f7caf448f586ea0efa43ec2c110f923b61fe813d127923661f284e6915b0e6c1c788ac9163003c00a82bb1162236cb4680b8919f0f7c92c48bd9272100448648b1832e064c15d88b111b60fe414548b1832e064c1f9828b02c921fe34f82928e1300bc4a846a987be16cc0b7431d863a24621a1c4191d350ce66e988f507de23ba19bc1792bc50c76017892f126e370cb4985a907be269c43c887b100a1fa4a1095f91256051c48b402f917a00bc18e833706721aa443f819503321c241a188b090ff05dc0bd88a710fd22c60c9894107be0ff4aa888f912d91c260a38d408d5317cc00780190c0a064c097948c86730ce420183fb14550ce645e802f08060ce4354814711b11aa61fa8a2a86730cdc18e88bd005e0ce44768dd307fa05dc0a388b0867317cc00780190c0a1bc409690450d52339219bca2b005e22f418e88cf07360ce40ca819907ea241419b894506871c241b94339919e17cc00780190c0a1bc40968937208a044c3548e54866f22f4467839b08065a0c0178e15063a0f7c2fd955127c6249c3f1897d133a1e1c2dc853d0b3e0d0c879896b0b061be4472815b09023ed218ec8bd066e0c740bb817b0d7621fa18ec31d06ea22f401785f3001e006430288cf1c2a249c19c899d0de204b48224e1587fa051c4a248e98d9a23a219cc375119e249c4ce853d0b6e065c515859f23c60ce4ac64337917a385445e802f001e006418e8e2f025a0cdc5154e2f86ea233c717899d0be6181482286f1067228aa717c92707fa1c244a2431d917a00bc2f9800f0032181471786f1025a411418e4e2f94560cdc19c904511924ca44cb498f8b6a0f7c20688f922c922f609f802f917a05ec01785fb0c0a04f438586bb113522f601789b5131e38bc2da840311fe499445e889a931f38bc4c783fd1105263e1ef910f12da265c36696930252263a717c3831105374e1fa88f4910704f44a0402f919226d4515817716be00bc1fa8934805f26d40bb839b145616d41ef84030032064c1fd88bd11b60efc3f0878d20864a3c9e4872702161b341a6802f05ee0e840a4402f8806236c2fd85f3032a003c0c9802f0cca01fc3479657110522f630085fb0c0a031435d95eb21ae0874385836b1d3a3ac475d82ef01d603cc07781e31b6e3acc8b58d22863b0c7445e94a699cb22f472a498f8332064c8fc48fb874258d247cc6cd0fc2500c1a648f58332064c479c349068f58741a348ed8b6a0f7c0cb819903260fd41a483470d9a042c393931510f20aec3b392c70515229e30080150b6e14f499586f28687003c00c843f29b6577c1a1812c8f4316b436b95cc8d7718042fd80c52c5d187685d9420805f374c1d783a106ea05940cc819302160d3c1ec83f7005e350c73e83bf0fc21e34821861d136225142d483fd2256171c4c7461d8b6a4f249d6826111da23ec1fe912b0b8e23ca017c1990326042c1a783f707b2374c1d783a106ea0c340f18e151cfa3aa41df802f0fbe1f843d0878d208621544538ea9032639f4672810b0c0217cc08a88f50c3a1a8c753461d8c3a003c0c9801504c2095c5dc93c9016e1b8448586bb0fa523d62fd860511da23d4822870b11f21bfc75548a78326229c46793c92cba4eb270ac1771191374e2fd85f3001e00640cc81932b4a51441a6834907ee374c0978e151c3301ec3314e15a8a256940b2800f0102127c7ce86f30ea5374e0c985fb0be606549794dd1801e005405b8db11112535c4764dc382fe24ba6d8c17b111136be00c800f025a) (ReplayFast.packedGroup 6 0x3c4b940bf801e133a05bc00f0c110076007801c80c309dc0dd40218c7a0082017ca8914b20afc535400f80c2003c05b802f03c622840b983bd017e065c8bc80b7005e003c0f188a1077a0fdc3844173801e064c0ca82e1229e2284017896a817f02dc450802f001e078c1dd402f805e02de1708195001e064c4694061910e003a017c8a100c200bc4a84061801e078c17081950326058c395868e805f003c1648882803307b40fc8d32802b169c2e385112599003e170893d12a2066403080b7002a02fc007821d1159003e01782e11d5a22c40078019032608740968e1d2cd65984b2f94b902e659d2017c02f043b0fdc515402f915a003c00c812d126a220c0c9817304b600bc70d417387be102c3f0878d297205ac2d48113118902fe03080b7002a0b840c987531d5a3a2c441821d136900be08988c8802b25440078015005e22c40b9831d067202fa18ec02f05c222c43a585df07ee36ba0b9c92f005d02de46f8173063a00bc05b892f05c206540c980770466258407d40b7805e22c40078015017e02dc19cc52926050c760b988df0d76018446f819312ae0fb419c809327921e5443d908320a24adc18e86cd128e0ebca73433992ae0b840c985f3075e0ce47308bb928ba222a2f9c95705c217cc302819312321bc436c8ea91d12371412d888282e701840cc88df05c217ec2f981950c0a064c979837507520ebc0b9813f0e163bb44a083df08161f8482186ff11e2180449741738bf6181449c813f02e6252a10ec25b04ba52fa0b9c70b02cb1bfc776406191be0874030817305c222c40b2891710fe222a35dc2e11162059448b888b0b7635020b9c91705c222c40b2888b1c0e25aa030c8df043a018445082e10bf617cc0ca81931f9a22d40b992f28313057c1a641739fea253444289391f9a22d41d7891905f6255c1d789190db217cc30286f106ea16d417085fb032a064c98992f7128e042c379856b2376058c119406185c224f410e895707da066446f8019112e018445a888912720e2435d81490df2229c961894680c3172c4ab871f07da0b84062890d0196237c2f981950c0a064c0a58e6100ee04f41d7818906ea08cc49c89190de21e5c3cc896105f61b6487e877101f6024c03081730fa608f444141738b6a0fb43c587bd10de05cc191882d02324552030c2e1032a064c6af8f131e8a00940258060912f0b844b5887f9cc20ebc1d48600843b066446f82e10806087443f802f02fe25ac4d880c51cc20ebc2da89112d220dd498a82bf110521fe10e88df1112237c10e840314560fdc300c2e1018a18042fd8605128a1adcaa483b6843b08742018896843b100c455419991be0b840cc8165043a21fc44d8885112e22ae48b8904912f24bc44b489b8332237c10e887f11130b8435d836b12892216445813d1ded21fe170816512a20ff44858db0843b0b8410e887f07fa242c6e8967d111121fe1708165110a003c00a88ef018a21fc46d80b729ad221668888bc843b087451582e102ca59c444588ef001e00640c9894507520e8445a891907f604b408988d51c561cd4713421d87fe0b840b29671001e0064515813d10fe239c455839b110a0fdc09689090226087470e488585c205941fd83a1115d21fe17081650c0217cc0078193002a031444288db016e24bc351965f1b690666450889b114221fc17088b112ae094c2fd85f30c0a066444191172c7e0c72450c2e11279226e43f88b10bf617cc00780190c0a06644ab889b1dee370c45a8897121a100449c86bb222e1bc41b5831d025a1b64450489b827a21fc45889390802350c486487f9162100c017887f12d605fc476487f85c222c4017840304a6220ca7846a583864d9a170c6a510fe226c17082eb23e6237a43fc0ef11351a96170841714550b862f986050bf6180417091f928c50b8635289371312254444d82bb0b8e0f7c2d482e1122a0ffc89688ff0a1a21fc4bb42e18d4a226c1708f2111bd23fe2d483df0b8e57a447f840d225a042c4bb87e10fce1424288878d100a25940b880932af2487c4cb46a592a21a948fcd30d126f254430085fb0be6181449b802f28c53d5e06282ee926f172c49b4f21913606540c980ef0e5639ea49bc89b0ea624da703c74b126d36e64aa8db890ff02cc43f48ff9c0e23fa764c89112aa3b226b8d51f1eae3c840f48d70a3e717ec0f185f30326065433288d09e170fac99b868725a9234646894fd1e1607dc79a51e78b4e10424dcc3f522f126ae22c8d269137226c8f389ab02f625424d5d1e7113618140be89ab02ea26e446451e7925e26d41f6892f23ce26ac384889b125e17cc0078605002a28ac1f783f12d261bc4b3151e79456479c4a8889b07e259c28f3c92f136a169c44d82bb23ce10343f38805082226228f3c4030b960ffca608914920b00bc48251cd871e4c528d8d25522d7010c2b5467fa3e619fa8a6c5c10e7d419e0d89104a0cb08dc01c8230a08f13848234ed78e5a3b5a431c5a70db2218c3f55039867a499a817d2ef101a3e92594c5c70b8a2ca2816c3df225540ae1c78e2e9dfb0f6c77e487d8a2a21f27e6c1752d013e960bc93d28be3145c2f8416d8b5e05b23dcc5b30f7132b608d8cac806300c48e64d7f890635fa43fc3f910fd3e8e02593428c8306643204f9f87e241927bfc1772a953ce62db92c89e6f)))) (q (q (ReplayFast.packedGroup 6 0x256652091e71062201c28a85c70a0612b466889131969255e3c6904327924a3c82893ad0126042c366868112a7563448949519482331443e8b94929b50ec8cd494b96be306a4a4c51b1969251e9778c36928b169c849915a92874dec5ca49418fd62e9249ec3f312f61d349f4927d23c21d1249dc6d7257647d249cc6d9239924de04485de8fbb1f749c249358b221f4c9938322925f00342a348bb87ee1a0439688ba925b0e6c44948f387ea069c18088f29253423c43c49258d9a3eba48ec39b2b0d24661cd8e2e91d3169c4744917a56e42ec90f49158c964ed4a3a83012a0923de1f78301073e3d0a474d3372176592a465c3831c5d22ee1a7819b2acd10ae3e387b307fa10aa3fdc7470e8a10be32591f688570b0c0e194f6884b16f4055844b2351001e32890d68007109400380030b52262c2e387fb07360e0c465813d128510962128952885310bc41e4425884a001c213c74d1ddd10964db8425000e000c2d4842b08521c7c92285c50b8e04fc4c24425884a26dc00185a9085610a438f8007248a171c4c544258aea000c21385c7084a22ea213c74d000e000c2d4842b085233bc9224425800e000c2e384270baa20cc40a8983084a000a213c00f0006171c2e2874d084e25bc47488f6921f1ef49c787468e0718bc2274007800605e4465800302fe254c09f89a5000616a42e28007121e26dc3a68cee884b045421246cb8e061d222a1c5430d9524461ff95ac921f16d438f8006921b044c1ca907692171d4c06d4909a0f624aa482c3db2bf104763a0811c92030ddc4504425884a10ac2d1855091ef14344c248f5906e175241cc5c7107123b61f095f891d31d142c0900a918704dc45fc0c300391fee21584290ba21fec41883c50fb118762d3861d0fd5158e34f876b0ac6498a446c6cd0ed51fee21584291c5e0f2c92245758b7e20b2001c003135906960e1835c800722342ba80030b5e109421588ed034915d63fd80030aea045408d88c326d624b20d2c88d0aea1fec89386ad034a20244c2842708521402446c7fb0006109c0d28429104216bc212842b282a1be42bc881d102a154408a811b11764dac49241a58ff61d3c28485e08007000c4a981a5104f16dc9ad41a5817e06949b58929133e1aac36c888d084e179c80341a5911a257c2ba88bf034a209a470c2e91c2115d6001857512a5234e3a78eee913b12c405b45758e9e3bbc2ba88278ff61d3c972889c8ff7000c4a9457582ea04fc46540078856109c2ba4003800e000c4bc47c38d1a198a2f3d21b28a5001e2dc85db0bce22342138529113a05ec00388cb027e1d962368ed08bcf22344b345e58b724db42ed4597a0861e3494788e920a1141e3b285068ae7048400e844b0acd122e375876a834b264c4c185130b92109c21488f70ff6201c27f4007829623d2001c8d30de624143a589b70e3e22344b385b3084a10ac21384290a12262c00185c9104e1f642cb87fd10de207c828848b0e1a15ca001c88d0972259c3e1889d120a1d2c4db8429084a142426386870006232c09f89a4800724041ef8425000e000c2f385e5084e05dc1cd8b5f1da23b1487290ff21ee3a5c7418ee5034a07ac3cd88e1107e0b9c72c81ce920b4a94469d30d11a523d6065842500b6060469588f51d8923fe37c85728f8714643e148f7884a109c02d848c91eb00ec04048f187be0e3490692d091bf0e04449c177124d2236449852b111a4c0c37988d3936e234c4cc48939126223428488df0a4a1f0c4bc48b98dba154a449c893117123be1e08eb091734c0c4db48b5a79a41a2449c88d11261bcc0bd9321116a21ac786878d0f2a1f8443d940f085a4f2c841893b11ee243c8368928916b234c4b848af887e22bc36693fd2bbe1a04b0d91349127223437988d31125223645c88df111915d645a881d0ae922368c488b9111a14ac477930312b123be45c888d0a561bcc4a485af084a10ac36b916723e922e645c918912a523b640a85509027206c40948b991da254c4c591270d5a1d3c2928509084e10a4477897f0e3e16d428088090f1a22d42e48975027e4a9445c897102ea4f72477d1270d5a14242128427085216cc04f84c90ffe201c28048ed817e254a3e1c42508523c342d987c291cf0aec47a48df8a56227246dc6d722c923562dc90de91a7109421586d70b5a459c9e548c987de45e22aac5550b0e155a452c91d1149231636695ae908b21142ff48bd8802070c162829e916b10a421587d691630fb486a48af8b7a529c828810b10f2546c8d448ada5ae23ac43c858d100a487a455cf371a55229e1c1838906fa29fa450c3e1280e53a244dcec91b71225e26e944091171c8c18686d90d563af2444d48902e1221eae993dc910b0ffc163912c91071d4c771400f87e6170400748819102044c08d8aa891032a0408a8c1090ff03a4a99400f801e392a416c00f1c991ef60078e508f33003c72a4797801e4c7a3bdc00f27051dc6007877a8e57003ca1f411d801e0472384c00f1c311aee00788808157003c0554309801e0c22008c00f002118f6007917a8c13003c8984605801e33da300c00f21dd17ee00790908be7003c55545df801e42ba267c00f20f10ce60078fa8863b003c68f42e1801e4fc210ec00f148d048600781208333003c4d74197801e266a0cac00f1321064e007898c82e7) (q (ReplayFast.packedGroup 6 0x2a061d8912e936b26d45ca4977922e20ac15d92e112ed26c61c195ba92ef26c44158333148225dc0bd8c8c92ef031c2ef8977035204f415d8c8d07c2318c52cc3831cb125de4bb8c8c94570bec1be8c1c936329044d8882a922f245c66d49b796720b2c5ca4917948220ac4db8a2b14b245840be891694b32fb41608b949457336c4db882b06662904515899b07e20aec86992490836091415d94d307ae058c09b928d061617bc332817d148f13bc59c4a2b948220ac19989b721a62fb41628b388ca7474c3638652936f20ac15d8333148226c44da8b95191a336c0c389b723ce33124dbc3e1106620f484987e907ea04f461b8c632aea55424dac2cd191926c65f682c7191926be1f28170905720ac66f49ad8bde489a4bac5b90b3d22c601d8166905725d441588d71161267e34094c89163267c415833312ea29043a7936b2a9a4bb495288b10d5602f44c28de8933f25d441583331317449c5c9941492eb20ac1998975131525fe225856a92eb290409e8c8d12ea0ff46314975827a18244ba817b0b6a0f84a1a840d0fca1df466285e529f60144988868122ca1b3409e85e511aa01742f396230896267c9ba8b9b15b525d60bd85b518c625fc1fe89ad026a4594988812712ea1b3434093750ad526b60bd85b5026a459436b8caa933f22c498a893907062ffa4ccc4370991262e1998a41191a0f845f683ff0b6a05eca1a840d262245944cc8b950fc21a0436686d70f1a3344a9581290126262a415c82b19b522c636c86d7185920ae4588403105605f452048b1933e22c4520817b1482022c5958c34933f267c52088b1030e48ca4d2c5c71989267e4cf88b1148205ec5208beb07fe16d404589391869268e22184f0933f22c45208187133e53124b7c3ff12dd267e4cf88b11482061c4cc499f87ea22c45208187066604dc3a98ead0e8a1d1c17a840f0c9618041d781a7129a049431c4999965630da4bacb2b1835257e4ba830a916320ac520817d191520ae4588c8d19b629044159161122f169c1998a41133233142e3841126f220cc1f6878d20861c9c39489170fd64f2494786cd0d02257c5ae809302160eb4a61930493370b6c829482b85b609141f8833314824924829916107ae3a843048533001a02d418589030d92411a3aec75d1055266635385331dba32d43438b94932f171c63e49938b4e174c85d933693231e3482048d390ea0bec9ab48b191a632344588cda931f1a0448948b1866603248c8800b0122023c4c783f111620a2c830829120a64be2458c0c9011e4644048898f07e20f5c09b813d10ca0b9445883ad08322da43a2498f8b4e290466285c7082220cc82183ed275a245c340891312bd22c6520916111ea01444588979aa1a25e477d48b187da29048b08b291162245c3408913165d23d6073877d11e92636137827b07ad261604f809d16f9234e65a8a4119b6146c46949798c4e4eda4bac5f70bfa58ba199ccdf06662b224b9c3f51299234e04f897286670ccc4698a4103022e544ba87e10f1a4fea4bac2cd12b306049e843338d5e234c4ba8959066525de1678b3892b30914520897712f20ff4631824512b125de0c083e112ed25e61228a4112f225641cd83e1030210343f0840321260fd48404979948209144bc8959937206044ac497988060b641dd8a41030216e44ac94a9131e06c4170433392ea234c1228a4103020f84199897785760b3c4ac8b39073626e40d38e5918c50cce12281810b6a0ccc4bb83fd07360efc3f0878d1e1a306c4dc8c4c92ef060409a8cb492eb2fb44c288d312f21abc52082c70302503c3f087e50f1a1df4662898d0b6a21744bb897516f1263602d94fa930b25e446986af17da29040c0940f0fc21e347bf898512ea33424c2ca410302503c3f0878d0b6a54ac04982c707fe4c4434085b9130a51ec279498594820604a0787e10f1a4a3c08585b52a56024c3f2877d058e0ffc8b286cd26221a042018509130a262e1fa943705ea50c41484989863a1d124c2c18107fe0b1c478955d182524bea089474831b24bc22a400380060632004c003001120a600188289057000c41545e9800617a23abc0030ead1d76001875c8eb3000c3ac4983888a15aa4bcc97911a525fe65a886b172925e65208181196a24445f648d39592234c646497782ea4fec9ee8b8c91370fc412291db2235224644d889091a71abc520817511a525d629288ae92e740cc9e449718c421f0a4a3c5b525a11abe4a386af121629024b7c3fd176d22166628bed0b8e22124a8d3ed2a6e51124a3cac90d5e337c520912512a2250c4a3896ba95241b40a449518d5e290466f9125191a25ac5208951198a4de45a6496b8b4e2904064808f285a26e44b591e7106620f43c687e925de503c5d2496b97ba30941ff967892cf247441988350f1a1e1ca9580cf02b52596a87893e8d5f1abc66d494585f64262357ccdf0d5e251456449618b8e2af24a2ca41030625841f882db198a171c4a249619482250e66285c71285257e5c69379197d1abe66f86af159125665af8c36928f33148f388330d631e344a346af9482060c66291e710661e3482193c927ba4a3ca9d9051275a024c08586cd0d021abc5f1895317a51abe0018a410306479c419904320a24eb430a86810f1a4f24049953b27ba254412989590d5e1ac44d192690d15) (ReplayFast.packedGroup 6 0x14d480c43458ca219142544315889e18bc75d40e58e820c5205dc0bb09d6039424584b90a7a1524275830d1822094c2e5875311062c6c21f8ecd2042536c1a28e8a81cb02ec27580e51c0e1bacab186950d361cac3a48543099d181616382cf15e5039605d853d01ca16fc907859f01220872072c5cb09d60fd43a987450e8e1c1490791c50d6e45f4124905d1d5102ee05d85150b52304420888330f1a40c4a9580930c0a13ac08585cb048a0fd48a280c720ce0a2c15d82b10e8e03943a9460598220f7c2d480bb082220f43f488a3028e57e45dd40bb8b9602ec1ef84eb182218140a38d7f0baa20cc41e878d0fd23c34afc8c4881770f7c6088147017620f43f48a0108160e0c62b4a0187fa0ffc5d949c187ea2704a4a40bb828e0f7c60880bb2bf2315a05dcc110fc21e3409f80ba93830cc48c340bb87be1754b0580bb1981181612283f5228a52a4063833920ce02d4145829305621a7c9ea40e5907a1fa441b877d07ea0efc0728375012653822d1c76b0dd21b94361454b8b82181218ac3150e5513ae2758a231516168c500854b09d616a47258c11151e20cc41e878d0fd24bbc482813f13812a662e384af0a1a13fa547c5c71822592c5228ff50db224040a38a0c9517152c2df83f920f128062758a388a973044275854b0b462804419878d2ada28f2500c5c71822487c51e45a389d628122a5ca37140255b43c687e1236e2aacac844eb9c96168c2a584eb18222a2c2d4841110661e3446c953d25de042ca6e813f15312a2e2758c7e922f1e34419921e8b47152c2758c110b4616a420888330f1a55b4977813f1539168e63d85538b4655b43c688330ba21b742c685528a9713ac60640c18b52171c273809f095e4ffc1e2854b018113ae6088e4b09d62a2c547838f17fa1e3c3c687c10fc22414ac883c7182e2c6c48b94dc982f146c28a814718912ff6818810b29ba35fa547c515071e2a3c3c687e12b220f1c60e8cc0951f55b466048a3858e228a545c4eb126b145461446c3899e1e62275cc110b5213ac208883d0fd220cc3c68f0d0d86392c818810b29ba24d448292ef028e04fc5454935885a051c5fc46c389d61b0c60885a9082220f43f4890510661e34ab692ef027e2a3a361c5a9182213ac20888330f1a20f43f483df085a04fc0a38bfd1e2229f2275c4eb07f241ec27586c31822051c49a8c552ba655b249ac38f07f20f7c2d483fd14560bec21695bb29721f7c3f087e71946024c3df88050d3e1dac2e986cd126913ae2e586c30b52392c6088c17028e0e3c6118c5907fa10b4add87e119521e3427594dc9847420c36c8ff510f22404624876711b1305e71c8c17198628ac62c4c17ab561b644808c548d87392c6088c2318560fe483d83f91822172c2ea8833107a1e343f48f0d085a305c5fd869f0ed61a449c0927b0d6e1b0c8a24c238b5242046118ff5028e305c5fd809f07fa0e0ca5c5081925247d283dc5bf20f304fc29e859f0122051c0648145273e4a448a24ff596365874a6e4a8f828e2a3a725cff52ca204fc60885cb0a6a392a4e0c147138141de22580b509e141862ce94a4a08f49dc14750419c8a15347c34ff59822172c29a8c97027e392a7e6c6270cc5392e0a38e4a9107325c2e5853511053ebe1228ba6992f1454b1b8c969f5300fc8be4f439d9e3b6c23c84811d8600ec69448818262388c76c851d11013c8622284a69e2700ec8bb4ef782e61cfa693cef71a4e11e4b134d279da6121c6934ef79d823b1c2408d249d934efc4e5811314053ab625484a30c4a115a754d3b5238a304e124829093f3172c29a96511db127564fc8c1313a927e61c5837f13f13a266b38f4b03de3de2730d0ff0c4a415272cc7011caa0c2ca5e872a9cab17ac2f785ed0616451a728c749174e193c8b44e4d914e4fe2725c8a7076e3aca715c2c714f1389e33c8e19812212da453ce27114e38625d0cbad06fa2e82713c8a71c4d381e60885cb1afe381a713c39b071e29f270cca89072a2fda607d1a5181e1b5c6034e078ea64cb26f4c389160937461cc82c3077d371628485d29b8728c42868a36938f49744e34117939228ec5008117146d36e61ea93f49b6b1a7434b80b69b63169c2d18a3e9b5f091416c828a9b170cc45d34d7f8a2a146c6534d5f9b1635fcb278fd2915b0eec1a64117822e22b26a1c44922bd350623480b69a670c1c5d34d1f828a0ce2638c5150a3631c2688c387213133de0e1835699df4ee4ac24c8babe628ca61ac98107ad30b62e3850d2251309e119828b051e188495849dd86f62772609c37713ad17a63af85e8982304fc5ffc17d02f2273a5f5c2e52c652ee68cb90dc92930ccc5bc841d16f229042e589492ca52e4e31c92f106992de6442874d066525264a48cda96bb0e6ca258f7e969b149421f84a2965f1b7438e4885910a2b6e986833295570f1c60e49438a2a1752444c3df11110c4e3d683db07fe08f418989b2910b336c520817d148222146468943048a0ccc1fc85a914820f5c662841110661e347868cb50d3e1dac361c6c30b520914a9590310126042c4e2829305b218c4198924f0dea3f7ca6494da910b29048b08a41191a0f7c2d4888495531b140838546936b1a6c34a80b692ef1bdc70f49178d9a042c613482b8dba045c613433399be2904199882b122e25dc4da82bb136e))) (q (ReplayFast.packedGroup 6 0x26d439c94290b7e19ec93d94bd06620a4a5cfc5a51b62171cb258831100e1a4441e87e910661e3479f8b9f22ce457a8b4c3dd2bf1457e9cb842d16852e7e2d28db10b8e592c41888070d2220f43f488330f1a3cfc7b7916722be229c1ef92d12aa22e7a8afc5a50b8e592c41888070d2220f43f488330f1a172c8af842d1efe2ed28b3cdb11e7e456e2e385a52c9620f43f48831100e1a448ad8f6ea2c30f7caa8515f8b7e2a2c73e515b87fe451e1cd911787be38ba7b7c42d15293cfe63f8c771b623dbc8d38f3e815302bc054821c8d231a4435691249e7f171c2e587530e8e592c3568f3e9edf3dbc63b50bb87ee1ba439c508d822a301a7b7cc7f028e16946d885c72c9620cc3c6939716ea2a8c9f08c0d106a1e1c62183891ede1ab43a487050e0226d4ab18c87022a055a7b7c5c70b4a36c4b258f3f9062201c892415582ae05541ba8389114e0e74028931d16093c561ee94e29b6305fc0bc8aa2982311140244679978e0b045ba44b5870629aa127c4b5049d11a6234857d0b02167c3a486790d6d29569c682cd16a11dbea90866489c3033c691412d96ee05c208bc231046e00e404040bb817604b4976813f017604b408b94a905b640ec1d5839f048a13841f88c110b96445ca699069283214cc645832d211a48d478a8eed0e1a3b6a08bc1170176226c0964117822e02ec096876f0b7a14f416d824507e2167c259821d0fb642ba3b7c12d01760fc43a691451a3e003452a4117817604b416d811720760eac1cf824509c20fc460885cb1a3e445ca69951503be14cc64590bb13c9045e27080bb18221d346d881170b8e174441990430edd3c5616d83f1222e58f2441d0431105191e32385829947328c2774e399f8e4092275cf9d1ede0794797412d827e04b20f8ce39083207c2096c12d09d53b261018f14986b537c7c749919e7e3ca2096c12d13220764854869093f33a8c74b81ef1a5507c676d8e9503e23a824c8cc1113f204b44c880bb13f204b46088419242225e24fcc12d09c227924c8ce971d463a640f2868d24e63a0a441d2f513211dbe50287eb148915165b48c34825b02ec868888313f202ec1d583b1028a483c2a2812d0d3e1aac3b749f989c230444fc476f89c2304458d8ec902621dba7b1d0ff27be0a32441c4e111051dbe8b88e28804f009c3b7436d835221941b6822e89c302ec27092ed1ec53dce10481ef1ee53cd610481fb1e6904b658d94dd067e04b272cc7451cb21d1a898c44309493d8e2708f630e8d44962e392e29ec702ec00984e107e250a489987450e0a19cc72c892f87e2107c8c8892e9e7f3d8c79f4f918c520d3a79fcf3f03d63e4288ec2492909138609f84e09f530b6c12283f11f5139263998695257113860a38e490176138416d83f12236445e1228d1f0fb602d4a1e83b89c93051c05d84e11afe172c2998c111c91423638087410e0a2ad4a2b4e49a2360fc48a2874d05b60914a69814514aa40f4a0c832d2aae1d047708eed246a4232703d2291d85295616d824507e242bc18591570d75138609f84e101760fc452a8013241e46448578981287a106a651c737229d295627080bb1822106452a9211028e07644bc4a559c92172c29980bb09c230440648091254e14243a68e0691573ad474b8ca303e622aa527ca5523ea293a87ec53d2c05392627080bb182204fc9089191028e2c240ec841912f2392476c50ef8c4255ea86fc3051369304e8e28c12a1bb1a7c3b5928b051d435625484a30c4a458a617ce95185e3aca85dcd291d4207bc74a50af827e051c1dc841aa1332cfca9d8b24963353248af451d8a2a147458c44e181760fc417284e10835424631c907ea11f14f4040907b807600dc2b34c1398261ada1b6c03503522194147836d183941e60b984690cbe129a838c07d24ed406625184a90082198422b4fcd8e7619cc3a686a0910308dc7e6822e8a8b0b941f88145241e260435d44e181760eac1d885cb09c214f42a285350a66536c90786f68a8b02ec80c80bb07620b94907919101022c22270c88101760eac1d282e507e2172c29980c92322091c0488545052213842cf505d8e9a1d242e1911c9103304405d83b10756220480cc2e507e2051480c80750442260410e80890515406617296069f53240c7d4828c9d1322947878f4103d63e520f6ce892a0e08140f64ecd9ef63e540fa8f409d333b9474b81f11d453a167a38fa103d63c5207fc0ff1d0a07d4a8e4e859d0a079c74c4ebb8076565a754c33107ad392e6da8c169c733b6c75981f51d29381e5298b33110e2cfa6a4c4471839350675a8d2b03e63a5a654c5eb247915367118eeb0a9a3b12651cee503ea3a5a60ed2b3051d27060d3947320fd07b60f68d488a8b15141eb45a38b4e16945ec40bb817613ae6088eee817702ec51189c1017613ac60885cb0ea6168c60e4c2ba43e20349ee49c1817627045114c238b7e49824e0c5cb0ea613ac4e080bb0b96304460ecc7117fb14cc76c4a8f8a2a31fa0d9c4a1007612a205dcbfd0e8e2a3c27580bb1c1609141fa81b30d3a305c14980ad127d305e1fa907097fb2a3c27585cb0ea6168c05d4a8f98223bbc05d84eb0b961d4c4e0c69f13821daa441cc1111052a2e29e87530dd6558c2df86950d3615942b4872b255a160c2a18d408177304405d88838b9614cc6458ed88917) (q (ReplayFast.packedGroup 6 0xba43a6841b0186050c1b1836706d60e942f98197297a1d2435b85eb0d1a307401c8a46a24b4b4461250c7a5a2302285ac24b22f141761e087c71d6140f62e2818507fe246267bc185228d2e961cb84328aa30f541e9834a89770e1467b43c58aa20f1425d49c18dfe15da447c1a71382223c1a645cf8b9e2e926bfccdf130e2e52624c6cd199d2ad62868c7c94ab145462449ff830a456a47ac059059623d24e4d1610815028602c838502b5009e01380a1018a02ec65385c70a2f28cc9bd8b8088cf4b444ff40a19afe2ad42338ab51afe009c05089c9157e2954a5085cb2c123dbc28b4a559afe2ad44e749c98176299a050d03d0142171c52a88330f1a4e5a050d03d156a172c29980bb1afe272405091f2a07b2ad405d8a671aff35fc55a83409aff172c55a8bfd156a009c2e58d7f2c123dbe4bd82b126c535fe0c18ab50b9602ec2998c278d4e58848084bd5888e01d433084a696830e045ea49939c4e264c25b4ab5818a009a4f5c833236d271e5518a6722d247824decf6f154526ee1d590b49327093415c49258bfe0e448d547dda5a24e5c5b145c38b4a1742214c39f0c35009e214802702f22ada214c429004e1f7405d89290b8605e40be89bc8b8702ec0bc85c3124a145a494c14507e61d349b1935112f61d1493e870107ae2ad417849258b4a0fac343872926c221dc40180a5270a27223eec429028e1f74141c3f30e9a4d8c9a8897b1a0a1d14175920524fa0ee414195d08fbb10a401385cb124a05e45688a67244e576c55f86870fb924960a288bf028e21941f882e9230202a449290af03620a2c60e828f07aa2f642f58629069e304c095905c924b01b40d48c26854310040e182a0905b4d8453346a582fa26fa2e1c17d13751686352886e8a2f05f44e8449580da08ca233c51b138d0f0e1c281a4804f0f0c5eb83c3004e02ec6538a3310fa2e02013c3c317ae0f0c21480270b42169c4168cbc804f0f0c55b84290786009c2018cbd218e3bba013cca7028a22fc0a385c70ba220d43c38763004e14242f8806f18a20e240ab810b2652119c65740278b8e17444199043106a1e1c9b2878d0b96051445f814718a2307c432838907de056c6bf805126524f246578093004e03cc20c8eb2804f009c9924467888a12ac492856a8787449423383c304a61a9c2868ccd0d0e3b9a233c3c30a36143423380bb13d5119e1e184290a1a142428b8b8905d2030c054821d00de03ea1e1d1250786125423380a117ea16944c94467892a0f0c23391250b8627da24ac3c308ce02ec5a843c3a24a119c24a892901420b041e14929892a02ec5ce85d510661e34a9d4495892a29142e1c929266d125605d89ee88d3291499b89ee80433a8c76c8d2b1d2e3ba407680211b7d119e90f8429224a11a4061821d00de051c23a80cb092a219400f85710baa2d047518d2b1d2e27e4418903d08ce2bac4038a9888d311a424ac0f31db111a60a3921f08ea032c89285710b96030c432821d003e01bc01385c308d23a8c74b8d2b08ce3b42013c06f0196152429e84451db23a8c7778e971a563b149118741004e160c24a8ee497574bbc5d44b418baa20cc5d58b4119660fc48b8c1a9215d2eae53d895b17552d062ea88330f1a4e5c8b8895b16813a867508edf05363a52913ca67266e2b42911cea31d2e0a6c774521f8b9614b476c51f985d640f28f9c0bd1b7947869cb8b6aa3b70e548c151d3a72e27ba8e6c95b185146de2e38a54a3531d34682512588521d343a287010e8e192c2ba83f3285247142f6867b2ba21bd41eb832d26a135fe9508ee2985705e4615482b873620aa5aec17716b910ae1bf842a910f05e444348f182ee23c2672c1e919c90186316806094ab1694b2548cf82ee233a33cc6790196295264bc50d2249005e41d80169917325cb28490d87ca24321a0cd7f19150cbe1a0832e9b730fd46dc491d830a2472488c17b122121162018844929302ec4a4461b85b640ea018c61b006125b61ef896c826b05ec09a4ccf8712333a8d3c17b24c946960bd9434a33705e49c54d358b5234d28cbc3ff07fa2ec28b0c3fd2a853cfe2d383e11c5d10a68cb817f0852329c2148f3ea22f171c8a34f3fa32e171c55b8bd707360ffc493c5a9222d10a68cb817f124e10a48cb8f3f0a1a2f7c666839b07be53fc1ff92809e7f143456094ff0fc23cfc0a38a8c924f465c0bf84290a1a146c4938a3895170e048b04927a33610a48cb85a50a1a172c5ef839b2ae60ffc4938b892cf2330439c8a8b1851466e9448428a32f10a48b5cc770a1a31fa8afc29d0ea91d769e493ad0146026434186850eb93cfe4768ac097b3091c12484b697a3069c1dd4b9f815e0a3c87f916a9327264c99b86870b1e4aa2348c2bf14cd168e9cb92d116a910a634884291e7e36c45cf8bd90b4629bc5e885c70ba620f43f495e122bd2e7e34884291e7e36c455b83ff232e32f2348cdb11e7e1a445cf8bdea32f0f848adc39b2b91248eae389228d2316942e3964b1062201c348883d0fd2456c8bdc42d1775459e1ff9166a2e34e5c52b5167857e521a406d21f101a3dfa214c4291e7e36c45cf8a7107be0e6c2ea883d028e1fa4500840a973f2afc1ff839b0baa20f41ef940488532e7c79f8db10851457e0a38bb08853051c2ea842918a11ce63a287010e0a1d1c1fc80a91cfa) (ReplayFast.packedGroup 6 0x42c7bf85a525a24e5c40083df17122e445b08919095e143489c9563079635dc23048ef830a2e549cb878d1066256a27ec02102da009c47781850b4a17142e888330f1a1aa408684fd0f1a4e5c28694ff171513f62d285c50ba220cc3c690431062201c9cb85c50806172c3a98b9d11fa2e243a389a70d9e12bc356845f09f923be0c28d7e91c30fe44a041d587f20c048ad94bd069e07543758aec854f0a34153873e88c316fc23046b18a6e167c5ec829108c31a043968461261d173e1fe88ef2bf105b601380210d6206142e788e10b4a17142e8883d0fd220cc40a878d1062248c1ef8f0d02da1aa4a7c810b12a203148368a1492a30fe45f38bbb0dd60c048ad834e924716940c285c50ba220cc3c68bab10661e3478692d1018a2812470c3ff12a1173e1b685a50b9e248c4704941860252f40ea48e1880622145f688e120da4582491c3ff11c3061488b8cc48b9f100c442818511c20ffc2ea88330f1a44942e380c50b9d23861ef89fe8d63009c01089230b4a17140c285d10806172c3a989410e8e1d1432588e1048a25cc35848e18042100c2e58753004e248c2d285c5030a174441989410e8a1d1c325878d252a4ed43858249137223824a0c4030b961d4c49185a50b8a06142e8883d0fd220cc3c695e10e8e1d14356864b1282291c12289730b4a17140c285d11066410c5f989a70f1a20c440394ff206254ac96891cd021a12f4499898509f9291e9da8bab177609244dc49eb87fe006a4c2c6cf08bd25462d285c519ed25062d283e12079248e19980c506da169449182bb1239248e0c289410b8e331c5ee83e1124525060c285d3106633dc82183ff12de2fbc4a0915b196522ce9da86b70c9e181a3fdc985017a383a3eec0c90ebb091c4dc942c8e770e7c92146b190661e3447044bb87e2456c1cf91fe804312ec010464180b2549a25dc1830196146c2e58bfc804305e4010436d8a1a3312010c021004e0db425d85a50b8a1744419878d272e2dd2230c4350ad9117e230845f0eb912ee5b89147272d0db61b68021004e168c25d85c5004e19042d285d110661e348e9464187de031406186412a1e24fca0f8685a4fa2a62320c0c30d4e03141f78301073e45e470885f31b66507c93e80f31bc21d242f6867d1122157c86044bb804e168c6bf43c5abba33621b6c0210b4a009c25d85a5004e168c1b685c50ba220cc3c690430789168e1f9897b26a249f4459436d8d6227ac1b644bb991a17142e888330f1a168a1e2c7dd25a222dc9d6436d970e261c663402182f200820aac401097500861e2802106da009c0aa942d12d6032230dc26f0c7105561fa85a5004e186c16e82e710ca0eec64685c50ba220c441a8c430f8e1e1c3b1864115ca100466787fb02a91906173838502b601444bc461b818a009c1fa85a510ca186c64685c50ba220d43c3873b034e54641ba815b02ae014408589510d1a190488e81990d0a4b2a320c68d0e9243eca8294390c820d3a39dc5a50b8a174441a87630f0e20c43e383bb18861cec57284011d56333c3fdceb102161b349f7473b870a056c0ab805102161dba342d0df069d186e01385cb0ea61fea2e1d0fb0e910db62e585c306da091416d861b29a641a4a0b9419075614cc1a09557246e27940ef899086db009c1b6874d12f624543a2436d804e170c2d28a410b8a174441a87630f0e20c43e38a1506da2fac3a289e50df20e141ae868502b50db6432836d05ca10644f28b7f12f10db643283f5148e0eac0d3836d22fe1cec3508fcd153354143a44a47948e27923b7cd4d0d1a1dba523cca307ea1a3491a92150cc91a160fb871a8b870fd42d2802705d2170c2e285d1106220cc41a87c70f1a410c3c38d05018a21943a691f908360dd40a4872102ae056c07e94bd00a2008c52384ef16162cfc57993ad20a24f2437f86850d061b3c04c800306b9291e34680692c5d170e06282e907ea009c8fc841b0b86256e8db8cc48b870dd44328831106a201c3c3815b00a2331464b86ad0e922ce403484ee8043009c01085a5218e17142e888330f1a256a010ca47004e0f142e18ab505d24d8c01385c305d216942e285d1106a1e1c419878d07e2219420d837502b60084470d2ef187500862d285c50ba220cca7f80510b4a17142e88831100e47342578a990a06116435680208b8729048d486b11066170c2e38c2516be331a1e2c3c520da23841e28027191a16942e285d1106620543c6883107ea47cc8bc915b048e487c0b68c8683ab0c041d081d4a43f0c043759169069d47ce18083f50b9652f49ea875328514786821878d28b545a609585f2a2b70fd48bc8247036217ca0ead27f03321c1c0ea910891c30f141cf915b11c24d441fa839f0b4a17142e8883306024ba4522515b878a009c4708a40a18f169486391478f1a27ac63e43c5878a291e0138a47018a2ad2604c197060e4512523c0c514810f161e28a4718120e546064c0986ea0fc4b0f8ab4948f009c5234afb8216055a1e2c027148e0f1455ac5a50b8a1744419878d25de28124add2ef18190f162d285c50ba220c440388350f0e256c55a8c0c82db14e4788816d022a0f1255ac5a50b8a59242e8495b87e20ba420d814306ce0dac1d2815b032e1d240288c130d5a03ec3468c970a1213bc4ad8afa948f29045238c09156a256a523cd0507e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c568871f158a14e42d591270d5a2afc8d184af11ef172494c48ef81c24da4566488f8a7241f22abc1b10039038655b8aa301c223bc0708acd111e06540618ad1157e16cc38f84af11ee2ab42f3850b0aae2b142db891f159202a410e86f30a7a488407992010e022e7c14781b115e1247e2e4845909fe202440587d7103e14dc2bd89158b3e1be4456ce270e91155e2d986d7279610dc43a8877102e200c2ab8169115923de0ca8ad10e3e031453c83ff018614ac3798ac50dae4f2c43788fd1592051c054821d152a01bc1c188f691fb17249b848f7a62a0aec07d48ef82f6273a447cacd111e23bc55b89cf14ce528455f48ef959a223c55180c514f22adc3919227156e299c34388770f5e576c96e48b58fbe3c52456c5ab095e142c4cc46918d222a8a447d30d15a11c261fb870890ab24a42d1484990920cca1e6c3cd05510e2e1c5837f21f10e2e524838b14f915a62db856890931724a9a47b187da4e723b9d59911f90c5e18b87d28c1f16c430747398e8e1d14a9f8e0b0e7224523acc2dd13890386566930d01c11b8677686859dca1c3477546779bb206ba32ec3f90d36188c39f4615877a45e41dd45ff848a34ca2e7ca9d023629fa25ac5ff072646aa0f4ca8d07062a6a09ac4b514d903865668ab7026a03843538ad10e9e1ec453340e1956e4b4c56889cf0b620fb404f83f1224e50543a792e1240e107c6e382bb05ca0d0c8c780e114a607a47454135826a2b421a3cc1d07aa3e4209acab7154604d42d885cf068e031453c8a670c1f0afc1ff94ea868f031453c83ff068e2b3c543434787fe0c044d087e107ea0f842058dd106ea294c93f81a7068d173e5518135152a0ff42e780c514f226f41c187df133a25b4844842b01261b643408a5312ba2a1a2e7d22710f221ec3b387e9138d04d655b89cf10d6299c09a8a950b9e41b454395771e1904d609a85cf922229e209ac3fd10d6299c09a809f2b760aeca5f95e706ee1a0445a8a868b130e041619571078514ee96f82a0884f23bc9684023884e014c2c48027017200840bc8023029222142e28fa5107a1fa45458a1b26f62db44b58012884f02e401081790046009c44285c500a6162461e8a0d07be3e949bd883d16ca1fa44b588a31761008e30a84270196008c3918053061a14ea2bac58720bd14ee2e28fa5106220d43e3881b0f0e1d8c37f8389199e41cc755857b0e3615dc1ae815b022201340fb860f090214ec03186e110aa1dca28bc39b1391109e05c85890042009c2ba418584fe0b9c45640b9804605e421340238042008c28b81850b96009c35780530b1216a4a108833106a20f43c690430f0e1fa4a16950f002202e432e85cf030a1714af08a1b01424dec9d69051161e2db434086cd286d19762d4818518a630f45068bf3134e2e949e486810d9a2c1ca1b89728a2f05e42e5802700461abc0298589004216a4a108833106a1e343c387630cba145c51a80a112b62c9c1d582e5111d145e010858900a6008c2e580270d5e19742d494211066410c82886cd275a1a043c6928f02164f2404985c50cee50dc28b46778b52508441a878710661e3451980a1213119762d494211066410c3c685c518a628349bd93c9251e4eb48288b650126042c34086cd120650dc5d88b0700b20b1452a826c8b9f2a2c63c402382f2008a233c68504a1008e06585890042009c23385750c2a0e242d49421107a1fa441a87630f0e20c440d87c70b8a055c0ad8023199e173c37f8c790af61c6c1ae86d50ced1856010858908ce009c2ba85c5187a0e6c49380c5232d15d66268c7507120ff44ff892688cf014c2c48021004e32d48fc8c51071200842c48c510b52508441a87630f0e20c43e3815b0dfe0d7438d81f7164906160c281831435014e2c48021004e23dc2ba80210c2a05e42c480270b961abc2d4942110661e3423385a9284220d43b187871066410c3c688310f8e17149f08bf9123e30841c486ff1d564eb49e4952f02b60d7438d810d022202540298759109219724a5d391105d185630a85890042009c2ba88f7914e05e452385c5205e2fe460283fd124d18b637f88628c2b05e42c48021004e16a4065862d0b8a50844188833106a1f1c40d878d20861e1c3b192d117f2308475586ff0712333c9d6815b02220d742bd871b0c2a19de24081f70503013c140462d929632da2fcc5a717e516260bc8021004e23dc4c285a9196a17147d288330f1a18b41ef8f7f0b1224641ff83f722f20c045eb8caf20d219dc2fc83a1164918b663b83f722f21d344bd839f0e8a19ec383831d033242ec3169472948f306c9f089ff8b8e32922bac0210e9a15d40988e6f0226045460c48f78b52009c01088f7196a50842e28985197a20cc821878d275a268463b85890eb62e024d0c30122b60fd48f049858b52009c0108985196916261cd858891ef009c01088f713420e7c18083ef0b52508441992e9197926862d48027004223dc4c2d42110661e342d492d1183d23de2d48cb7194a2d7c2e385d111ee306a447cc49111d19deab186eb0cee0d2413b90ea92e7283404e8b6492b72e0c9b98a3492a30f741ff89a092830e348c14923929a0f54a3a48fd903a15da477c11328f91aa615e94c68cf30b1c52244fd8cf24e8a0b6c5cb28d50086010816d09fa009c47785c51f4a20cc0c2878d0d52) (ReplayFast.packedGroup 6 0xcf490485f3028e110c236949f04ee408c8078f2b2002364c30c886c8c374fdc30d8d8a8ac704048ba434985060614495814b05ce544c1de8563069203bc41d4563826203cc2b143498506061434f892b116a0d242938a0a8693527c5584185818a0a0c8d4818486075634a3642779d2e352c0a68e3e84e302bca0e4185830a1a6c55a41858d2a24ac0a59513156a2b940c282710776219479d872f0dd61a54495814b2a262b9413883bb030a0a0c4328f3b0e5e2ad413b8303069206c445f472f8296544c57f8afb03862c545ae8b3086931a54495814b04e206141dd8283156a0fe45c9834928e61e940cb948284e3061455a828307f20c048bc915b048e09c41a7872d051e02bc2f9427185062ad48ad818504e20a3c057819284e30a0c1fc8ab522b645e4123921f028e0c9472481430a8d0616495814b05062ad4138872f0dd6558c0c2812b03251cbe075827110ca24ac0a586950776544c1418ab515fe2bec20087330e5e197439c826f1b151ce60a588b9226e1e6401b87388e672ad41418733036209bc5d38303117d1cce495814b2a260a0c55a83f929da0d241a6812f006e02bc6dc87330cba1e6439cd05511262cc2138c69505062ad4495814b07f20c048bc915b0286051ca5e8271048e09cc4c0921f0e720d3c1a49375006e48241b587490d6e03cc34684c3279e2c8a39cc72f17b2158234acab50d2a1a6e39c82828d2b0a0c495814b156a238417381a707f21a544ae93cd051a1e5c0cb8bd9069e1cbc8c5469581860b9c0d386950d361cb439984b7231651b445f891f0e5601b44da95ff0e912bfe5e28be52886224a57dcc412886224c62e427787f21bacab1827706912b966478bf105862cea55cd50f0ded2ad614191a9018a323c65c8bf118720ffc52a892a916b052c09888b516e6387a148c28f052206c412385de949304e40cb492b949224ac141841d0e9a323a524c28323521da24e4c2e9249124aeacf89c905060fe434f80b30eb20f7c5668a4906ea24aca454a49850604dc45f806b07f21a7c059875928861dac3668a4912ba06c4092828f00920aec2218409293e58c2524c137117e030c141813f07f21a7c05987590b821dac94894bd0b864e04090844b2992159a2e1c6b70b85282e21f92629393100c3b44951837e32ea3aac7550f9234420edcf4703b63e9a45ac1310226387a2d5c38d15fd0c8605583208aeb044c0ab8575084d0a0e2d58c8f127a16ac1418c8e90330e7c18094f50cca475432286068f33010c01b823520aa2c52141c0c50b46051c141478383763a222bac5750f050f061e08a0a8dcb170447d83a1151a0474ac541c587fa0f7420381c50fc116ae06286e518ce2e645f8823d13920ffc1ee85ab19720e0c45a8acd02ee25443ef87e10fc61f1c3c687ad038a1e1c7328c3919aa558c89c86810f324b7466d8093254e12cc269881904391b965f889c917320f742d58cb9027a2b340bb839b12a2292419286e4949304f45668177073625443f18787128230e240cc5c10dd604ac22591988f333aac758810b05f222ea2a5c5c12b16152c37486b50c791b961fb85c122f251542cf81470286151cab186810dd60c043f087ad27d60dd43f187870fc21eb42e083f722f251542cf823b06220c040a185472ac62bec45d41c582260bec0e2411d87ee1ba408e46cb995a206452445438d260942192d2950d950c8627884f308960c4e259801c84c31e34ad1816b0b160c4a12ac2550d261a64361872b0dca150a12ac5c12b164e842a586e90d6a1e620ebc6e71a8507163df878d02de05ac19083250b16098412a81c4823b1b9408e84cf221255940eb8198956319ac75b4a999e66170435986b5099e05cc29f914d06be15b208ec5c1023a559418e4191871e0642546c6930d320c72541c6990a9529f611e916724da559a2d5c40309721da45cc8177018a16aa52ac5b32cf1272615f8b98854f1efc3aa823b054d0dfe1bf842b139122262d988888ed31da46474a4987ca504a12cc3e504b21b746e04a4784b24bf46564a35875e175a3b4c0e10ed226124ffc42b06fe0b0c4e4c7df22b9271e1bb95c4937b4b7c0d24999827a319a4c2c0c5125f1d4c8a9492b85ce04f443280c3026e26123e5d1c50e911da649580c517e20fe4070813f027a336c06181370bbe319c0cb83830dfe0f7c3b48c39023e24bc47787df16760b0c8ae4769870601ac37f83df0ed220bc66a87cb02421f8c8ae82bb058603ec59d852d035230424c2d65500390a9e1fc82a68ed31bfc9758769125125ce8af8f3a9253046c494495ba21242a43a4492b81c2031445acbf1173204fc09e8cdb0186177c63386ff070624ac61c83f7116a24be1ff87c708560d6c59d82f91ce124ae41787cb0fc63c5208fc11f024a0072494c6dd125523be17388ee923f1cac2a148ef834e0ebc84848b9869a1cb49fb465d8d1a1974332482d8a7222e20c8c39915fd063e0c781910fa516ae5f89573191d038656680e111de2adc2d589cf0e9e051c4979127282a20b438085812abe553468f84cf0bc20fbc21189290a6120b60a29127282a1c14339882d14f119cea148673028e247a497c0bf15a124a65ea83b8923f0fc44978e588b57209c2d58ab1017e2ae419994150e9e1be41f692b70dae21d49a5881706ea32b420f83ef150516ae41380bf0666)) (q (ReplayFast.packedGroup 6 0x466c661486180da03ea0f4c403073607a241dc14707fe171c41bc17f0b520f7c48c8403225638bc1c1802e901b14342e647fd82fe564a3eec4030b5205fc896850902ce03ec1d782ee8f4b05fc23342478ed61bac059869f12ba186c0a383bb048d186e34f80b321ba03cc2b19262848f02cc34f876b27ee186c0d88dd3048e08723ccc6eb2ac614f41af90c88ed3008c5684739a54e12c4a1445738b8a26922a7c527115d13de29388bf0156268a21cc17f19b22034568440d8b8a2582106d2a7096608740a2812b084907560bf83ff0806008caed869111122ada0c3c5c71855026e1068ba9013608344fa409b841a103427b8187091a175441e87e909c620cc40a878d106216a478690312a5610b4085809301361ce42b985a91292094c2e585c10ed61a7c36686eb03aa14e42a7843509ea3f7c25684b108ea23f40cc84390c6a1a348558af3034e33a20eac1d517691ce657588e1176515ce5d888e115d113de5a8848d080616a49bc91a526ee28042e284f6891b14545ef440d841a10340c389490b8a12341f09625106620f43f484e32bf2410c4d386cd0bf21a043c685a7134240c4a958ae30216024ca1b448d87ea061c1ef93d3106620f43c687e92062138cafc810b15ea2ef40d383a1248510362b987390b4e0f7c0c3840d169214542e391e7210220cc41b8b4b0f1a410c3fe812909ce54ac2fc89a7168e024c34086cd2ab2516421a8b450ed2033c09f848d08b20cca3b4c5a7225a0ff409e8b42881b061c9bc937d234a1e3450088330282103239cc5a7030e1ce45a48a570a2a479c1cd89668e734de48d3839b14e115ce5a9937917c108361068a05041a061c1ef8573114625243f3880527a515ce0c385728d531bfc3d0440da8420cca106c40d041a1ce40bf86a88e73100c27e817f07fe119c2e38a388e5f13f4a6a46a9880602ec44285c50b52174441e87e91ba2279421688e114291a6e1c189d6881b061c20689490b8a0b1c397440d8b52061c42e96290baa20f43f483df1145083634d817f0e720ffc2068949041a0aec2e283f50d525892206d38d0e720f842d4840307fe10343f3880511b65084442813f080616a4a108885004e032404892a7146e171cb1247398b520ffc51d817f07be171c33c912a8d5320cc79f8375110508362e2820c8d371aa434d472f87fe119a34dc69b0806061c16383ff07be10343f388050fc21e3439785a7284204fc442472f92864df45c5472581761f7234dc69b0d5325242e283df0b520b1c0c383ff22551a6e1ef85a9058e061c1ff840d10ba1f843f187e70f1a1e1c402952b0822061c52f891d0736525a2b9c5a907be217445187e7100a10445ac44f7828e2212233c5a920590f8e390846707ad06e62da871f07c602940dc933710de21e43e98767268910ae17d8401136613da1a4c17716bd0c5e2da88f084d71b6438b885f10c2206c8218cfa84cb16f42b941b98d0e02941359336832330e40c882eb05c606e417482bb030a2e646708c6917e22cec1f1823d0b6a03cc39786d907261fac132887510ee1a043e087af12a24d4c35481691cfd0c3e8e285eb214d06460c88c8e8507416c8df4191987206440c28ce083230a0c173819105060b740dc830f062e0ffca21813d02ee29da18bc3db057642140bb82bb08121f8482187df05ce0b7407980c3275a1a04931831714ee2944561842b20ee17cc5494317827a177c2258316861f0a0c16e82bb077e1f843c68947159e0ffc187431796622f942158c5c8507031414182bb062e0ddc1c6899915990c5e0c28317169e0ffc8768938861f0c3ca2143178e3e0f6c5f883ff22ba08f40bb87df0fa62b3417d899885070314141430f827a29da141cb9917e2459c3f090430f1a1f7c38f83db17322fc41ff823d20a20c5c94742658e4a099213bc4f12216112444e41dd9b0a367c23c8d7a837306141a481b905d60b9c1418769099a052c18741b9869203bc0c2827705d2031435384cd167606e495191132bb106e634a869b03ba17ac0dc4277830a09dc9ea8f5705ba1a340ee8b3b294603bc1a483650e8226346b842779eae0b7413b81e121d109de07783490ed23d5c59d8739028e09dc0799055249e26341b28749245a358c2528c9e8e730b74077886520aa2634082836512bd0abe1578da086931ce417482e706911ce6397818529461da40a58ce28e670fec1eb472f8832104c1b7c7450e8e49f41b746f58dea1cbc10081e71ee11cbe79881f51e0d1bd67e48f1d03d63d4234ac6950dea07d41058d4e8deb3dc40f98d9c8d371a6c37a81ff0402367237acd6d04063f2234dcf1d1e62082c69e46959f9235b40fb8f508c6356c46c445ab808a114a13bc2770b562c52187c753061e3f3a1a4c3490ed10e5e037801c8693052c1de428385ce1a9a13bc391072e302a0c2c283030a227c141818507f202cc34f87590ed624ac0a58277051e0d24ab1895d22b60cf457295130e5e219479d434985060614059869f04ee374c495814b061e0d24acd81931302050c1db8e4d1bda05a472743498506061413b8dd304921dac1fc80b30d3e1d641478631069205cc346892b02960c3c57283bd249e3df49318527293d0d269c086f518261afc3a442778506061434f85c101661dac495814b04a6032c173865d0692558c06180f301de498c2b1861b0776) (q (ReplayFast.packedGroup 6 0xfbc8fc85a3030e0c041cf88c91c220c9440c85f31bc2256c11d82510cfa0aec07580ef01e6475c38380070bda43048b482770abe490c25495b303362a9c5578f0b14b90c460308aa2841b01840618027028e051410e80ab15460fbc8fc800f15a210bc5338a9514a62b148fa823d08020af42d0406181860834011806107de47e4007818706020e7c4648e110be61f546f0895b04a203cc8eb85ed01d6442c86041878186543c1f18193220a2e3a030c20d0046030c030818707ee0c44ab1854322f1061e2e5875302f23bba030c20d0046030c0c383f70b820184188c5c107ee543ca369455127d08360618027028a0874055820d07de0c44217c5bd254e14f4095844b0faa15b4198832d009203bc20d4311804e003c8fc814710ca0c442e381790f0610bc61587dc885f317c5998389057a070c74783431d190c460bc8798841b051c01385cb062208343a9842e862316a40bc886d16de30fc1888c7a90d34f3c8dc8b12848f172c12380268e73172c1fa82490ea6008c3b586cd10d220d43b18c8d199e310a123c2470ea61152217c7470e8a1ce4217486d96ea171c2e888330f1a39946434187830e324a434c5a91f4a265c2e848558b7a1e34821928f279241449d6810b01261b34340958d09e5061e63f8187190d20ee37f8387034a21a438d47dd8f0631ac66c831187120c42397d3c9275a024c4cf472595a22b1436b8693a902299a32ec6930e4a2154a4980c911920244a168027254e197439789cf02f2524c464920f232221b43ee83ab0832505c9298d07061e1d243828473246a3b447418d2b24b63b923eec3ef10751cbe3ee960b02fa1cba3eec1830fb919761f7865d08411cbe3979081157621f4530486d93da4ca44f8483b8b5227bc50a8a45147208f41f584010e3e171c2e88831295e20ca41bd37b2c511f763c187dd10fa33323eec5150f06221c43e8cc08a2b14543ccccc1265233323c1cb9d26522e423b4c68d23d91d7652293dd14791cbe534887d15811aa69bd8a668d274f1c06486930e5d09263a38745276a192c124894c8d2702ec3ae467b8f8e1ecc16283871e063a6c45e44118a2a52dc208465d99960bc2327c5c70a22173228bd0430f1a0fb49e4928f0e52024c085868126090c460bc83e92bf9002e0058ba90016145c09f813d07fe16a40bf83df0622171c4658c0280a7014c5434517801630a41ef817f0b520ffc2e38919150d119e1c186a8862305fc6128bfb0b8a0e0c49341d58896087209acc29030e30c204dcc372bee30c2005c09b03aa002c2d4817f052204f409f813528422f4c8db8bdc8523008c53c400b801605fc09e813f06da04d641e87e922f5002e2d4817f07be04d4148836d106620f43c687e902e240c421680930216002c233869f0622456c14788e727ed0c461888a6a88cf17041fb846700c30c948bc9455028654a2005c3f70dd6558c3b5869308ce0c048bc931b069e09441d0800b00c1119e28b8a6a852304d41ef817f0806172c3a9829106da20cc3c69043206207a49e58be685231d1c3a2864b0b524a549da91c506da1c2c33d883313721e340b8809304ee03cc7ce902904be2d420f4ca7b022a2fa209ac403028e04d4123820d17ce07a43c690311efe0a4453585c707fa20da106c20d2ac6134c9534135828e05fc20185cb0ea61d1c3a287390df2119c5f393290dae04d49a5446794f62fa45de83fd233510e694a8e272a510c460bf84391f4a20cc41e878d0fd20c448184439976e25bc46f8be286db16a42e893d30b8e2f72188c11515162ed2148cbdb14e107a60bf85a90fc220cc4908a7115162eca0eac09b03d20754061811f0bbe04dc8a985cb080624bc09f83ff0b5205fc1ef8291032e06c445c837508161f9c40294210ae632d41b685d28523075406185df00d6047c09f83ff07be05fc2d4840302ce0dd41d794b908160bbc04987e701f6201428485730ba507a60ea81370156172c201892f0b82030c2ef806b023e0fdc09e8865027e0ffc2d4817f07be07a434f81b111de0a4432e82bb1cf62ca489541e983aa04dc05583df02fe075406185df00d6047c09e813f07fe15cc3ee8927057e0e0c5b541d587fe05fc0f4802700460c4421c81d511c2193c20684668c9f0b0c52944398046009c20687828623008c0bf81d50ed20c442e293d30f0626844194311804e2b220f4c17f07fe10e41fb831103d2193c059869f2ac6257430d87990f4a249c3c182bb06ea456c5c947998b8a171c206919b197d1e0e1ef817f0b520ffc48c892707062a52327c1e9080610e41fb85c102fe0ffc3cc9179064a51540a1859f0a8e558c7998693151a094405b874900161a34327910906ea0e8449382ef0f062ca23ccc3ff0ae620da0f4c43907ee0c442e083df02fe16a41ff8403028e091c41b85910b8e07a4a5c840b01261f7c3f087e70f1a1eb440290310baa042c284879910760afc11e87d305f20f5c45d94689077297c8cd8b848f3317043cc44398806172c3a987470e8a192c21c83f51246115605983f50e8a1d1c32587390e0236d4a148c1312ba17b412480ef01e6305c2c090d508aa498a21cc4030b961d4c1ef817f0b520ffc21c91330ae6246434887a48873100c2e587530e8a1d1c32591f70806172c3a9874702fe0ffc39c8439107607a48878cc088730ffc21c85c71582) (ReplayFast.packedGroup 6 0x1e3452784bb16664df49ee8ae089ef27448fa89ca8977279c44389e0891b048c00e436d801e0392196c49f109627e212ad03b055a22aa106c3ef1375039607281e9861a061e062800a81cb22142e580e528d5055e29e955a81cb0c340058255004d02e61f7964280c32de4777405380d60072010c0890039002e01080610016014c5d48bc720a60eb407780c30143047c0b340618016014c0108ba9178e4d6409f8b79075a04f403090d313ea2eec579817d070e3ad2030cb510b8a4dec4fa402180a6002c0308ba90142008405c8a7881432f1c8fc83ef01420ba40728e11083609dc432837514f205e41b68831106a206c3c3876302b6055c028811509de2ca45718aed091a2bba09ac8670e35028653c8b5102f216a4050878d106624845ef40a1801e0fa40bc85a923f20fbc73295a302de2f9c049810b0b7a02840c3830122f238443ea91d701e613ca050c5bd01860fbc953821d09621f5422590c924760cb427880f3083501860298ba90142014c53c80b90b96003c09a86af02f208340f485a7284220cc41a878d20861e1cafb89a127924a3c9d690510126042c34086cd286e254c03041e98b8a003c1f785a91f4a20c44198835103620543c3876303d212345de8301097652f437688b30c7912362de89c11d56333c29b906e862356342cf41e997d207a4aa28eab0d9a12ec5de420d93ea05e42e586af0b8a2fd42d394212bee4dec4198957169504d605d817913ea12342ea88330f1a4df45a840a180a6002c5e3402194da00845df406193e62ed40508aec80a7002c2e58061041a014c09f813d07c6030c09b85df00d604d460691530e9a0c4417483f121a6065c07d82770a5a129c22ac0471a910c466148c3b16c220e460f413580a6083406185df00d604dc09e8865027e0f8c030800b181a091c09a82e921a609dc6148c37182a2c04a6f94cc848f02ac29384f70886129407d862105d64eda09ac5a9001e04dc05580c30bbe01ac09e813f185230dc2b98c0318761bfc1238c31024e112c024809b01f6142429385cd0622305204dc0f305d63372029c06100a6018422a820d001e04d417483f10ba2106c1ba80c3150e30ec61b809b02f23e94af185bd0cba20cc08583250be61e348218cb308961cbc578856c8ba302cc1f882e90186051c10e90af10ca566c03681a90d3a03ec11985270f8504d622a800f041a018409a85d08cbb16f455c946d082212c42e1861b8bee523a2e8c5a9150e30ec61b8b6102f2508404d88330f1a410c42a93ad01e61d6c751413580c2083422a800f0186051c10e85a9150e30a461d8c0316c205e42e383890ba2578c09a8833021616f429e844b208623142b6409b81362a1a208c5bd06050836208820d00c2002c60683f10a8b04f409b9493241e0f5c2a2895e8b4317149bd8b608b2750e43a445778d920c2a2a1c09f013a2d5a106c061150e104403084551292008c44f8fa51066410c3c68c3b041a008c2e5928f27924eb4828810b01261a043668953026910460308a0500c2104222ac06100163032217d37b16c5026e04d8c3a882330a443e8b6084f3483c040420d82f21a92030c00b00c2083406185df023e01ac13c83ad02cd0f8e003922d0e9109e606185df00d6047c09b813d10ca04fc13c8197036223bc13b83e284f3030c2ef806b027a219409f824904f20ebc13b941707c74f3c58b42798186177c08f806b02cd0926a0f927d081e1d22106c061027e083412483ad027a4d64a85935110ca2de41f1919104f204a44f28a15070e070c71e8e8f02d2375a1f1d35920a604f41d693512a162de415d88652322032404883e30b5205f4a10883320861e3441885cb08222cfc84c898f27590f8e2d4817d284220cc821883107c610464bc833700a2104462b43e3967e47d45994249841a002c0308a2307c604fc44285c50b962a3c12486eb2ac61dac34085a91a6a20cc4008c7f1a1e31da124c3f50ea609221f1c13f110a04f4511817d27a620c440d8c43190e1bfc9e143378dfe19ea128c4592ade3a9c356859311fe1d22106c061027e08349ac8b7920a60bc449e813d2322032404882510b9651e429a8c8b025217142d485cd1062206c76c817d142a1bfc2bb85370b3e16f435396211c0a05a47334311a17a1c62128c25104f3285437f8a3d048e2912128c5c502fa20dc9bd8b9121022e72106c00b18fe288c43e8b7480c3002c32e80c300c20fd4072820d23f20ba4708841b2a1e0dd4390893f297a08ec12885a914a6103455f8ac9152a100437f81c3034a1f343e787b5100a208c15485cd09f215ea13bc0690ed21d22128c149020e440ca8788651a0a1d3417480b9016609442de859f2b1a40e4aea835f09a646d2128c1791d2e3a8c14d8ee90e821adc3b48eed22e61a12106c20d1545091e7c191f4841b018407283f50b9609243a980230ed6170434f80b30dd21bac2b0895d276e12c430d820d0602456c18e828f1ca203bc434420d80c203940bc873881cb0fd40618027028e11540548247043a003c43291f905d206c420d827105160dd434e83d501ca4edc3a492950ee2083412886ef069e158c01b80fb0a4e54c49e78a4c841b09c4013869d0ee206c41fa828b07aa0834128d2a70256134c13c834e841b1bbc1a7810b0ac600dc07d85272a624f3c19b8b1e80c3030c030820d0622)))) (q (q (ReplayFast.packedGroup 6 0x29044fd80611411047608e813f069633441a5836d827a0314005836d067a317a1b6c93d19b10d2e06185df00d604fc09b813d018a24f4005811b069602ac005800119be1b7c96b88eb10ea163440b91290aaa142421a80fb09e226b48eb830f0616484c3a3434b818a002c08d80c30bbe01ac09f83e3026e24f409e80010a7223ac355824700c2316462386dd08b2401a19ec37d0c590cb63a4929529350476062800b02fe04f409f8095991a321c621806185f60df436540018b52000404a806103d24f1a030c1e900c103f6092807302cd039685f884b094d0186186800b012a00042e5813f0c1204f412a82f728be1744030875329461d1ca1c916301fa00e41964061827a09542e8945f05ee1824092813f023a058ca4883f707c6172c0309255036a4edc0729531143104762e882f7023a1dba12ac60900e20ebc0504095861a002c062800117fe0fbc18683ad012a002c85290532676095216ac17d13d90956186800b027a04fc391860905620f8c3a4840f28724744351800104da50e409287230666171412a833d07d61c8c2e68833208656bc39486cd05aa05f4b00433d861a002c860834d0caa0282136c4bb06810956000817d13dd02561d6830d00164cec9a8800102fa2912000c30d0002002a034c42d18d5007e85a811e80030314008800102c6007c0638069023e04f404a811c83e340447ee900f20263e3c7f98e0308f2214208ec3f7018e1744a8b82f7220a095401c86e9069901a6008813f000200440638069012b01c42ef4069803e000400880c7023e172ca51816300d250e432a834d0c721afc2754069827a0042000c011027e0044063811f027a007c00080a1075e174417b83f70b9622141f185c500d21d2415a81f1282e0f5c12a836d017a14cc1a0804921aa4e1c312944904d901a6008801f000202841f180c7023e04f41d785d105ee0fdc37c943900d2025444282f70b96047464585352892171461a826d93b64dec56b411d8952129c2849255069e1b348a785d5106620d441e878d0ec61fa41a5826c81cb12a425385330b8251bc8a684d10ac1000600884f7075e172c00f94a3027a031c8e7811f000204dc19c8061027e0dd4a1c800701ca1a3433390fb130503969e78f210b9638d407285152a625124225852e80c30cf48d84001802213dc1d785cb003e528c09e93d5056a505c000813f00d1000627b801f0b964f5400883af05ee1d4ca51813d0296066409f85cb0ea650e48538d9b00c240a408e80011e5d14564ed8b0d234e2b5a27bc0110143031c05044eb8e160bdca69434b8e2e4df434d89d884db2b542168ad2803f004409e8011267604fc9ac8b7907de530c82982970c1224f415882ab055a0f8c3a486f9129a50e4a8286450c6a1a8c00f85c50022414c15d83ad0296172c1a583410a6616a47598f431dba3a54b10903504d90d2e0089053075a0d2c25dc509191601cc898434b8b52004409285c50ba60d2c418883307da206c821872727861b3428b834d166600e44bc434b89760d2c4f344bb8b8a4ddc1a58ae0891b009c5658027081a2acc53188e91579122e293913486db17ac2f68a8286d350e4351434b9a8200e46178f3701fd0cb6742896312fa3a1216ac44b0256216caac42b9a1e2435a106c47f200107c606382b5127d06660cc8f3506d106667d08ec91ac104762d48b3316522ddc48b8170822f00e4a1940fd9aaa3dcc6488fa0812f06b4a84409587aa194c12a40618b9611d4b1b848a802300447774029818e0aac8bc896480230044186800b018a172c299802325123b62008c5cb00c215c4186800b03e21d4c1fb801100521b9406382ab12c900a63a983f70556185408e40118b9607c43a980610ae20c3400582b90dca004401486eb22061042014c30d0016172c0f8806100221d4c15c86e503c60fdc186800b0ae20f8c06282970e42543c0a4896b22060f5c7688e2301fa0ad4159919f27a61d2474b8dbf10621be4014881b27861ea404a809713d90046186800b0b9607c43a982b90dca0fdc030857107c6543ca1680c5067200444b59105127e08341a58199056a0acc75191c70d1a3ba474b8ed11dce045c772804f0c1a11d443942b98b9607c43a983f700c215c4186800b023a0eec30a824d056a152c34c863c823b031c1fb896b023a543c0a4954f057104762e08301023a4cba15cd105276109561ea8305099e0ae20f8c0610ae20c3400581f1018e0aac12a41f1861a002c06294c303e109561f7893f1192543a0f8c0610ae238445bf81f0841b16f4375958d231507c603085711c22543c186800b018e0fbc2018ea31a5624fc4b582b50566467c7748e9713f236fc02580cf05a906663f78199069503962e5851d13be276a030c30d001603144a48061004e29045bc87fa80c301844a480e5061a002c1b6820d018e09542468c8b1dc6031c246814703aa179ca6180870cd617446af81f116390956186800b04aa1754419878d20860cb43ae84f7298612ea12ad60b0a2a29149948a3c841b0db407283ef12920c3400585cb018e14d42468255041a1d1c0a386b3056a493415887bd127e06d428484eb097513de47a8782891b53740ab848c84ab0c3400594c304a90cb639284f684ab0c3400585cb028e14d428484bb0ba2095420c832d1d31174615b90e703bd12ee2ea88332086) (q (ReplayFast.packedGroup 6 0x172438c45a1872a2cba2cec3ef10310f561ea86768b2b16b4447459182ee25022bbc93d0b4504762d2811c8adb0f6c4e3429d87b60a722b0c5d103b115562d795448a9705dc545452f83022e92293d28901c114761f889c88a2f094c04d4109821215da28ac30d0015008e0a580228a1b15c43b040c182fa030227bc17f18ee172c0f4898509e3026c34f80b307f21d643b584eb0186177c090844b049513ae93d9381027e04f42e144bb8a361dfca9d444d887e54f44d7810b01261134a0d862904951136a0d94db086314fc378439387264502217c42f2172097c6e6442f9e5a58ac7cb44258f2e059a1fbc6dd19b10f3e3438c9286d3242414e430f8b8a40aa14ec3fd2b7d07c61c983228373154c644411d8b8e203204dc11d013606e449e85cb0a660d04613817d1db1047608e81b901360d042e5853305e613f47c7411d879e04740f8829d088a182214ec13f023a06e42df81f1053a1d241f1830f00760ce4229813928710c3e04d81b90b9614cc1a08749027a50e484f944914323b6214ece270b3e150429f8339089a133a0f8c09b0372172c299811d0b7e07c4063812121fa159c14e937e83e3047404d81b90b9614cc1a085bf017a0004063812121fa15ac2b383e30dce1b8c2a084cf06721d1c3a49611213e0c3c03882f703e10c3e3a48747213e000408e856b2c22059c024939903e106e60dc8137027a24f409f811d013600042e583e305aa16741fb8609233e244c1878749081e0da21fbc53f0b3a049c225856b2366436ca6483f72a5906e609f81b8853b15043bd424ba99243620dcc24b053a00040dc83fb01360d94a4a424b853a00040dc83fb023a04f41b2943907ae4674125812112fe177a1fbc03526990f3e00083fb0b961d4c1b7429d83720a721abc13d27490a7689f87448373026c14e8007023a00042e5813d06ca5414a1c83570b7a51ec06485fb0c9606e43a34357826e172c304812708960b542b5859d0a7e05cc267868d0e8e1cb448994a5006a3c8429a429d823a026c00085cb05390b562de859f0966099214ec7450e9204f409b829d01924a5418581b8853b1d143a485bd0c121ad43598127089605cc54c941b0ada1cd429a906084b324d450241b98966464404791c3122502ae7dd825d1ef1026e04d813d027e318c04d80c5001604fc17d80ab06fa06e42008259127a337c1f2871f26ca21bc40387c70fa60d5c11e829d16fa325c5c34259972a32340bf93e3196902ae062800b023a026c06185df00d6048409f81370156112c024819b06fa06e412c893d07ca337c36c88d326c909665ca840105f609642c885c713660b5463e4259879e32320dcc09b027e03145f6409b823a031404d800b027a09641fb81b9127a10bc2d485f10b8a4b3463541b996d6171462183ff03710fde12c80c5027a2eea12cc0c50016109412c893d07ee0cf45ce4259880217141fb825916e91096062800b084a24f419e8bf4885f030c2ef806b024204fc1f180c5027a584c79083b104ed10965e385c507fa09661bb817f124d026e2e280c30bbe01ac08e8121018a002c09b80010b9602ac225804904b21c8c2d3892f013603ec28492cc84b3047409e81370b8a031406181210bbe01ac22580ab0092066c12c8bbb084a310c49e8c6a884b2dac1e7c3ff02fe16a42de82bf14fa1ff4340850906410966062800b067a047406281370016030c2ef812104b20f3c5ba893d17390f3e062800b079e0fde20082fb0b8a0df437f842b06b6165485b43cf823a031409b800b0186177c0908259178e24f45fa42598b8a16a40bf82590fce20146e2842486db4c643ef434ba5b61f3a16ac7e104b305fc48241b9857e1e9208ec13f023a06e41b68a3d172217149bd411d827e06e408e800105aa0d2c1b685c528ce20cc3c690432ada096449e91f5085d0db6442893d06650d2e16a81b9023a0004201888528ce20cc3c6956d0b410b5608e81b91482519c419878d000255b45024259800227ec9bd8b54837304fc0dc825906da334212cc1b9027e33440dc80c5001604fc09e811d012a0314005813d17ce0ffc2e28c5f06ee249a0dcc0c5001604fc09e811d2ada56ac3c687e11066519c0dc8259127a0d2c66391b709e10966062800b2ada1e343f0813d027e20cca338c8d037324145db916716cd04760dc825905aa047405e85cb02fa05fc5188dc3143e029449e85330d4e58847024259827e04f40dc811d0b5205f40bf8a410976171450d83f7143906e608e85a9018a04f409f800b04b205fc1e7843118b62e346418be3080224f411e81b919a510c600583cf027a321c49e84eb0b8a10c419e8c548863143421844eb8b8a330c6308be90a1a0bec200837d0dfe1734afa835a879f04f46398cab189624f419e8cb084b30314005813f027a04742d4817f09d613c4646893d04b20f3c6168b8684b32e5c63280a505f60df412c44f1827a31d4626893d05f632dc1be931289d70314005811b027a171429c88eb09d60fdc278893d00c23162278c061187d13ae005811b0a7223ac09e84eb127a018462944eb8016018461e43f78a1a12bc2e68831100e206c28194d127850476000811d02fa05fc09e813f14820fdc5018a1f142224f419e8a3e87ef04740be817f027e290409e800107ee12ee49e85390976046c475806118d512ee0008a0487ef) (ReplayFast.packedGroup 6 0x59600784f0825b026c0078aa2805f00bc14b809b0b52003c1f285cb29461be413281650196008c00a86d926ca0e3c5678b2b10ea21e41e387c10ec61d9c19187150c0604b20b2c2650b96003ca51809b0b520c34671816501360c3430e86d9071e59044458885091a3af4085853d0b7a23320b2c16514b50996017800f013616a45528a69071e469c06289d0802b56ac54e8a9b0c3a005454f8ff5152d0596a6589c2805f026c007802f0046009c136402f801e0f9404d8165030e0d7c1f9871f01364d94437887b0fd200bc1328a5a805f10b40178b2a87e7003c1f98acf07fe051c27543f3828e2a7a1afc165030e026c2d4800f154a29a42938a7b15960ffc8b382bf0fce2b0447c88050c9e042ca6e8aae82cb026c2d4830d001e0594a3d826d028e4a9c1db88a7111509b604d85a902ca1874442426594da14445444165954a2744534885d14f5003e00780c5001e099405d826d02ca10a44cd94a92a1e0ce2136c74d04d905960b2835f02fa28121afc00f02ca099405d83330b8a09641f882db0b52174c4199093187509b61f89145048a0b6ca69874517723e7a132c165030600040b28a0483070004614937916c10596007830d1ede031c0b283f10176446c8a2889b07c604241b281050e421d2494883391caa585486986b3276e060c3508fa8830709b42e58265016a240ca37835f0a6a54c464d901482cb05940bc816502fa14ea0b2c00f1ede0fcc0b281830a590fce1f98949001e0c3430e82db048a534c1f88ad1027a434c59f81df19de3a621f9c16507e6026c36c869287e7026c5349379158105960078f6f02ca2d7c5224165801e14ec1f8914512920c3428b813d07e60d940b2453b8136273a28ec1d106110fce30e8a16801f002c28e874d07e60c344bd800f0e8a008c325935126c60dbc1b58365017643ec5d391d72ba11476005851d02f22d7c28e852d8eda33320c1c18316bd147628e852d0a76030c0c382e90046002c18683f114f22b44564871f07da4d940a3821d215e21bc54a87db0476132a29dc51d01760ccc296800b15a2273c0be861c8a5b002c186851d07e204742a245178a2e26fa28ec09b14f214ec296800b01360fb438f8a67047a05f44e781871592051c54a851d210514ee296800b0136299c4c395ab156e2b14a6589cf030e2b2455f8ff5002a2ab2296c09b15a1149e2a98ac68a3b132c43745178c3a274228ac3b90845144611e84ca89ef40cc4d744558a76110e1bc8944881b20b456243cb9bfa0a460b48e62831f173c089908c830f061c0c782910ae2008c08e8aa307c60f2c19e8a948797030c55f81430be600545568397048d063e06282910806169c39185c50046047455f909d14f256ac0c78ac50a22153c5564291823a2b440b7c023001e0474551816f0b520f6c08e841b018a29e20b7c11d0046003c84e4023818a002c01184f708a9008e0628443004604740058aa3023a009c0118ac9023a008c1ed816f0b521714148869107fe149c896416f823a008c551816f05ce0aec08e85a9004e008c564811d00225084422957c82df04740118aa307b604742d480270046103429385d310661e340b8816f2ada024c085851507962b2228ac02314f2063e2e983ff031e2b421e5c11d004e008c20685270ba620f43f48833100220c428a83cb14dd14561ed841a87970fe4013840d14e229ccac884af0b7e0f2c3ec86b11cf913ae53a861d14f5110e275844309ef0ba408e8027004615dc07580f3156e008c29386a715a2299caed958889e305fc55244eb818a002c2218455a6c604742d480270046103429392cd15a1110e08e802321390e4e0bf8a6c823b031408e418f87ca20ccad3883c823b061c04d818f023a0ba41f890d326c6147403c813f018609dc2ef83e3094e02bc2218454823b0474186818f013604fc09e80c30bbe0f8c057834b0726154c668439382fe323208ec11d01360b9c2b883e5061a063c03c85a9027a219406180eb01e6177c1f18277076a0d2c89884a5250a41541c9817f22c20c3a1c9cb0500c22c4a08ec5c50ae20f94186818f00f216a404d813d0186177c1f180af01f614242e68833102a32b408e834b0726321c20dc3ff061d0e4e0bf8c86869704841c9411d8b8a16a42e68833102a32b43c6809b015e0c340c7811d2a7a042c1c98bc306962ed21c9c079088a584c790804904460ed208ec18f00f205fc27b8bc117862e845d6811d0cb23c82121c3b502cd063e062818f0136090c174851d26c6061c09f8c45193a0cf46504243830e090c0c7813d18da0f942d48baf061e04fc64e4243831e05fc63641e9981a10b4601418f818a07a40c3809b05d24d8c28e84eb0a2a0f9404d82e907e2106c1ba93630a3a145c27882fb080214b438f86d92106218c194886f10ea1bec37e8119031e1f4c3e0876304864d0438e83931082184c2f4452d827e337a28ac09b05d2434c9b1851d09e20cf459f865b107513c6635801518ad13ae275813f17d913ae5fa833d177507a628a81e90136172c09f85e7027a030c09b85df032e01ac275960d0a5a3d0c07d82e704ed13ae06185df00d624bc3b584eb0896588a0f4c1e902fe026c2e5892f0bce13c406181370bbe45ac296819700d603ec173866b289104d6ac8905726c9047637f813502390d2e37f834b105d0c862de83208b47))) (q (ReplayFast.packedGroup 6 0x14c460681131a1a31b220dc08901d252b2073c1772246039a1f9c2d92b8607441228c09011256dc8be94ad0d7606a41f3d2190c4208ca1e5c245272627121c9c2e710c10d7e0988c0f0d56397a1a5c70529c90d069db84992afd0cf63109218865b0f7c9068f7e861f027404f8ad8860f3a742708db685c300040bd8c4085330004856426d80022cea12fc2bb1be2097412f8dca84cb03140008185125d096600080c1030a2612060c0c104a604f40628249026e096498683fa84b30f5c5b4832c84a34c3461d424f80f219aa060c24f03ae030466f871f071e0f6c841886f10f61f1c3f4813d018a318c4b78bed05f6132c14c829c8183030412781d7027a2e7463580610dfe33341f18137018622fc66c882f032e1f3c1a588230b463282060c24f03ae26148418875102e32b43e0886f0f8e16d436c813d22c224e415d80c1262e317a060c0c5027a16dc379873d10ca04dc06188bf01e204840b383b50182066c0d4856d16d5030611980c10d1a46ea127c1d7187630dc09e83e3026e030c45f8b61180630a4233819718620d2c0908c1508b20f2c76841d780024c340c241d58e82093c39541b99c721b344218fc7204d06be31881af201e12147f341af8912550205dc001017503466ab8f7901a237720c3c187166a1b6457e41878dae1b7458141839f3203646cc417f8e263dea0bec67913ed036e00080da82df0004485413980022e6209ac00119c1008e3a98022825b252c14e411d800230e2060c1670ad60ed484d82328177036c52140698002319a017c0011485009e0008bf08047000406d8a20802b00046474011848a0fd483490670515003e12283f112060f5c05a83070671002e1ed88a28003000400a800b018a003c0bf80228003003c2e5802f004e0004a54801107ea091408e80bb00d204b40178027000252a40088069001e04744a4813527a620c4419883d0f1a20043f48139085a288c63f8c770b52027c0609335281a321a09cca15035e310a096d43b025904d612294a90b821a7c60b82e0825b1d4ca518b3d0e8d026e1fa81a727ce36d446e406987ea0e8c85a801f0aae490a013c027018a00ba013c069002a2814013809b16c22a1c16682591239009e00a89490b8a009c61d85a704b2174c41e87e9001e07a40178015129217140138c3b0b4e281425d8c1f00d209642e98833208617e434093a10f1a4f24049883d0fd2003c2e593d505621d4c147898909c606ac58040e7940e3c346104027805e031400a802703062812013c0270b8200bc0348015001e252450293d3107a1fa40f484e3025a0b64580402780d200540078027110a171460f8a050b4a146c2e988330f1a3c32034c015001e3032017c00b002b0054007802f023a36c2017c01502fe003c00a802382fa288a00ac01500d200bc011813501ce15cc9f04135804604740b78ac901cf14f495381d7096212cc39581d50e9247a4aef864d02e500be007802f02960c348178885028e3932017c069002a0c3400785cb005e0e3c09a8187013605b41df87e50efa273c09c8885028e4a9c1db960b096212cc7598e9d01ce075429a82f700a241e458d41878ed61b344a4869f071e0f6c2d4830f28420f1c419883d0f1a1efc3f48323077e066c15d828f012654aa09ac02f071e003c0138885026a026c2d49421107a1fa40b683be826b00bc00a80690b7e04d41a0838f061a561c2ea82bb058e20cc41e878d0fd224140c3812d035f3c3462841879e1a2f5a09ac01500d2003c0138885005e0e3c1ed85a92842106c1878833107a0ff43c688010fd20efc15d89f50b7e0d042d48e7d07f20c348a2812d141e2834084953d135e042c0498461138904b612294d307f217fc8868186805f01a400a800f026a00bc096800f151e1a7c00785cb0baa20cc3c68aa30b5254f44d7810b0126244c259824b0896177a09ac00f005e31c42ea88330f1a04d20c3c9b50e7e1aec0d7406980d2154c9f085c7198105e651e82cd172101a6034811d030d01a60dc85c5206e01a41c78833107a1e343df87e902f20efa0dcc9490136061e2a98ac482f30aec0348179013610320bcd591078e0e3c1ed801502f21a7c3b586cd0646066c14780930b5254aa0bcc1790aa63c3465741798aa628f2034c00f00d105b64e782cd14cd05963ea848a8273171404d86a8826b236463b4027804e02ec04d412d81362a8a034c553190d00be0078a22802b00540bc800f02d900560968015001e36c200ac13900d204b400a8187005e008c05983e70b4e003c2e586d926ca04d41c7890110ea21ec1e387c10fd20c8c1df819b05760a3c3a9869d0d2e1ef44c48a90802b008c0078014827301a4017861d129104b6007811d005e02ec0348885025a003c08e813d02fe0cf49d5412d801e047401780bb110a1874034c02f15a201a40bf8069001e04740be8a2480d316a40b2812d071e003c08e80bb110a508441e87e9077e0aec2e594a30df220d43b1871b0cb20f6c18783fd037210cc03493d5167e04e435982b70c020ea483241b9827a285a0b2c5a9001e047405d8885025a0f6c20d8bf4825b003c2d4811d01762214007811d144a5084419878d1062206c40385c5061a06e446c8c79089a31bc1288c80805f026c017816504ca04b4062809b001e4d941c7887b0fd20e4c78a8a6684cb00bc007809b278d) (q (ReplayFast.packedGroup 6 0x490a08dc2e3023506d61f4933f04d102de17180b70237106405d40b785b602dc9a391af25464aac92892bd01aa036c20b81b504da04e408e809d03e6046c1438c4f2ac213320f9cdab1b4e082c67841b585b602dc92892a3268e09b4156869481ab0b8c01740b785c600bc25884bd07de0b6c17180d5289e09b415582ad05620a14a1d8781007206d405b868d065e0a546ed8cff03e637ba14ac2ad052a082c0fb8dd6852b0a1401c829519f10cbe142803905560cbc04580cd06620a540b48d0a866305a468a429583ea0aac156828507ae00e419887131aa50a16155952506710356266826d017a0a1429980d51f76195491285eb20360a540fa8f64897b0b6c340819b05c60aec2588139005e04d404e8ef9275912c61f793548867387c69186b92a050c8616f8321004d10a63a680da87e717ac56e4321a24e0b7c05f8bf505be0bac4fa82e516a21d3c665811d252a1b64a40817527d229e2184cb510d0e2f5a170c21b0c9103560658533050a035476e80cd1c0903566978d0101aa3632142c33d0a1e0b62128c237050a09442144285827a0054275838309620b84045425186120e3c1f99609011508de1cd801483d30bd40c2875283a302bca1740f981f2225208ec11d001e09420c7c14b29e5003e0e88a870e4604740f48c0d001e30c435581310dae04543a78e78801f0fb40e88a87001e307c0c78a0502ea261c2738b610f1e1e1c11b8641160108de08e82e525c1003e08e85b503a22a1c1428c37046e050c0078375073a2c04219881d0f1a410c9d68681064228140ba937321a22d82219c11d237a305421985a31851003e08e91bd182a0744543800f0f0e063c50281752a5d10ce08e86f92829003e08e8237028646f460a85b5050a30dc0e88a8710ea1e3c9d68681064228140ba937300b62d840078279185211b44d54237823a16dc0e88a87050a30dc6018ab9029251b437f83890a824d2c366964709a24d220f4c5b507da07445438285186e1c8c201817707364ca4618843318060edc0f483fd11421bfc3ef87e32972422436695e3168223943e3878701261a0408581c10cb23ac40ad82f900a207dc5808237046a26340df9559116d10ce0e88a8702ee4ca46188285186e0e6c2da811d1266050caf1810d08661f7c3f087e3100e1e3482187872a564eb482886810d9e145c5028c290b920c8460f94ff097a117c27f43218a520c8228bc39b02ee0474786952f183e46f460a443383a22a1c0a18177265230c41cd85b507da1c8c08e840b077e0ffc15d8ba9018a0ce450291a708662d845808023035246f46598c150f0a54ba142c11d050a145c2a4828503a22a1c3918131022a1aac36b8e78850b0744543811d0e9e30341f0828518624adc43c87671efd0a1608e874f181a051c60183fd03a20edc29e85b70b3e2a1c1cd81450122007483d8017008a3ce4366817712d9074629081d10a3e30320e8c28503a230c409f8c370a72047428d8a050b5a1c7c2ee85b9183e1d1c3568c290b9212bc94b959c8a4304fc61b451f83a230c409e8467180507460e8811c8a37047428d8c3103a30744952451b8a36303409e8c03027e119c61b451d827e096228dc11d018a262a28bd2a5186100060008ae4832300040c8418580020612070c00101c11446000949e89e3000463444cd80021332275c0011801022e000808a89c300043e244bb80024312259c001218512c60008a12891b0004290448b800226a2230c0010a4511360008cda8853000455043f380022a121e5c00115990ea6000851e867b000466443098002273216cc00119710a1e0008cd48443000464f41d183a20882142c0010e9e30e2110c001187208843a78c0c84432814142813f04410a160008c39027a300c1fe85b70bb614944d88c1e84432de4502817b027a300c60a8c2908b21bfc76880071dd907460008c390b6e176c09f81b704b230320c7c001187206dc37940e7a38250e484f900080eb39a471f81eb1c61008eae1802305b207440738289035201d41ec40e785b2008cae183090046570c16c83cb01ce07440c78287046608c41d480c50101063e01195c305b2074414781ab050a0b64011828f21fe570c0c7833d01ce0fcc07d95c305b2008c14781ab04410fce040921b1a4e22445848a2681cf0cf4ae1818f00460b64122907f03520a3c0e892190c4218ac314921b052e039a1f3c4c11bfd039e119806d006e01c40f180e707ce3d0c7948e071dc10f9e00080e10226281460a8519183d0f661f3828e867b031429843098c8643bc331418f8046570c16c818f21de0cf414782230a39063e0c781a90513031c2f9422183a20884184428587520c220c7c0232b860b641e583f1018a00040e88231075203840ba914281cf369470e8e1b1c4238547124023818a000412995c307e60fc41fa8289050a0b640e8841b046608bc01183a901c20dd432c83d90126039c0bb835f031e0d2460f435f96be28120c7c1772b861ab41a48147109230a2073c17703c6094c07387910f1e1e3440187870ec61f8420583c7197a30ec52285b30b42044c9208ccd2a0212bc287922f0991008e011917d007a01041d4841b1c4e074421483530d66133c18e818f0b6e54420c7c18f181e1aac1af8e411cea346c71b8e770c2e18fc3fb4429800245f401e80410752038420d86612436) (ReplayFast.packedGroup 6 0x2f442a840c185b2046c29580c082370b6408d86f3195d030616c80c1023632bc05180e10a7a16dc0a09221018a03cc0f0859f17ae05dc71392228283486c82490f28237028c08d80e0818332d405180e100a605dc65a82d9033a329c1f195551929028e0a08c77018204f409f8cb50146014a0a0c2d903e64dac08e40c1818232d416c81f3023a31dc09e8c51014632bc23387091979030600182d918ee05ec0a08c5101460ff41c18caf221e03020f9c13f04d6100c1868259061a09ac0f9817b000509ae09f8c7704d604f4628426b996a0184657882705b107ce08e8403027a31440518a2b195d056e201851c81834c3465e40a398ee3144051811d018205ec28e800281830ff456784b302b5028e62882d901464a946538c7707be0e0caa887e10f1a07cc001812905b216dc1fe80c1192a176ca3c8b25059e12cc1a0896d21124f249fd8ea30d9a1a040498b81242e504433641f385b2329c0ad80c1033a32520add2a505b103061c183df2aa21f7c3f0881b09660b642db85b50f62165c29b8cb50dfe172495a40a398a231dc1c182d90b6e05ec2ed8003018a14ac09f8c9508da329c65a84590dfe3ed480483af23d607843358b25114a07ca029c0a302b6100c2b880c104d603148a983e3026e030c08f805305024c8c1974281827a21942ec8167075e09dc2548bcd163a0f7c62294df06fd09ae05180c502b604f42018571018211d48a9886503e64c8c09b80c3117e0aec1978053231a176413b81af250e03ea0adc0a3019603141358ac517ce0e6c1ef817707fe4c346608cd90b922b3c4b695e32112102c08e86cd0daa042c08887df0fc61f1c40d878702b60bf462f86ff06ba162447285a3050215ea17ec43926465772135c11b01cf4c8c07040a38806061414383df026a4adc36b8875102e26142aa83ca805f061409a4003805e000c9868a44813315d42c28426800700bc00192a50132047436c83c114460e3c0018723147a1aac2d693cb1fa221d43e088170146273c1db8b3707d1028e08e8a23027a24a450a409980060f0451183e1013228f49e5887b0fd2028c4e7813d142a0e0caa884670849028e1e08a2307c20e6ca5a92c281334a9401740038782288c1af8a150706039c519826b023a0d9452086ff0b62000c36695cc80070f04511835f142a0ff41c183e10e46039c519826b023a0d9452086ff08ce28f4017800302ee273c09b81290146102415d86f30a1215ac21a8099098e12bc51c40998d02588404c9498814716c41e08a2307fa1c8c3ef87e10f8e410c1ad94e9275a11a417c86cd0d020fd41eb856b01334dd44c040038b620f04511838307fa0f84aa888a1130e267484487df0daa1b3c4f780a301321a0c3e3835d06b60be417e9069000627d21b2c3c114460e0c1fe83e1005e0e4caa8910f0fc2165c51e426b946616c41e08a23005e0d943f58a3d10de16dc3e39317105e290437c853d115a167a073c3c114460d7c50a838301ce047436c84b114821bfc13585852b9912c61e08723005e0d7c50a80e7023a0d9451e91bd0bce28b436c85b914460e0c09f853d0de6167c8479221076e13446b18f091f890d961e08a2308ce27741b28a4081cf0f04511835f142a0e0c1fe80e7147a119c887842587262902073c3c114460d7c50a8383005e46f45168a3901ce273c0bb854b0fbe1f8440d859714821bfc2d140e7a37a179c09f86f314821bfc22c850d01ce3ed41d786c086bf0f04511813d139e0e6c1af86cd0db21b5c08e8a3d02ee578c085843913de261c5198147084910e68ad935d13711096520802f237a28e41f1955514590d7e09e89cf0782288c1cd817720a24d2c1af896d10f61be41ff87e913ea0efc47d906d108d0f06017874f07810fa60a38a4087830f0408e86d907d2273c1ca81130b6a10949858a14884b0f0408e86d907d2273c089802f282a0dac20f83f113de1ee44608a3287d30fa41e0811c87d300bc09e8a15027e2904030882714790f0e3a79132878300bca0a86f90e9e1d1c356936b139e0fbcaaf92c50172332c4fa82bb142a27940e1903f07850e4e017839314461d3c1f78747282a4b14665864b2abe051433982f0872705dc1b2c13f139d0abe061821d01520aba0eec1dd06ca120423d8ff086cb40342438fd8866303148a942438b32176a0f9d323018604dc029813f0bce031419881f304b2047c0b383af0cd60bbc1214331818604dc02980c50bbe04f4432813f0bce1bcc12c80f3231a19ac121cd5b1f1612047ca41f3826e065c0618053018a177c09f85e7027a454c0f9832f0bb254c41c98045062a090a197c137065e10e43a4432f881e4d3c95c43218cd63f0a16dcdcf0a290abe17483f104e245c41474295a882411a134d127239650520f9c66b0d1a198c17390ee823705dc1ef942a81ab4b0c1e0885e816f03a4212401f8642009c16d80d503e609a409c801f052a046c05b82db079613c408e82af027a01a2157c379013a372c30480350849007e14a80db082e046c05b82db0796007c34084cd027e04f43048125055e0aac158834d28761d243db943920aa1bbc01a803b0495007e05b811b01b6105c14a83cb003e0b6c304813f024a0abc158834d0e9243ec3db83f30de90a5606d841705560ac41eb874906ca05d40454269864209b20f9c42901ab0354013401f803e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c0ac871d04060c9a173c74d001d098604e8260846f08dc170c13d079508de1b182370006036c20187530302022c08e83db022616443c287870f1a1f8c0b589eb013a009c7d78138846f0614201836b294505960078753046e3afc1b58744801f04d4170800f07de022c7088301073e000c01682eb018a04e4136859d073a3adc2889329130e0a1c04c80eb02c90b865af813485bb1b5c9a542a3895e143c26440638dae1bfc66784012586417442f4051a89201440318d80853b0ec49cd428b847247ec1174283a1e243ca13fc6d907ed09ee1e992c4816f02dc05341f184da13c40f8425f84be4162139c09915be1a1c59f426f805a0bba123c3fd053a0ddc17d94b90fbe162c3e9420d9e720114822420b822604720fbcdfd200613147ea41e9845a0b847a541e187be05ec84388a282830fd40a0828e83bb0fd40168271036205061a3828a825f377c0b48e4281ff01bc12340f5805a422a073d0e324961d22059cea51c8e05a46f240a780f214ac07d406388fa364a028c4890419011e18e8372805b00b40c882e705ba0ba4061814104da03bc0f4874728ee492c8b188d0805b03cc17482dd05ce02cc0738047005a014435680ef0e92078423980630cd656cc0538b1c80c71d2423980ef0945014635680f301de1d2423984a306b619acad9402d808e0b9c16e805128ee458c016852b04dd00b607982e901ce00b41ad82e700a20b74a3b9163008e03bc2f395b280a30144016804701ce0ba4031835b01de179c0ee406380a2011c29580ef0e9211cc2524051805a011c07380b305ce0ba4028812f1f62418c1dd405185ce19ac295901305ce19ac0ce8475005a039c05982dd05d203bc3a4864923ca0d7a016c04705ce0b74016805101ea018c77480b305ce0b74174947722c607da07ac47501ea3b2c1418ec681eb11d4242847701ea51dc07f91bf1a5903fe42b921b1da503d67788d3108de3b52031c02d1dd20b9c16e8509163a011ca3b916304dd014601680511dd2120c1738063163a142432c848300c603d416e9477260603fc90c809912aa12fc13e8d2f04063a1a07fc2e7249603fa07ac2dd28ee4c0c02382e701ea412c13d8b1d013203fe02380b305ce0ba4931827304fe0bf407f406385ba51dc32c85092606011c0ce820b054603d413d84a1008e039c17382dd05d20aec9d480628547011c255426f81de12aa105c65901660b9c17481f7a49603bc053ce7b069e3bea028c02d008e3b2c02880ef1a49018e93182a280a314240318659008e01442554063808e0b9c16e80a701de34940318b1c814f11f490d8ec0805b011c0168ec480c7080c10581f71d023abc1378e90805b011c17382dd06ca51dc079930300c611d401691631db5018e16e947705ce018c8df8eda80c700b423c921b1d9d00b616e947705ce094c06580eb1b7a492c0168e9504f64ef43f887f50ef21ddc053800501de34a40fb806284f712e490c889084df09bc13d8361260d0d960798ede825f053c0a98e5d1af6040401b91f1033a04ba1afc0cb06be05340a98e531ea604040978131015e06c46f98f1f098233921afc2531aa235bc0a78d19020204bc09880af0362340c69f84c128c10d6e0bb8c6c869f09bc17e4341873637a218ac39b073a2c5a023c0f3062a4c8c02380b305ce0ba406183bb077a17cc1fa8301008a52f41a784b70c5e4c0c31e94750abe45ca18ac0b301ce03bc18a432fa8ee164a18ac6f30ac6005a023c633008e461217ec3bb13720ef216cc38b235a29fa073c0b301cd0a8e5878b5d16410a0623b83e7204107469948c928283419c4c640b3828202cc07782e705ba14ac09f813d04ee0f8c25440b3816603bc17382e902824c8c04c81d118da321c58b84370cd645647f392772242113c9e781670bd60d9c9e2426b80a633420e8c0b304d603bc0a09323062a04fc173846d0cd654c40e8426b85d214720e8c053193905061748264816702cc0948141032102ce05988c301de11140e8819d032102ce0eb8141032203bc17382dd05d2059c1d1866b0ea614440ec8ef31ce602cc8f588d104d902ce05981691c25050607986f28237166c2ed40b9802a1d2c64940a382ea2d7a04cc0c118ee028c07082d9097602e408e809902ea4b9400140b9818231dc16c94150df212ec3a386ad07de332c6e780b92abe107c59282bb18a22f5c1ba82a28133030463b82d9017e32f425d80a301c2251c3c787c10132314448686df1bf102660608c7705b2505437c80a301c20f0c65a8395013103060a08cbd0236028c07080c10006060416c84b3226631449528caf145607ca0a0c11b01460384060800303020b649948caf0b2e1f84af0814718a1046e65a80a301c20304001818105b20e6c0a0874502361be465787a1105a32f40f9c7090239050605180e105b20e6c1ef80c100060604259874b069216d408e91a7170205043a486f926961b340f98c512a0a50e41fe95f90d4252e43f195e301261e1c08594370c822c920f9c3df014603840608003030241b421c8bd70216579445141418e82028c070839b196a030400184b30b6a469c5c08349023a0604af1810b1dda1bfc628843920da1b345eb83ff12d9046e65a80a301c20e6c06080030302100c3a387450c961be404c811d227232f42da95e32696469c08586cd170210e41fa894d26ba) (ReplayFast.packedGroup 6 0xd407891ef0442179c2888f051eb6264449d80b31bb6096c14040af8176003c034811d0012000c0038001079647e413680c5004e070c43280c1029a05a46a28cf5057a02bc09c40c1801e01a40e18e3b1a120af40fd8139036238b205dc00f023a002400180c510ca00dc8fc826d07de00bc19d833f0656064c08b812b0cd21b5c143403780020f2c0078069023a002400191f904da0e141f79339004e07640e18f4c800f0474003803681171d1c3a286ad0df226f4150400780020f2c007806907120024001800f00d2001c22680c523f205140ec802704da22fc0e18e8f06863a3415e8139055e06c49dc914e800f00041e5800f00d21bfc2b88009000600bc245833d1dda47e41f695fd2696578c00380c504da076414386cd0d9e042c0868027082206940e180990f923a4c3c6904308bd00de08e80090006061400083cb001e01a400a838129de047401b844d0012000c017801507c2003c034800107960e041fe81850b6a022c3a9921d2bf242244b694b9050e1f8434086cd012614f43c6895d251e133408585bd2ab21124487408b801e00041dd4037823a00240018185005e00541f0800f00d200041e5857107020ff42da95fd050e1d4c1dd908912da52e4af186810d9a024c9ea8745021650dc325870b099a14fc2de8310801300040b2808a800300240008003006e047404583ad053100de0008003027e11340078069006e00541b68202806f02ec01b8134817704fc226800f00d21bfc00083e505f6000c00483750e461b64841816f10de21d41d887c70f821d8c13683230e2a07ac1ae4037806e00060628027017604740178185210621bc3e38985017604740008009001e01a41d8826d299e110a05dc009075a0992000c0c5004e1ab4004800f00d202ec37c8741018204741d783ad04da00040e1826f03b503060c2800901820ec44c240c1861a0644004800f00d209b41da8455230204e205dc745004e02ec01781850012003c0348753075a0ec408e826d0db2070c09f844d28ee4a5437f86f11ee902ee007801f818a2192004c01f00120994001401f801e01a407a801f0012000c175826d032200b409c823d08020fbc171802f07d61c7c09f8249089a0f5c37f82f90ea9002607a800f00d2002409a816f003e0a5c05d809926c204e4172826d070e070c09f81d9089a1bfc04f96171bae50e413e841b276e415205dc0bb01ea00240b7801f027208f409a83eb01b6003c0348401052e105c38f82bb04920f5c09b85b5013a0be494d87d30d5a1eac437874904c61c9c8fa8b6903361b34a738286817700240b780f5003e0a5c09a800f00d20b94136838703860fb42da813f03b2113437f83371eaa0b744379439050e420c39393b7023a1b347a794590a21002606d80cb01ea0aec00780690e9a03fc00a8251023a02ec1fe83bf07b61f7cadd8a2b01820a1c0f8800902720fe43b586cd06d23bf4085819b021e024c9f9824b1b5e0a4c21f80270476088429a84cb067a144c676410f81ea0aec06d874d002a003c03480ff023a032c05d825107fa56ec060800902721dac3668efd07b60da408c81f114560a1c1df87e10f1a1f7c17d8171048e161c75c8015018204e43b586e30d9a0fe47998723001e01a424586710bc61864429884f0ebe452c0f182f527421b0c0b9844d0c6a1bfc35e8828801307c4007806901b6032c3a680ff0176047400a825107fa56ec07a82bb077e1f843c687df0f8e0f6c17d872309160274123816b048208fc08c810f1d72095c77e86db0da61a2442680090eae1bf40e4835883e3003c03480db01961d3407f80bb023a28ac143801504a20ff4add80c101ea0aec1df87e10f5a1e341ed87230d021cb439a84e1013a091c0b582670476042c18f941b1bea13a41eb81092c8d03d607a81f1019605bc07f801504a2047405d800f00d20ff4add80c10b82003c03489050fc20f6c17d872307fa3a7467382cd0272138415341f181ea000c0c281f1002a003c0348753297507c60f8811d01ea003c06288650002030c8c685de83e303d400a830d0a3903d600780692c7204d41f682e9000603d4829811d05f6420c36c837d065221d408587c1053a07c2174c0cb01b60ba409f8b7885d3003c03486ff2c7204d481d811d05c31b641be934a8407003c03480150532022c482811c81ff0a64045400f801e03fc001813d02c903fe10182e1027a0f2c07f91f90b3a09b41ce8143117e039c78c40ff828e113410182e1027a0f2c19e80f5027200bc08e86d902260e543dc83e30132050c45f80ff21620882170c015001e05dc170416582ea0f2a05dc299000500de2148002801f04f41e58037001e1d340c280ba806f04f41e582e7004e059408e801507fe00dc9d9802e806f000c09e803684c30f6c13042e7827a00dc11bc0c5000500de01b83ca82cb0b840458003030a059201bc14b040605d4045811d022600dc01e808b12ed00f61ca811c806f00dc11b817501160474101839500b608840ba808b023a044c1f295fd050e111470f8043007a3abc73f8db7013a48ba01bc175011604741ca817501160474089814b0406387c69180370ded08de0ba808b023a044c065814b0406078c1c880590865080e1ba8237002a0e7c1d383a5023a0f2c13682030006036c0ba82e68407044c1f2802f0db2420c43a87870f82)) (q (ReplayFast.packedGroup 6 0x40541318fec854b16dc98442a1a646000214fcb170323064400141eb8d4e37546e48de71bca07ac13941e59f1a3d7c0f28f26853b11d4246429988ea118214ac47508c90a4e23a8462850f11d41d44037890e00da02ec05d006d015e02b80368503146401b427f8a1600da13ec485006d09c6241803684df120401b426d88fe00da135c47d006d099e23d803684cb11e401b426388ee00da130c45d006d096e22d803684b3196c01b40db82ee036a12bd287052909460a589248493100c12c424787a20f5200fc13d003d09062bf8aa8847f1c24000423b8122264a11bc38d07022bda110c38b05b2292a101c24329b507ce282858f0a0107c6177802d05e9078608e95ef16e9076e29e813b05a90766838924e839316e4147960509e5071625380510a4a48fa02dc05b006d06be26a92a6834b43fca9194e70ab21bb4229907b209d066e2dc800082db05b455141358f2e005a068c0d1026a4b9a0c8c2cf058a2f1a036c06d003906160b3801701c105ce9678171806e198c235953082df06bc255803682d709ac64341658b7600020acc459006d04e6089811516b504d606e80cf1bd504ae8c5801c8233543c0404117822e0e741cc83871511045e1a0940080bf017c01b40518952014401b4111894a56cc01b410faa6200da086c437006d04262bd858d0af103fe29c88f681eb14e425785c90ee500de01b80f518d902fe05f800081eb00042f2874f0bc206dc29840d5a54a0002059c09f267901a6016827080c71d3c00040618a7a480201bc0d5194203d41ff80630ae20354059803700c2000420184d7289a01a48834063806e2f340598403110a0ffc06a80b3006e018420184d7145a018c65085b5281e46948b2931103c21f7c3f08b7b0d9a1a04085878d08724f246228093286e0cdc58e40d581aa02cc01b80610002100c3a5841d01ea0ffc26b8a2d16f603fc3f093d9071e07ca07fc0d500021d2c20e8b7b0f1a018413093d7023a44e464c40d58166035400140f5806e2f3206ac0d5188a00dc03080991e1a1e443c6879510061f8443d80f512222f3c5e5908309c62e8c573808b28162d1207ac001032a02cc01b80610002100c384811d09ae2f345bd838f123503561ef806107fa0e0c06a838307fa00dcadd8bc881ab0b1c20387e10f1a3c3404c40b3816603069868000816702cc060803700c232845e68b7b0c1e026400085290de502ce06a80b31941036e1cd832c816702cc030944d1931035601b83ff1799030601680b300c23a8a059c2bb006e00045e682bf05862dec58e819507be00dc5e683ff00c23284031808b034e296462240afa606000201bc0af006e094c062887107ba01840018ca1013a2cac2da93fb290204748d291a70f221b3436b83c906ea0e6c3d78c9904c6321455640af800200dc12980c510e20184057406380c232845678c14806f0314001829716f602cc03180b3188a0ff41c195bb006d02ee1229069060a392a01bc061085a1f8482187df0f8e0ff40008195048a328408e8099275a47d48348681006e0be460b8eb10c122ab2059c0c500c2100c059813d027e3114442836d120902ce000819519420d2455640af8e962992045c3a111e501a601b87e080c72dec08e906d1799018603081771559018603080c3018a04f4622813f08060f7c12c811f080609645e689ff00c50186000813d188a04fc201888502f60184517846714521bcc9b792a480c304f4622874b0e124a944fe80611451018e9998b1c806f327464c8597194100be2a189e8804f0e145fb401b82121cca009c3890dae035438b400f838e438c3a1400b87de1cea004c27f0239001e851890c8003002400080db0016000c6828138800300041e580070012044c007806906f60bec3a683290269002e007806900020f2c003837b01b61d1400186f9005e031438f842b004d00260048027046e005400083cb000e003c034816506f6002c09c82cd0389002e0b7801500020f2c003800f00d20ff40b2801b0fc21efc1fe837b2b76243444680988013005400482c7000600bc007806907fa00041e593b3000d00260078069002a0ff400083cb000e002401b8002801300540048063052e003c034800705f60c3400083cb0196036c0b2801300161f7c3f087b30f7e022c3a487530e0a1c045b4882b07f226d414394bd0b7e3bda045c297001e01a41fe8007061a00041e586ad252a0a94185823b174e0c5c09a4063800e003c0348001089a018c00181650dfe0bb2031c00f00d20ff40038001079600de18b802e801300540078069000e00041e5813906f63c543ef87b30fc200540078069000e00041e58139057e0f6c1fe837b05f60c348d0829710ca1ab43a383b70ea606141798ceb12e5001e00083cb000e00240bb8014801300041e5800f00d20474004800323f209b41c280c5004e00dc682808b027100de0078069023a0024001800700020f2c8fc826d018a009c0e18401018600dc1c2802f0b6a0fb419e83ef0e3e122c20c80bb015e087449f844d0476018c37f85c9050e06943aa934b10761f243e687cf05fe1b3436a865b1002410c3da88230f1210449d6829f055215ec04c8683041225a427d84f902b21fb40b4811108761322057c037083202ec0078069023a00240018001079647e413680c5004e070c4328385005e02bc03780390076) (q (ReplayFast.packedGroup 6 0x44c21940cf81ba033c05d8195167d037601f82e70021033e007807f007e031c00880cf01762d7c8368af8819f00fc00880bb048a0d244dc811c818f003c0ba807e804f0ef41288d68802300440078027000214940708175001e0eec1108eb4816b200c0594027804e000203fca53059e2a8a013c0b50176033c0ca8245001e032c15d807f10fe534c2b087370ade00eca8a828f076648d431b80dd05b20af4007802707661aac0638fbe81bb003c0658b7e819f003c0659211016b003c08b83bb0169031e007887f01be142415d95c08023003c1dd800f0022038402d82210476348c11187970309004600082210476003c1dd8011016b02d406c80df1acd02d675980dd1a45004600783bb007e02ec2dc822104760aec00880c7016a135427282471f5e41a42cf86ab0a820ce2063c2bb0461004600783bb0cd602ec01f82450b72088411d82bb0506031c0b88011019e493c10b41718ed602d426a83391f8a167ca54854102e108c6183822381b2034c67c40cf8446033c1184221801e045a013c221004e0b3c11b40278442009c582837b15f1009e8d680268477032c00780868463088c6ba82651b01033e06780371bed088e70480cf1b25085e06582bb017614c426e828e83b302ec1478611007d074e33582be8393058c01a94b0836338240d5cdf704ca37f20d4d1730371061e3c98eea8307209c000408d811a0be20b9cd8704c6363a0b8c187059e303a07ec1591d9d006e81382651fdd003e00780cb2322006c0af80fc8037032c00791910036058c07ec0e51a56033c6df40e581b2034c67e401b801e006c06582bb000213f401f80e5019202442db859f0a7e524c8c8907f032a04f443281670bae05c44838af10cda034c8c940e5801e000400d80cb057613f401f9191027a219407285d701fa05c61188971051d03f6007801b007e000415d80cb09fa04fc07285d702ce524c8c8907f07c6065448381d9057e034c00486ab1c19039606580c9012204fc1f19191026e058c58480e50356088cb0284a702e625d429840e582c6065409e886504660a3c3108971247223543a495050d4100fe0658605053d006e000800f0576006c540803f16a20b2c579403f85820b1456f401b80020aec970400f80020aec09f801b048a0ae4304800f018e00fc5ea825501ca065407e86ab00123baa07ec5b7024211142b384310ad50396007803f04aa0aec09f801b048a0ae43048bd511aa06a403880c7027a03649f3819501ca54148ce84b70d4217ec14785b7203200242ec8da281cb06545ea81a905761d143a4924d07b24a0c2678041094617642cf913d0a7e00240c1403f857604fc00d82450572182400781a900e204f406593e7007e50e484f870b051608cc36286bf02c2085c2b481710a62225cacd403f8036065415d813f048a0ae4304800f035201c409e80cb0e924934b2a918d046605844b8909b1b5215acacd853100120a9a00dc00f05762a0401f8609001e01c4006813f027a032c15d83e30362463407288d517aa4c3411d80bd07f62c241b785d90b3e006c15a824d0e9217ec9a7865f1e4103960d8813f07c6182407280fc836304fc304813d03a60adc15987470e9243ec3858b9b0d8e0f5c3a583fa81fb01c4119918d037e0afa072c13f0c1204f434686630bde50e431187450e922e6c3a582b501f902ee0e482cf05962dd2007c609001a031c09f813d057615841f180bb11aa1dec11d800f0d1a4edc88885ef088e50e425187450bb2167c2a381210ad5003e00780e5027a04fc05d930d018e1824006877b11aa0f8c2b082bb094e13bc020804502ce0ed400886a704e63b9a05dc13f001e03941f180cb110a19ac05d81b103932b7c1668b16817719ac09f800f027a0f8c063860901960aec12294d30392004405d9515008214c408841c98cd603941da82bf008a22c2007c2bb001e4b8401f400f8576182400680c7027e04f406581c911aa1dec97080bd16120a34007827b05710a3682992a3093201240b0912e801f032c05e95cf0d4e129c92a80451a0e06149628415001e13bc56f41c9819604fc15d95cf06661824236866b051a091488d83f102c60afc0288f630082112c26e84d103910a3633581b105862cb20d8c2cb171209640ac8ed281fb0d5c399403f8c120a340728071027e06c407e88d508da16e42ed80d301b233f46c0803f09ca056469c8d9504ba05ec5b7428d91ae03f20d8c0cb057622145bc84db136d03f606580bd01be034c70180d901a6032c05e80c70c120034298877b19f903960bd80cb053e037c06982bb027e031c3048885060a2c5c63f82cb0b922dd4122801107ea06c4a8a8041016a0a3404c86810b6612bc99a87ff100e140c27f86ad02b2428407280fc860b032c14f813f110a005409e8609018e034c08e8b17076a291c17e86f30242059c03993af04b219ac70442ff980e0b3c57e42fd990e0b3c59942fb875e19aa17cc4d5096d046e08d84ec85eb1494000429985320a52177c8d500010a762f590f2853345b414c41a5a2da0a7205bc0b703490bb61f7811c85d74da40004217842e086402842e98b9241d2171c1150b290b762fe941e836b04540da42d98d9a41140c342bf857e3b9216acec504e23b62161c1591da10afe76882651d890af62db9388855f480c6fb42a980760a9422842a7a00e) (ReplayFast.packedGroup 6 0x14c429a85b9043217ac87981c10972189c311860b00623cdc7878f7b01920a5c11b889501ba0d3460783831f0e3e2c820804f039500c631280cb0a6a17ac87982470c4214c42dc82190c4e05b40188d7500af34e46c0803324ea47643cd4031819614d429884b90c4e189431086230bda015c02580cd006237dc791808d24ea58643cd883f00ce3fbc06e8240806317ac879862704ce3c946fe92750f461fcc01887971cc5091e6958ec504ce3b42116c661019614d43a780b48433024404484f4816b198405a416d9ad23eb41338fb482733fb480382671b3104ae0e08096816b032c29a88c10a61025e0658661014a189c15d822f0c42189429885350b72003c24b88a90c4602d49ad823702da020406e842f012e002409c8e6c816b198429a85310b7218842f690ef2b3602b4046812a814b029487b80b4839b00940d09154816b02d431281cd1fa902d631281cd045a35d40e686250c423fa43128627016a073410c81e31d8a3c8c06c802504ba1e9c8aa8feb0f3620fc123421984323d620e6c66104a2099c05a8219045a189c31081e301b63d74792962d00961e6c41f8fa3200a402ca3b8741052e07348044251845a360410c822d04f609446a5427b8f3602d411686270c42078c13d962d1b2909ee1168d3884a3078c05a804f107e040c8e48297045a51dc6cb40a58c4e046c1168625014a3ca405a82190c4219840f18d89049a3d8480891550f3620fc7d1921b202509367ee8d8904ce3fca118c2311fc1091e081829728ed02d6114822d0cc2189414e80b4839700cc21e87ed0fea20fc3af81cb03463d1418f8e3a816b02d47c5423d84ce3e2a11dcd5904ce3e22118cff704ce363209acd2904ce3b3a06dc0db1b29046e31286210cc217ac08d80990502000c09a84bf04c61304879823101d2380209ac6610236026414080030c4a08f409a80c700ee35d41368fd4826b1984312811b01320a04001823d005a142409a822d01f608ec6ba826d029a1e5c72b41358cc2046c04c85090c4e093414081350436091a126c6250c42130a09ac281000600b4284813501f5091e001802d01d208ba11ec6610539046e31086250a1200042dc811a847734941368ec0846f1d2c91842318462098c1368d7884633f5c13e8d828447043c8bb8172812b02547fd8d8f04ce3f8a110c46d0cd6043a108c2110cfd06d644b872d255d05ce811900304de36520a8c6f3000103f62ed800081e7461400040ef8e960002075cfe901b7099c80140a59e5256840198d72812b02547ed826d1af9025613e8172805b000404a8147054200b415d80f301de03ac981813f0de6038404c86a701fa45840bb88910446036c05293e519e605446d240db81b62e4207ec2a10002025409f80e101e61bcc98182eb005a06d204ac2a100020314175802d012a14ac0ce80fd027a038407580c30be64c0c0f886a7064a08840bb81b5836a2dd2110c09911224a1411184470dde088410580091c5108861d0834c824b12bc38f85b3022a1b5c3dc82e916e103f607e82a101320bac06281f1000202540ce852b005a03ac981812504620384a87817711220cbc22b40fd854202640008095033a14ac1758c43191a321c37f930318fe03d4649409581e60a84175802d013203ac04a80e108da03bc1108177046e02945c48b9504fe03f2110cb75191a31fc052815904fe37ea08fc46d00a1025607582eb018a07c41508001027a01dc379809501860ebc08f952328fe177a04ac249012a04720dac2a1013202942d980c505d60aec5e38c87044208f40da42379b7636f41368cf2846326b41f9870b0f950496061813f0bbe09240929332844701140c9422185d600b410bcb75079e0262089c113022a30ca0f9d28711c603ea09ac0e9026905c677785d905aa3b9206fc1590211037658c87970ad5035e1b881b8819f36441338ffe818f038400085b926b6000406380e122924c8c00140c7819e000498680c6819f00043a780ce818f2b44551800101c2037406f800302da031c00a8abf0b6a026c08e90830db2590443788791202042c4038767152a4f24ae1809301ae1ab40f98171028e2b6a0b8c00101c210348658158813709141fa943b0135037e15080e081bb000407085b926022cac08e85b5000603741ba838307322a54529808b14ce520442e86cd0dae29e45628351051103760018001165604742da83bf234e1f7c3f08a670f8e1e34821928f279653a40858ac50d9a10e48228a95285a2b6c06483fd0dfe41aa067c8c101c1031e0018e2b154502d66ad807f84ce3e1a01fcf951f0e09947c540278c7613e414c40158176033c16780dd007e0aec00a8027192616ec7d783f900fd009e3408015019e0b3c01f80c70022324c34f906d0132047446c8791016a31fa00ac015018e009a03fc2470e7d009e994800f00fd005606782cf002a033c167803f018e004400780df0176009c54e85b520da1e7417f4027801e01fc05d80cf02e20164008803f20da032c0078087004d05c6008814701be033c02c85b70e3e031c065888502e217242da8217115e026404f953b095e1e2c3c887950fb2200c43d8537054641442cf84350d9a577a10bc5090a4a026404f953b0f221df40714171859e31fa06fc0bb019e0b3c649803f048a033c0638011001e032c1fc906d00fe185418a811d00b2)))) (q (q (ReplayFast.packedGroup 6 0x994807422b84c609c4800421b823601dc0b18079005a02dc335803e840b14f40af82048433030435341f9840e2c5a06cc1f922dd000606c8000842b08dc00040a5814a0002106d61900010816152800084070aa400041f7a45600020f4d35b000107964608000816f02dc00041e1840600020e2c1c50001074e1218000833b067400040a7814e00020e6c2690001072e8c48000832b065400041c392ea00020e0d321000106deae58000835b505400041a5ace600020d1cf39000106869708000833f41140004193ac0a00020bed36b000105c694f800082db4b140004155836e0002097d1bd000104968938000823716dc00041098ea20002083c5e1000103fe2ee800081eb176400040e78002039c991807702c601e40168ed101ea1bcc76c81f304c63b1207ac02d01ee074c3ba849d21fe341cb07828f15bd039e2378001264601e40358077005a24c437985db03e605c206fcf87006e356a058c1d7195101b633a8e1880d313e431d80ea8027000401680c1002631fc0a381430186324c09e88bf018e01a429586f3072e03ec64380b1032e049404c40698002004c0a38c8d18fe0304649871f028622fc06183e3016a056403680df0a1214a404c84af0b62208464385b700d1037e067811080db00b40368039162e039c12c81e480d305642e48099095e09fc27f880910161f5c40f8537122a037a009c001188603145e38401018603046498069027e0874063811b07121d2437c8013190e0834366934a80d3000463f8c8d07c6030c062886518862f1c200802d01fe1d2437c950500d2031ca8781930292004c1c48107190e16dc0ce81552316056406f84b7104a1f449a5835d0d9a0a6c26c812f1d3d01a60008c8d018631fc01685df07da03d439e8159021220748219083256e41449d6811d190e1b34340918d00d21bcc8d88b7501da10ba07ac0010b6e16e464380f5013103fe000871f191a31fc62186ad02da230c03585b502fa16dc2dc8c87013212bc07f850904fe062e067937e82fb00041f18c8d18fe1cf419881590dfe1d04804416d8d5a05b208dc001018603144328c430d5a0304649811b0b6e1bcc8808529223d046e1c480c3043a03145e38401005a321c4ee811d23ea24ec43786590f661f1c08d8b17035a12520b6c0c7188632340a48c7f0b921bfc0aa8c8705c6204c8394155800217242db819d2316056406f84ad0a0d054e773814d1b2904e60ba9620821f129c0874033806649c209acb4d000104ae03b824e80330064787812b1de900664a78205003104ae0f381ff1a89046e0e183cd02a9033e016803b019d03ae0d2829481bb05f41638bf481b700c400140bb8176000a002c66b000a427a06cd205282a07c2067c04101f502d63e180050cd5017e02f8d1d1a5a07f469040ab82b24002052c74f083d025e1a68ebb030902560628af2811b01c4304407f8cd6001433140678a52000202bc52b0001012e01680fa80630a0404c402b86122d4a012d29d1e1d0016313811b000a3ca431186250cc200c4872821b012a0294015831b0c4208c410a805704ba0094000874f03c2101409a8ec2806319842f590f3014a046c002862100623eec311901f0c4e3ca40f186251fc200cc93a879b107e3d9433082311fee08ac02781031f1e472403340318062001433085eb21e6046c31286611f1e08ac1264031804a189c08d80051e52029431286210c4619842f5860b03c60aec12e822f21e600c43cd883f0096032c03f808d052e003c13c408d83c60aec12e80310f3620fc0468f4b02063eca046c0cb03c60aec12e80310f3e213c3cd883f1ec2040c7e98ffb1ff20c6c8fe868b023a37ec25c95ef241501fe2f590f328ee1d0414b807f1e963d9c3878f688097078c30586230c42189408d80a5000a189c79482bb04ba00c43cf87bb0f3620fc2f58661045e43cc012808d05a60a5c75082d7009607a2046d4770e820a5c168807f1e96101474a407f82063ff47d9870f1ff500c6018819f2be23eaa033c29728ee4072025c29b1f79009608d80050c4a1984012821b21ca012a02bc23b1f09012e0678fe4804b0014052811b0cc2078c0124031806642cc05592751f26097480f402b9f563ecc1338d66804b189c79486250c4617ac3058fe51ed63f0401981a30f3620fc3a39477052e040c8798ffe800b00140188002800b03c40008661004a439401880030cc218941238215014a189c310860b03c614a4076816d000a35d46ca8cfd098a0262002c42f00ce03ac0a9804b04ce3c946fe81f7039a0014015404b9faa3c8c02681cc804b43dc2f580a50cc2220401685350a6200c431386250c46078c12380250bd602943308881005a189c31286210c46078c02b4025804a01340258f5c804b04e40b68153004a3c8c1338f24804b00940d0927480af16e410c8d750272025c02b816c80cf01fc7c540318062198406585350a6216e425c80a50c4e189431086230bd6182c0f190f30432019c046813902da036c12380972582085405a8d391b02356c6cb818b06360974b16866f20421e6c3688968816b036411e40979eba099c6a5408d80623cdc10d80971e81019e018862500ce3b146ba8f5901b208547c340678062189479b821b012e3cf2018c661014a189431185eb03c604ac05a822d21e600c409c8f371f3100c631086250196) (q (ReplayFast.packedGroup 6 0x1d40a4804308960034094815502c6036c0a884d109be13742af94e7286e087c829860909fa3e540bf8f9882ab04a40b383af075a01d40a480430896003408d80fd09ba076c2368609292607c4a0c80bb044504361028ee480eb0bec02181490252046c82780db044a0d342ac816101f9010e05a8155025202dc0a4846d001a12e42a4830d008601c40be8609232207e412981a700ea0abc810810c80eb3cac8108fe6808705f409481f702aa058c0e993af001a52c401c80b708da06c415f8043027a158403a8159052101d6006800302d205ec03a8b1082ab04a405b8167075e08820a4c00d0369050e17a81e08087221405f8332800b14f40028042824700b400140f19e923ddc0f78d6481db05dc10b40e9a3c604c2053c02d00d6029c0c585de81b700340b3803b2961035e0068895021d034e4ea8a0913b20de44fd40b1861e274a057c6eb0216067a04ac0950a1202ba04ac00301d2035c04c80951e1a1e343f08ccd01a6038406d891110d614bc2a58bdf171202c40118c5681d314240e540d38132142406940db8132142406d80e101a7072c06940db82ea000a069c09501ae034c09e8c5681a7000c04a8f0d0f1a1f840bd88ed199902c604c8b2d012b143c001407f8006060463f404382de0bd405b807f0a7a046c2cf84d309aa02dc0d1816f021e439400990f30c3605c437b804301aa1cc40a383b7046a4fcc17b80bb01bd01fe29e811b0246055c189859e80cf046c0918e3280bf05ac069818e80b7004c2984057801a016c001402b806a45f200dc01b2011003600682a1002605440ef401f802603f2006c013003e00ac009800c805743d40e1401f802605bc006c0e9020e0a8400684c30131004e078802d00fe019c02b809521fe004c00f823304720d9c926401f80fe004c015805f00ae05cc076802d012a019c87f828f2496007c3818215279e09ca00fc0ed005a004c925807f0056017c02b8173012a007c03390ff051e05540588185279e0ef4ab182728163004c0338e270ab602560a1814880bf004c03380b1018a4712015c0572435004e015807f02aa036c00f80c701a603b40f98207008a00b402b807f0056036c00f80c700ce43fc01d805f02aa02640628013043202541ff957314aa2b7c08e81d702810866119823906ce4382103c1f300ce015c22984510bda046c70c91dd117d07ce01580db029301fc078810e81b7015c879402ba1ce03c403385f51c3201fc01585eb00ae050c32b810f089e16ac22980db030a0daca87414380ae179a06dc11b220100ae0338057005501fe346805700fd007e0338057003d034e0bb80128157050c45f406d81a6000a006c063001a01fc0608ca8801b07cc76b814900da036c006820708e202aa103c06d0a6107ce03681b58a6205420a4c06d001a14c4115406d801a02c40f9814900da08620a4d0f30455003687f944122ee081c006821b045a052401681f3016212548798367036a007c463422d8a62086a111cf951ab609bc7c5421b82a25102103d2ad1e2606120fcc4fd05e600fa0d4c1a91f6906d607a8897036a4802036c0f1005a02c40f9814900da0834879801f021e4eec44b92ad0c5613a42ac828b04660d9c0fc41498cd6052429880b121e6007a06fc0df1f290526103821b040e225c9569177030a003429880b1018a01b48e2820d0a7a418c0a4421b8cd6043c29880b121e5081e0788530806f34ac77280371d890816695826f1da107e61dd9095076d02ae05590170e1a403a0f9c0b100fd077e866844f11c617ac879805083bb046c84741c3849a070c6ba82631b01070e126826d04fa3f520d4cfc304ca3eb20ccc19b03d1065e0a8853d0a62058626881c282b7018c21140838076124c041412b9cc6396c1328e68824f02745ba410d84ca3c9207bc273061e379a06bc0990006143c63f400580fe001432340b78a7a07da030c11b00c102ae80a8fed04e24092053c089014d01e6016921680ef00b417b402b803e04fc236401f80d6043c01690ff003e08e41d883af02b6004a00fc0c100d6043c87f801f030a16ac4f192ad0bd605cc01582731cc2035c0ef402b80d60614080802d032e0a3a00fc06b021e0144016801f04ae046c0158077044605cc09380412402077429e8249002501de01690ff0d020a3c42c862f005a1a04147816114924b2c1da402b80c600b4035810f003e035412b401f80d6043c87f802d0d4e05cc139819900d61a9c0b98273027e01ac02880f50d4e05cc08790ff005a01dc1d68217018a007c3479447059200aa03bc06b0d4e05cc12481e9042d01ae03b807900d624c403c80ab025603f40b2815102c602da073c651035102de8798471035102ae08680d500c601ac03c82a1021a08140f980f700ee058c01680ab04363dec124866b007e3e543ba90ff051e3c3c217820115a902ae03580790542043410281f30236039c03b80b7025602aa05bc0f700ee058c03c802d03f21dd487f80b704be0a3c1248b748157101463f8b17191a081c055410d80ee01e40b182a103e6238c0fc810d00c6575a0fccfb51f5a0994190410d80f20a8447180e700ee00b4095803f080a04340fc8fe6821b039c03c82a111c600b4095803f080a043464341f3854201dc03c8151005a07cc116410d821a0262116c66b045708ac7ee8fd504d63f9a115c22b1fe6) (ReplayFast.packedGroup 6 0x4c00c8885021e00fc1ba801b1cd240047f3826104b600e479580270f3620fc01d81e304263db40e78353023201c415f8169126e382201dc83f003200fc0f88297055a400406c81031ed900e6087821f284d009e18c926b0c3e078c1298076804b02b4298401b821e08ac012802700723c9418c82bf02d2402c0d588a9006a1c4400d811d0bbe1d0400e809080730dd4087803f0456004c10f803929620192013c22b0026043c013806504ca043c0e482ae804f0994012810f007e078c10f82131e463d6489d879b107e040c14b803f06aa0aba012ce5b04ca398a00cc10f007e08ac02180c7044e06a400c82bf029e04aa00cc03f045603e40874011810e00ec00c82f500a2029c3128199004a078c86a8665002217d4041401983c619ac0068199010e009401d8051021e137426f84d1008e009c00c805d0096031c02692a7110901360068d8102b201fc102404b803201740438d92808f043c00681e300ee03da013c10f00a2064c00681e327e60fd4098801900ba02146894019801a000a008c011004a009c01680548023009c00882f5010e009401d84b903c603cc0258d4d0032189c33285f5009a0c04023404d803207b46a681e3096a560c06880f1009a01a407f804e8097021c01d82f503c6477c025404f9eee3de40348f808097009c008808700760bd401281110176013c0258054809f078c92a924f04ea26e2013c025004e0e740634027810e00ec09a82f50972078c6b38d6501be35bc027863b09f2355c1438c7f101e0b3c8a8800300a60a4a008c1e3002207c415881e3002200b40128117010e00ec0138d6500ab031c02c8002804f078c0088025022e021c0278027018d013e0f882f50972359c6b784f90c76013c14a87f910220a1a027c04f055a351a013c059024600460f18025022e021c01d82f50022031c07980eb004e3594078820903f63edc1078f16804f032c07f802702020142013c1ed004e01540278d468203078c88a40ff9ade08240fd81ef1f963c7c1078f528023078c012811701d6004400140eb85ea021c012803b0972355c7bb8f79009a03cc7c084f90c7603ac02c80c681e70bd401d808701bf078c86a40db87da324a043c02503c6070400982f5010d01960068086804b066c032802503c6036c927801d24ed036e01d802500d6078c335810f0072058c0af94b0804b00940cd81e300ca19aa012c03b004a036c02884df021d036e012806b0076078c01a815f03920bd406d84a0804b00ec01282f5094206cc17a80db888203ca06cc1010351009601d80ff02be058c0f180db035208ac06c8509004a037c080c101040207d478082651dfd040679581e71ed903fe02882f5021e137407f93cf03c6037a07fc10f00d6010c0f180f78446076400140df80860ab40f840858416031a01dc2ef0075020e31e83ba80770664006803b21ea020c23681e3284e02141a590f2810711b40f1800d010604fc0434083a1ea020a042c00d03c607c40c880de8077078c24881e30076439404293ce81a7106407f4085838213440c992a708d9020e87293ce8077020c249803b00d6021205dc0bb1a763c3c0ff82011ab902ee05d8d371e1e082478d40bb817635ac0fe8d56817707ecac040a78946070a04bc2e50341023e035802500c31424030402ba50a025a012c13d011e029c0b18f8f05ea01cc03e81011d9a18242ef8025003a00ac048c7490e8e0904048820c805701aca3b80c1292648647cb949904e50096053807300d6010c04780bb00fa058c0808ecd0c123e3c17a80d3004a51dc06081bd243200ac14780f6804b029c03e80bb008601cc09f815f011e058c0808ecd0e920304a1c8899233a06f40124101811e029c0b1807d21c6446205dc1631ef5029e0538f8f011e04fc236803f09be057c7228de302d23a8a053cf8f00d614c2047c0b5093e3e3c03582ef012901ae09f800d0026029a021c043039501860e0809480870184021806b02c607a4052819b07e214c4035807d00e6182417840618086058c0ad40438086018404780bb017e05f4031812503d2072c0d08423232a066c00981bf017a0ec40e38003001e1a3c07b40e78026033c45f40bb874e01840ad408f80c604fc021810f00c2108c1d3816d039a0f4c15c406180c2010c09f846d005a01440cc853080c3018c9ac802d027a035409b806700c2553490740618086018402882f5021e115c09985ef02ce4a4c93c4061811e0182058c5fd19ad023e20983a7075a04fc86b85f725260f5c033c02d011e0aac064406180c204fc02190d7017e0354073406185de0182032c2f501f9018609f841921ae17d42fb847302ce040420b8109219e010c030816f01ea019c70c859f0a8e007409080652ad5019e02186070c3606e2030c419005a02542398043091e3ee2021c1ad027e010c030943900c6136c8e84061874e056a021c13d027e50e40e682df23a100760be811b003e04a400e856b0dda019c06080610086050ca3c813d07c64edc2b084a702c601cc3bd80750056023c05883f51d520502058c0bb037618dc058401d823603f406080430252050ca3c849b088a12640b3813707460074304856122fa023c0f89417028202ec34780b1816207aa030c1290086050c08d80ff036e03f429e80b70276308c3768445091e00742c1806103a901d630481f08087))) (q (ReplayFast.packedGroup 6 0x4fc055819b09a2006c05a803b02c619b2003c003000203f402682ef02361d24916813700a2029c86a8ead0026011403f82290bad000605a8001038200c2000d00f0002031c09f80fd033616642f3811f007e057c10140058002031a001c02500030014006800b0006052c000819b05de03f400a80571a56344c6ad80cb09aa137c044859f28da15f408780110415000600180bf000e00ac1768003017e002c011806707ae041400b915700020c2a00bc0230006001400680170016052c00c82e5015a0ee4937806e8033001400680170016008c00a85990006052c00c806707ae1c8410880bf000e00ac030811d0756505c02a82850092007c9e780c504e6054c010402382da000a00cc1cb0005005600680050006034c00b400b800e002c00180bf00560472005c003028e02fc006814b07de0e7c00583011c222324014915b05ba425a006c00300c60032008c66b298601d2006c00d02960354098400d81aa000c1f7841f0296000c1f7842100ce03a2003c183000500160018063017e07940f4841b023600ac002809700721a9c45b802f1c2d001600181ad00c6052c054954d08460dac0164003800a001c006839b0006004466c8b910b6a0232008c39b0b5e3dfc3ca887b279602345ce400d800e001402c81d1190d000e00380050296000c35581310012021473640038736000c0038027000a0164006801501922ccc1df87e10f1a01cc0088098802b01647bf81150f2a023c43d93cb167d00361cd8007000a01640068f7f0f2a21ec9e5878d0fc201645ae842d017a31ac04d8022801b009c66c85b50116317c1fe80412aa1000e0038027000a01643c287870f1a1f8c7888073190e336404c80a501462d7c0018be71666047404d80b0800f0654002800d000e08fc08e4007873601640038b91155624b2006c0ef019e07940308e0e800f01ac03488ce800b0014003839b07be152402c812f0132027404385b300ca020c1e383fd011a1e443c688030fc2028c1df82bb001a315c5b58bbb0102030c122868100fa00cc920811c801b001c1cd8005025e026402c80830f1a1f841df80150f1e1e1c8ed8eb507420472002c00700b2015c00280310132019404187910efa017a002c059000a015c0a5846d016a0064225800d1a55001e0a58059000e015c01b809f18fe05643b24035813e31fc0ac83e31b01001e02c804b034a026463f85b300ca00d403b87911006030c21a80b70346042c36681471886001c08e9139294e324a01ac04b034a02642d98059006a00f4213811c806b31fc04f85c9013212bc04a9139006a324a025c12f0172012c04c811b00b2052c03d898716be1e545ba811d10f641443668093021610e4181409380b201ec3c7878716be04744c38b75011e3aac58b808b1885012e04c811b0a7a167c256805900ee1e3c3e08791100601942d9804b028e31fc62184c9016610d434080b70346042c36694a7121a324cab1811c80ef01ec0498077192602bc08e40ab816a11b400c4037823602ac6954005833603f40d792a7019a134c125803702be0012040c073257e02ca01ac5b300ca1c7c03d878b0f221e543ec880310f614dc2649051086a1b3401a400392b2000a015c02b000500360068080819f049c00140cd801a065a04ac00d012900c601880028197039400140c985fa000a00ac0150005003e0078002818b0c3c001402f801a00ba059c0b30005030e1518002817b003406e40bb89ee000a058c00d02f102b60068fa88157003484740a9801a4842052c8a30005028e2718002813f0034442409d9222000a049c8d900050246006958e811f0574001408da34e000a043d5bb0005020e786800280ff2c24001407d801a526203dd53b000501de9ff800280eb0034064407389ce000a038c00d24ad01be006918680db0034826406b813a000a034c2cd0005019604f800280c3003405e405f81c6000a02ec0cd000501660ba800280ab0034178405382f6000a027c08f04450136001800f00fa01cc03a808e809700340304047915a103c70c4043821e0bbc0e28a3501621aac70c855e80770bbc2f380b5021900de12390f7006d000600680630e8e0fbc01c8dcf00760294a4a82f106aa0004a084005801a0012020c8a1211252e43f086cd0d02024c3c68995286d00160ee8004807f1964115403b80c6557a01cc063199500d608d8564805b010c16d402b80560c3405181130d56010c09886dd02ea38a2015c0a319b1008600686a71b4a04e46d6401f89324332001c00d0005004e0208020801b0a8400981cb007201ac07080c5001a067400980c3003e01ec03781170776087489b83e304ee1284015805e803f003400f816500d60384062819d002600b401a80fb07c616043cb814501521d2407386a728ee4a54377803b007e03b40a68e6a807f007c0b2800d005a004c07d803507c602a4353819d007e3b9a01dc01f02ca1a9c03580e1001a067401d80ed007f15341e2403b82a6345a01cc00d002602ac0a3806f031500d600980a7001a067415080cf1d59009e1ef80da804b010c063401ba27a18bc2cf855f0319006615f80d702560064087822b0026006c063804302d206c49d78035011a177c01284fc8037043c00c822b0026052c9ed806d03610066115803f021e006c0d48019021e057c00984968037058c11340198456) (q (ReplayFast.packedGroup 4 0x1c916805b009a00240078ea30dc20ac402181f0801f000c000809f0dfe003a004c0030002027c37f8009001f003c001805318850026002800d0006002c00086f9000e1d2402d804d115a1d1407a859f026e3a8c158806d252a06140c3855d0a8d0006005800f000a003400180c10132000408380d50e8e1d14a12864b2872541402d870b28460134363954d056a0f5c00880091f31004600780050016003492680c11c160954050833500c201948b181ea80030014005813700023bb4008811d003a4d3c00980f5008e167a009c00b012a3b62008c00b0006003400080990182027c1f2807300ca16cc4168795017621ec284908302a23362000c00100220472000c00f001a002c00180050182007400980f50002001c0268345284a1c2c363809507c63e3c7568b9b00f1004e002800b001a000c00e8137008e167c9a785470e923e6c2f792951c160242008c00f000603040298c4305c2324a007c13d0009003600780048017070417a80050bce04fc05a80ab09be002c0068011002601741378dfc8027000c0e082f500a600d2008ce0900ba364a006c00303820bd40cd813f0156134400d809f0bce003c05a804f027a058c0af8071043e06e40c486f903820bd408e800d02b2398c792831f200d00360018c57025a31fa005c1c105ea) (ReplayFast.packedGroup 0 0x409f80048003002c0068003000a030400086f90e92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37556 : (runProg 6 (evenMask 217) (s37556,get4 s37556 0) p37556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h44 h56 h60 h64 h79 h80 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s37556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R Z7776 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z1004,(R Z4830 u103 103),Z1004,Z1004⟩,⟨(R u29 Z1564 29),Z5593,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z7004,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z189 u67 67),Z3976,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1135,Z4981,Z1135,Z1135⟩,⟨Z1828,(R Z5730 u103 103),Z1828,Z1828⟩,⟨Z2734,(R Z7401 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R Z4355 u56 56) u120 120),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u93 Z1281 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2000 u7 7),Z6726,(R Z2000 u7 7),(R Z2000 u7 7)⟩,⟨(R u127 Z3037 127),Z7492,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z794,Z4616,Z794,Z794⟩,⟨Z1419,(R (R Z5477 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u75 Z2235 75),(R (R Z6849 u44 44) u108 108),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3417,Z7639,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7816 u64 64),(R u1 Z36 1)⟩,⟨Z1029,Z4854,Z1029,Z1029⟩,⟨(R (R Z1656 u80 80) u95 95),Z5623,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u113 Z2549 113),(R Z7194 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z4042,Z263,Z263⟩,⟨Z1170,Z5007,Z1170,Z1170⟩,⟨(R Z1865 u108 108),(R (R Z5784 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2781 u120 120),(R Z7426 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z489,Z4434,Z489,Z489⟩,⟨Z1328,Z5383,Z1328,Z1328⟩,⟨Z2052,(R Z6781 u80 80),Z2052,Z2052⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7521 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z906,Z4674,Z906,Z906⟩,⟨Z1441,Z5510,Z1441,Z1441⟩,⟨Z2329,(R Z6873 u64 64),Z2329,Z2329⟩,⟨Z3493,(R Z7677 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),(R (R Z4890 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1750,Z5658,Z1750,Z1750⟩,⟨(R u49 Z2591 49),Z7224,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4096,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1204,(R Z5034 u103 103),Z1204,Z1204⟩,⟨Z1937,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2927 113),(R Z7444 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z548 75),(R (R Z4498 u56 56) u120 120),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1350,Z5418,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z6803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3242 127),(R (R Z7571 u44 44) u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z936,Z4739,Z936,Z936⟩,⟨(R u29 Z1469 29),(R Z5534 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),(R Z6940 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3566,(R Z7711 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z162,Z3859,Z162,Z162⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨Z1783,Z5691,Z1783,Z1783⟩,⟨Z2670,Z7257,Z2670,Z2670⟩⟩,⟨⟨(R Z374 u7 7),(R (R Z4299 u56 56) u120 120),(R Z374 u7 7),(R Z374 u7 7)⟩,⟨Z1233,Z5325,Z1233,Z1233⟩,⟨Z1964,(R (R Z5864 u56 56) u120 120),Z1964,Z1964⟩,⟨Z2971,(R Z7465 u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u75 Z594 75),Z4564,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1388,(R (R Z5439 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2180,(R Z6828 u64 64),Z2180,Z2180⟩,⟨Z3331,(R (R Z7605 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z988 u67 67),Z4792,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u29 Z1504 29),(R Z5564 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),Z6974,(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩,⟨Z3615,Z7743,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R (R Z7780 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z1008,Z4838,Z1008,Z1008⟩,⟨(R Z1628 u64 64),Z5602,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4002,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1141,Z4991,Z1141,Z1141⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨(R Z2755 u56 56),(R Z7408 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4370,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),Z5358,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z6751,Z2030,Z2030⟩,⟨(R u127 Z3044 127),Z7498,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z802 u15 15),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u60 Z1423 60),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u1 Z40 1)⟩,⟨Z1033,Z4861,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7199 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z4064,Z276,Z276⟩,⟨(R Z1174 u7 7),Z5014,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R Z1869 u108 108),(R Z5794 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2785,(R Z7431 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z501,Z4443,Z501,Z501⟩,⟨Z1335,(R Z5391 u103 103),Z1335,Z1335⟩,⟨Z2071,(R Z6785 u80 80),Z2071,Z2071⟩,⟨(R Z3182 u64 64),(R (R Z7539 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4693 u56 56) u120 120),Z921,Z921⟩,⟨Z1447,(R (R Z5517 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6910 u44 44) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3505,Z7688,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨(R u93 Z1077 93),Z4940,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,(R Z5672 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7233,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R Z4106 u56 56) u120 120),(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨Z1212,(R (R Z5043 u56 56) u120 120),Z1212,Z1212⟩,⟨Z1946,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2939 113),(R Z7448 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4527,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1355,(R Z5423 u103 103),Z1355,Z1355⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,⟨(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),Z7579,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z956,(R Z4743 u103 103),Z956,Z956⟩,⟨(R u29 Z1474 29),Z5542,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2393 45),Z6947,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3574,Z7718,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z167,Z3864,Z167,Z167⟩,⟨Z1119,Z4964,Z1119,Z1119⟩,⟨Z1799,Z5700,Z1799,Z1799⟩,⟨(R Z2678 u124 124),(R (R Z7272 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u71 Z380 71),Z4318,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1241,Z5331,Z1241,Z1241⟩,⟨Z1969,Z6379,Z1969,Z1969⟩,⟨Z2990,(R (R (R Z7470 u44 44) u80 80) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z682 14),(R (R Z4576 u56 56) u120 120),(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1395,Z5449,Z1395,Z1395⟩,⟨(R Z2185 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,Z7610,Z3339,Z3339⟩⟩,⟨⟨Z992,Z4800,Z992,Z992⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5570,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2505 49),Z6979,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R (R Z7749 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R (R Z7798 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1020,Z4842,Z1020,Z1020⟩,⟨(R Z1632 u64 64),Z5610,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2525 49),Z7022,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4020 u103 103),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1145,Z4996,Z1145,Z1145⟩,⟨Z1847,Z5745,Z1847,Z1847⟩,⟨(R Z2760 u56 56),(R Z7413 u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u14 Z470 14),Z4402,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1310,(R Z5365 u103 103),Z1310,Z1310⟩,⟨Z2035,Z6756,Z2035,Z2035⟩,⟨(R u60 Z3061 60),Z7506,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1427,(R (R Z5490 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u45 Z2304 45),(R Z6862 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3455,Z7661,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z4869,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5634 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z4074,Z286,Z286⟩,⟨(R u71 Z1184 71),Z5022,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u109 Z1905 109),Z5800,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2806,(R Z7435 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z508 u78 78),Z4452,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,Z5398,Z1342,Z1342⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6789 u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3197,Z7552,Z3197,Z3197⟩⟩,⟨⟨Z926,Z4702,Z926,Z926⟩,⟨Z1456,Z5523,Z1456,Z1456⟩,⟨(R u45 Z2337 45),(R Z6932 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3533,Z7693,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1091,Z4947,Z1091,Z1091⟩,⟨Z1760,(R (R Z5676 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2615 113),Z7243,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z4116,Z366,Z366⟩,⟨Z1222,(R (R Z5052 u56 56) u120 120),Z1222,Z1222⟩,⟨Z1951,(R (R Z5839 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u60 Z2949 60),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z579,(R (R Z4538 u56 56) u120 120),Z579,Z579⟩,⟨Z1359,(R (R Z5427 u56 56) u120 120),Z1359,Z1359⟩,⟨(R Z2158 u44 44),Z6814,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3306,Z7583,Z3306,Z3306⟩⟩,⟨⟨Z967,Z4749,Z967,Z967⟩,⟨(R u93 Z1485 93),(R Z5551 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6954,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3579,(R Z7731 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,⟨Z1124,(R Z4971 u103 103),Z1124,Z1124⟩,⟨(R Z1815 u67 67),(R Z5717 u103 103),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 Z2688 49),Z7280,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u71 Z386 71),Z4330,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R Z1250 u120 120),Z5335,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1973,Z6714,Z1973,Z1973⟩,⟨(R Z2994 u124 124),(R Z7475 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4595,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u75 Z1406 75),Z5458,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2189,(R Z6838 u64 64),Z2189,Z2189⟩,⟨Z3353,Z7618,Z3353,Z3353⟩⟩,⟨⟨Z996,Z4811,Z996,Z996⟩,⟨(R u93 Z1528 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6987,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,Z7755,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u65 Z31 65)⟩,⟨Z1024,Z4849,Z1024,Z1024⟩,⟨Z1650,Z5618,Z1650,Z1650⟩,⟨(R u49 Z2529 49),(R Z7035 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u14 Z256 14),Z4032,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1149,Z5003,Z1149,Z1149⟩,⟨Z1856,(R (R Z5770 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2777,(R Z7417 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z476 14),Z4426,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1321,(R Z5374 u103 103),Z1321,Z1321⟩,⟨Z2043,Z6760,Z2043,Z2043⟩,⟨(R u60 (R Z3076 u44 44) 60),(R (R Z7515 u44 44) u108 108),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4659 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u60 Z1431 60),(R (R Z5499 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3471,(R (R Z7670 u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1041,Z1041⟩,⟨Z1735,(R (R Z5643 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z7214 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4087,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1196 u95 95),Z5027,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1924,(R (R Z5807 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u49 Z2895 49),(R Z7439 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z541 75),Z4470,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1346,(R (R Z5404 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u45 Z2084 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3206 u125 125),(R Z7565 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z931,(R (R Z4716 u56 56) u120 120),Z931,Z931⟩,⟨(R Z1463 u124 124),Z5527,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2357 109),(R Z6936 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3546,(R (R Z7705 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3833,Z158,Z158⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨Z1770,(R Z5685 u103 103),Z1770,Z1770⟩,⟨Z2628,Z7249,Z2628,Z2628⟩⟩,⟨⟨Z370,Z4278,Z370,Z370⟩,⟨Z1228,Z5318,Z1228,Z1228⟩,⟨Z1957,(R (R Z5848 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u60 Z2959 60),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z589 u11 11) u44 44),Z4547,(R (R Z589 u11 11) u44 44),(R (R Z589 u11 11) u44 44)⟩,⟨Z1382,(R Z5435 u103 103),Z1382,Z1382⟩,⟨Z2170,Z6821,Z2170,Z2170⟩,⟨Z3319,(R (R Z7590 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z983 u67 67),Z4788,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨Z2475,(R (R Z6964 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3594,Z7737,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z185,Z3878,Z185,Z185⟩,⟨Z1131,(R (R Z4975 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1821,Z5723,Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z7291 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,Z4346,Z398,Z398⟩,⟨Z1254,Z5341,Z1254,Z1254⟩,⟨Z1983,Z6720,Z1983,Z1983⟩,⟨Z2999,(R (R Z7487 u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z790 14),(R (R Z4607 u56 56) u120 120),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1415,Z5467,Z1415,Z1415⟩,⟨(R (R Z2213 u11 11) u44 44),Z6843,(R (R Z2213 u11 11) u44 44),(R (R Z2213 u11 11) u44 44)⟩,⟨Z3375,Z7635,Z3375,Z3375⟩⟩,⟨⟨Z1000,Z4826,Z1000,Z1000⟩,⟨(R u93 Z1535 93),Z5589,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6995,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,Z7772,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R (R Z7777 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z1005,Z4831,Z1005,Z1005⟩,⟨Z1606,(R (R Z5594 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u67 67),Z3986,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1137,Z4982,Z1137,Z1137⟩,⟨Z1830,Z5732,Z1830,Z1830⟩,⟨Z2742,(R (R (R Z7404 u44 44) u80 80) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4356 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5350,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2001 u7 7),Z6727,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u127 Z3038 127),(R (R Z7494 u44 44) u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z795,(R Z4623 u103 103),Z795,Z795⟩,⟨(R u60 Z1420 60),Z5479,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6851,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3432,(R Z7642 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R (R Z7818 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1030,(R (R Z4855 u56 56) u120 120),Z1030,Z1030⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z5625 u103 103),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2550 113),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4044,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1171 u7 7),(R (R Z5008 u56 56) u120 120),(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R Z1866 u108 108),(R Z5789 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2782 u120 120),(R (R (R Z7427 u44 44) u80 80) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z495,Z4436,Z495,Z495⟩,⟨Z1329,Z5385,Z1329,Z1329⟩,⟨(R Z2055 u56 56),(R Z6782 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3158,(R (R Z7524 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z907,(R (R Z4677 u56 56) u120 120),Z907,Z907⟩,⟨Z1442,Z5511,Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R Z6882 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,Z7679,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1057 29),(R (R Z4894 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1751,(R (R Z5659 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z7229,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z4099,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1206,Z5037,Z1206,Z1206⟩,⟨Z1940,(R Z5821 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2928 113),(R Z7445 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R (R Z4499 u56 56) u120 120),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨Z1352,Z5419,Z1352,Z1352⟩,⟨(R u109 Z2121 109),(R Z6805 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z7572,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z941,Z4740,Z941,Z941⟩,⟨(R u29 Z1470 29),Z5535,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2381 u78 78),(R Z6941 u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3569,(R (R Z7712 u44 44) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z1116,Z4960,Z1116,Z1116⟩,⟨Z1786,(R (R Z5694 u56 56) u120 120),Z1786,Z1786⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7258 u44 44) u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z375 u7 7),(R (R Z4300 u56 56) u120 120),(R Z375 u7 7),(R Z375 u7 7)⟩,⟨Z1235,Z5328,Z1235,Z1235⟩,⟨Z1965,Z6055,Z1965,Z1965⟩,⟨Z2978,(R (R Z7467 u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u75 Z599 75),Z4572,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u75 Z1389 75),Z5441,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2182,Z6829,Z2182,Z2182⟩,⟨Z3333,Z7606,Z3333,Z3333⟩⟩,⟨⟨Z989,Z4794,Z989,Z989⟩,⟨(R u29 Z1505 29),Z5566,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R (R Z6975 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3616,Z7745,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u65 Z20 65)⟩,⟨Z1009,Z4839,Z1009,Z1009⟩,⟨(R Z1629 u64 64),Z5603,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2522,(R (R Z7017 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z4993,Z1142,Z1142⟩,⟨(R Z1839 u44 44),Z5738,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2757 u56 56),(R (R Z7410 u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨Z1304,(R (R Z5359 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2031,Z6753,Z2031,Z2031⟩,⟨(R Z3049 u124 124),(R Z7500 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1424,(R Z5486 u103 103),Z1424,Z1424⟩,⟨(R u45 Z2300 45),Z6857,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3451,(R (R Z7653 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R (R Z7830 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1034,Z4862,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5630 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z4066,Z277,Z277⟩,⟨(R u71 Z1177 71),Z5016,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R Z1870 u108 108),Z5796,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2786 u120 120),(R Z7432 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z505,Z4446,Z505,Z505⟩,⟨Z1336,(R Z5392 u103 103),Z1336,Z1336⟩,⟨Z2074,(R (R (R Z6786 u44 44) u80 80) u108 108),Z2074,Z2074⟩,⟨Z3183,(R (R Z7546 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z922,(R (R Z4694 u56 56) u120 120),Z922,Z922⟩,⟨Z1450,Z5519,Z1450,Z1450⟩,⟨(R u45 Z2334 45),Z6911,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3527,Z7689,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4941,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z5673,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z7235,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,(R (R Z4107 u56 56) u120 120),Z353,Z353⟩,⟨Z1213,Z5045,Z1213,Z1213⟩,⟨Z1947,(R Z5830 u103 103),Z1947,Z1947⟩,⟨(R Z2942 u125 125),(R Z7449 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z565,Z4530,Z565,Z565⟩,⟨Z1356,Z5424,Z1356,Z1356⟩,⟨Z2145,(R (R Z6811 u44 44) u108 108),Z2145,Z2145⟩,⟨(R u127 Z3293 127),Z7580,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z957,Z4744,Z957,Z957⟩,⟨(R u29 Z1476 29),(R Z5543 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2435,Z6948,Z2435,Z2435⟩,⟨Z3575,Z7719,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z1120,Z4967,Z1120,Z1120⟩,⟨(R Z1812 u103 103),(R (R Z5703 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7273 u44 44) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z382 71),Z4320,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1244,(R Z5332 u103 103),Z1244,Z1244⟩,⟨Z1970,Z6451,Z1970,Z1970⟩,⟨Z2991,(R (R (R Z7471 u44 44) u80 80) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4582,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u75 Z1396 75),(R (R Z5450 u56 56) u120 120),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2186 u108 108),Z6833,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,(R Z7611 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z993,(R Z4805 u103 103),Z993,Z993⟩,⟨(R u29 Z1509 29),Z5572,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6984,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R (R Z7750 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R (R Z7799 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1021,Z4844,Z1021,Z1021⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨(R u49 Z2526 49),(R Z7026 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4023,Z247,Z247⟩,⟨Z1146,Z4997,Z1146,Z1146⟩,⟨Z1848,(R (R Z5748 u56 56) u120 120),Z1848,Z1848⟩,⟨Z2768,(R Z7414 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z471 14),Z4404,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1315,Z5366,Z1315,Z1315⟩,⟨Z2037,(R (R Z6757 u44 44) u108 108),Z2037,Z2037⟩,⟨(R u60 Z3067 60),Z7509,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4651,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1428 60),Z5494,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2306 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3456,Z7664,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R (R Z4872 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z7209,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z4076,Z289,Z289⟩,⟨(R u71 Z1186 71),Z5023,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u109 Z1906 109),Z5802,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u127 Z2828 127),(R Z7436 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4453 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1343,(R (R Z5399 u56 56) u120 120),Z1343,Z1343⟩,⟨(R (R Z2080 u103 103) u120 120),Z6793,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3198,Z7554,Z3198,Z3198⟩⟩,⟨⟨Z927,Z4704,Z927,Z927⟩,⟨Z1460,(R Z5524 u103 103),Z1460,Z1460⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6933 u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3536,Z7697,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3817,Z146,Z146⟩,⟨Z1095,(R (R Z4948 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1761,Z5678,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z7244,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z367,Z4254,Z367,Z367⟩,⟨(R Z1224 u56 56),Z5315,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1953,Z5841,Z1953,Z1953⟩,⟨(R u60 Z2950 60),(R Z7455 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z582,(R (R Z4539 u56 56) u120 120),Z582,Z582⟩,⟨Z1360,Z5429,Z1360,Z1360⟩,⟨(R Z2159 u44 44),Z6815,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7584,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z969,Z4784,Z969,Z969⟩,⟨(R u93 Z1486 93),Z5553,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2459 u64 64),Z6956,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1125,Z4972,Z1125,Z1125⟩,⟨(R (R Z1817 u67 67) u103 103),Z5718,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u113 Z2708 113),(R Z7282 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u71 Z389 71),(R Z4338 u103 103),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R Z1251 u120 120),(R (R Z5336 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1974,(R Z6716 u80 80),Z1974,Z1974⟩,⟨(R Z2995 u124 124),(R (R Z7478 u64 64) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4596,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1408 u95 95),Z5459,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R Z2210 u44 44),Z6840,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3355,(R Z7622 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z997,Z4819,Z997,Z997⟩,⟨(R u93 Z1530 93),Z5579,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),Z6988,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R (R Z7769 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,Z7803,(R u65 Z32 65)⟩,⟨Z1025,Z4850,Z1025,Z1025⟩,⟨(R (R Z1653 u80 80) u95 95),Z5619,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u49 Z2530 49),(R Z7188 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4034 u56 56) u120 120),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1155,(R Z5004 u103 103),Z1155,Z1155⟩,⟨Z1857,Z5772,Z1857,Z1857⟩,⟨Z2778,(R (R Z7422 u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z478 14),Z4430,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1322,Z5377,Z1322,Z1322⟩,⟨Z2045,Z6761,Z2045,Z2045⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7516,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4660 u56 56) u120 120),Z883,Z883⟩,⟨(R u60 Z1432 60),Z5501,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3488,(R (R Z7671 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z4881 u103 103),Z1042,Z1042⟩,⟨Z1736,(R (R Z5648 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z7215,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z296,(R Z4091 u103 103),Z296,Z296⟩,⟨Z1201,(R Z5029 u103 103),Z1201,Z1201⟩,⟨Z1931,Z5809,Z1931,Z1931⟩,⟨(R u49 Z2902 49),(R Z7440 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u75 Z542 75),Z4487,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1347,(R (R Z5408 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u45 Z2095 45),Z6800,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3207 u125 125),Z7567,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z932,Z4736,Z932,Z932⟩,⟨(R Z1464 u124 124),(R (R Z5528 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2358 109),(R Z6937 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3547,Z7707,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨Z1107,Z4955,Z1107,Z1107⟩,⟨Z1773,Z5687,Z1773,Z1773⟩,⟨(R u60 Z2648 60),(R (R Z7250 u44 44) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z371,Z4294,Z371,Z371⟩,⟨Z1229,Z5321,Z1229,Z1229⟩,⟨Z1960,(R (R Z5853 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u60 Z2961 60),(R Z7462 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z590 u11 11) u44 44),Z4556,(R (R Z590 u11 11) u44 44),(R (R Z590 u11 11) u44 44)⟩,⟨(R Z1383 u11 11),Z5436,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2171,(R (R Z6822 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3320,Z7591,Z3320,Z3320⟩⟩,⟨⟨Z984,Z4789,Z984,Z984⟩,⟨(R u29 Z1501 29),(R Z5559 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),Z6965,(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,⟨Z3596,Z7738,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z186,Z3879,Z186,Z186⟩,⟨Z1132,Z4977,Z1132,Z1132⟩,⟨Z1822,(R Z5725 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z7398 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4350,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),(R Z5344 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1989,Z6723,Z1989,Z1989⟩,⟨(R u60 Z3003 60),Z7489,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u14 Z791 14),(R (R Z4608 u56 56) u120 120),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1416,(R (R Z5469 u56 56) u120 120),Z1416,Z1416⟩,⟨(R (R Z2214 u11 11) u44 44),Z6844,(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,⟨Z3393,(R (R Z7636 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z1001,Z4827,Z1001,Z1001⟩,⟨(R Z1552 u78 78),(R Z5590 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2514 113),Z7001,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3652,Z7773,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R (R Z7778 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z1006,(R (R Z4834 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1623,Z5599,Z1623,Z1623⟩,⟨(R u113 Z2519 113),Z7011,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z191 u67 67),Z3990,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1138,Z4986,Z1138,Z1138⟩,⟨Z1831,Z5733,Z1831,Z1831⟩,⟨Z2751,(R Z7405 u80 80),Z2751,Z2751⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4362,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u93 Z1287 93),Z5352,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2002 u7 7),(R Z6730 u64 64),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R u127 Z3042 127),Z7495,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z796,(R Z4627 u103 103),Z796,Z796⟩,⟨Z1421,(R Z5481 u103 103),Z1421,Z1421⟩,⟨(R u45 Z2297 45),Z6852,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R (R Z7820 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1031,Z4857,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5626 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7196 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4058,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1172 u7 7),Z5010,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1867,(R Z5790 u103 103),Z1867,Z1867⟩,⟨(R Z2783 u120 120),(R Z7428 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z499,(R Z4439 u103 103),Z499,Z499⟩,⟨Z1330,(R (R Z5386 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2067,(R Z6783 u80 80),Z2067,Z2067⟩,⟨(R Z3180 u64 64),(R (R Z7532 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z908,(R (R Z4679 u56 56) u120 120),Z908,Z908⟩,⟨Z1444,Z5515,Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R Z6902 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,(R Z7686 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R (R Z4899 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,(R (R Z5668 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R (R Z7231 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4102,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1207,(R (R Z5038 u56 56) u120 120),Z1207,Z1207⟩,⟨Z1943,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2933 113),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4506,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1353,Z5421,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z6806,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z7575,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z953,Z4741,Z953,Z953⟩,⟨(R u29 Z1472 29),Z5537,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),(R Z6943 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3570,(R (R Z7715 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z1117,Z4961,Z1117,Z1117⟩,⟨Z1788,Z5696,Z1788,Z1788⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7265 u44 44) u108 108),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z377 u7 7),Z4306,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1238,Z5329,Z1238,Z1238⟩,⟨Z1966,(R Z6303 u80 80),Z1966,Z1966⟩,⟨Z2979,(R (R (R Z7468 u44 44) u80 80) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z605,(R (R Z4574 u56 56) u120 120),Z605,Z605⟩,⟨Z1390,Z5445,Z1390,Z1390⟩,⟨(R Z2183 u108 108),Z6830,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3335,Z7607,Z3335,Z3335⟩⟩,⟨⟨Z990,(R (R Z4795 u56 56) u120 120),Z990,Z990⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5567,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2493 49),Z6976,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3617,(R Z7747 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7783,(R u65 Z21 65)⟩,⟨Z1018,Z4840,Z1018,Z1018⟩,⟨(R Z1630 u64 64),(R (R Z5604 u56 56) u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,(R Z4994 u103 103),Z1143,Z1143⟩,⟨(R Z1840 u44 44),(R (R Z5739 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2758 u56 56),(R Z7411 u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u14 Z460 14),Z4378,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1307,Z5363,Z1307,Z1307⟩,⟨Z2032,Z6754,Z2032,Z2032⟩,⟨(R u60 Z3054 60),Z7501,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1425,Z5488,Z1425,Z1425⟩,⟨(R u45 Z2302 45),Z6858,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3452,Z7654,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R Z7841 u64 64),(R u1 Z42 1)⟩,⟨Z1035,(R (R Z4864 u56 56) u120 120),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5632,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z7202,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z4070,Z283,Z283⟩,⟨(R u71 Z1180 71),(R (R Z5017 u56 56) u120 120),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1871,Z5797,Z1871,Z1871⟩,⟨Z2787,(R (R Z7433 u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z506 u78 78),Z4447,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1337,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1337,Z1337⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6787 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3195,(R (R Z7547 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z923,(R (R Z4695 u56 56) u120 120),Z923,Z923⟩,⟨Z1451,Z5521,Z1451,Z1451⟩,⟨(R u45 Z2335 45),Z6912,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3528,(R (R Z7690 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4942,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1758,Z5674,Z1758,Z1758⟩,⟨(R u113 Z2613 113),(R Z7237 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z364,(R (R Z4108 u56 56) u120 120),Z364,Z364⟩,⟨Z1215,(R (R Z5047 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1948,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1948,Z1948⟩,⟨Z2946,(R (R Z7452 u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z576,Z4534,Z576,Z576⟩,⟨Z1357,Z5425,Z1357,Z1357⟩,⟨Z2156,Z6812,Z2156,Z2156⟩,⟨(R u127 Z3294 127),(R (R Z7581 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z959,Z4746,Z959,Z959⟩,⟨(R u29 Z1477 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6952 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3577,Z7724,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,⟨Z1121,Z4968,Z1121,Z1121⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5713 u56 56) u120 120),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7275 u44 44) u108 108),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z383 71),Z4322,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1248,Z5333,Z1248,Z1248⟩,⟨Z1971,Z6503,Z1971,Z1971⟩,⟨Z2992,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4584,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨Z1401,Z5455,Z1401,Z1401⟩,⟨Z2187,Z6834,Z2187,Z2187⟩,⟨Z3351,(R (R Z7612 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z994,Z4806,Z994,Z994⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5573 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2507 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R (R Z7751 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R (R Z7800 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1022,(R (R Z4845 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1645,(R (R Z5613 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2527 49),Z7028,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u14 Z249 14),Z4024,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1147,(R (R Z4998 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1850,(R (R Z5757 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2769,(R Z7415 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4406 u56 56) u120 120),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1316,Z5368,Z1316,Z1316⟩,⟨Z2039,Z6758,Z2039,Z2039⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7511 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1429 60),(R (R Z5495 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2307 45),(R (R Z6864 u44 44) u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3458,(R (R Z7667 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z4874,Z1039,Z1039⟩,⟨Z1712,Z5638,Z1712,Z1712⟩,⟨Z2575,Z7210,Z2575,Z2575⟩⟩,⟨⟨Z292,Z4078,Z292,Z292⟩,⟨(R u71 Z1190 71),Z5024,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u109 Z1917 109),(R (R Z5803 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 Z2831 127),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4454 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1344,Z5401,Z1344,Z1344⟩,⟨(R (R Z2081 u103 103) u120 120),Z6794,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3199,(R Z7556 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z929,(R (R Z4714 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1461 u124 124),Z5525,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6934 u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3540,(R (R Z7698 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z149,Z3823,Z149,Z149⟩,⟨Z1101,Z4950,Z1101,Z1101⟩,⟨Z1762,(R Z5680 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z7245,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z368,Z4262,Z368,Z368⟩,⟨(R Z1226 u56 56),Z5316,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1954,(R (R Z5843 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u60 Z2957 60),(R Z7457 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R (R Z4540 u56 56) u120 120),(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R Z2160 u44 44),(R Z6817 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3317,Z7586,Z3317,Z3317⟩⟩,⟨⟨Z971,Z4786,Z971,Z971⟩,⟨(R u93 Z1493 93),Z5554,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6959,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3591,(R (R Z7734 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z183,Z3876,Z183,Z183⟩,⟨Z1127,Z4973,Z1127,Z1127⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z7284,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,Z4342,Z391,Z391⟩,⟨(R Z1252 u120 120),Z5338,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1975,Z6718,Z1975,Z1975⟩,⟨(R Z2996 u124 124),(R Z7480 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z788 14),Z4599,(R u14 Z788 14),(R u14 Z788 14)⟩,⟨Z1413,(R (R Z5460 u56 56) u120 120),Z1413,Z1413⟩,⟨(R (R Z2211 u11 11) u44 44),(R (R Z6841 u44 44) u108 108),(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,⟨Z3357,Z7630,Z3357,Z3357⟩⟩,⟨⟨Z998,(R (R Z4822 u56 56) u120 120),Z998,Z998⟩,⟨(R u93 Z1531 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6989,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,Z7770,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3718,Z7808,(R (R u65 Z34 65) u67 67)⟩,⟨Z1026,(R Z4851 u103 103),Z1026,Z1026⟩,⟨(R Z1654 u95 95),Z5620,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u49 Z2531 49),(R Z7190 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4035 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1161,Z5005,Z1161,Z1161⟩,⟨Z1860,(R (R Z5775 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2779,(R Z7423 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z483,Z4432,Z483,Z483⟩,⟨Z1323,(R (R Z5378 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2048,(R Z6779 u80 80),Z2048,Z2048⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7517,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z894,Z4666,Z894,Z894⟩,⟨(R u60 Z1433 60),(R (R Z5504 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),Z6869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3489,(R (R (R Z7672 u44 44) u64 64) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z4885 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5654,Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z7216,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4094,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1202,(R Z5030 u103 103),Z1202,Z1202⟩,⟨Z1934,(R (R Z5812 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2916,(R Z7441 u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4494,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨Z1348,Z5410,Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6801,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3208 u125 125),Z7568,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z933,Z4737,Z933,Z933⟩,⟨(R Z1465 u124 124),Z5530,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2360 109),(R Z6938 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,Z7708,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨Z1108,Z4956,Z1108,Z1108⟩,⟨Z1774,Z5688,Z1774,Z1774⟩,⟨(R Z2651 u56 56),Z7253,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z372,Z4296,Z372,Z372⟩,⟨Z1230,Z5322,Z1230,Z1230⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨(R u60 Z2962 60),(R Z7463 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4560 u103 103),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1384 u11 11),Z5437,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨Z2172,Z6823,Z2172,Z2172⟩,⟨Z3325,(R (R Z7598 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z985 u67 67),Z4790,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u29 Z1502 29),(R Z5560 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),Z6971,(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,⟨Z3613,(R (R Z7741 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,⟨Z1133,Z4979,Z1133,Z1133⟩,⟨Z1824,(R Z5726 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2726 113),(R Z7399 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,(R (R Z4353 u56 56) u120 120),Z406,Z406⟩,⟨(R u29 Z1266 29),Z5345,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1998,(R (R Z6724 u44 44) u108 108),Z1998,Z1998⟩,⟨(R u60 Z3008 60),Z7490,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u14 Z792 14),Z4614,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u60 Z1417 60),Z5475,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u75 Z2230 75),Z6845,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3395,Z7637,Z3395,Z3395⟩⟩,⟨⟨Z1002,Z4828,Z1002,Z1002⟩,⟨(R u29 Z1554 29),Z5591,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3656,Z7774,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R (R Z7779 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z1007,Z4836,Z1007,Z1007⟩,⟨Z1627,Z5601,Z1627,Z1627⟩,⟨(R u113 Z2520 113),(R Z7015 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z192 u67 67),Z3998,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1139,(R (R Z4987 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1834,(R (R Z5734 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2754,(R Z7406 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4364,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u93 Z1292 93),Z5354,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2003 u7 7),Z6750,(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨(R u127 Z3043 127),Z7496,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z797,(R Z4628 u103 103),Z797,Z797⟩,⟨(R u60 Z1422 60),(R Z5482 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2298 45),Z6853,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3434,(R (R Z7645 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z7821 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1032,Z4859,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7197 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,Z4062,Z270,Z270⟩,⟨(R Z1173 u7 7),Z5012,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z1868 u108 108),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2784 u120 120),(R Z7429 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z500,Z4442,Z500,Z500⟩,⟨Z1333,Z5388,Z1333,Z1333⟩,⟨Z2069,(R Z6784 u80 80),Z2069,Z2069⟩,⟨(R Z3181 u64 64),Z7533,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z920,Z4686,Z920,Z920⟩,⟨Z1445,Z5516,Z1445,Z1445⟩,⟨(R u45 Z2332 45),Z6906,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3498,(R Z7687 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4939,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z7232,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z4104,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨Z1209,Z5040,Z1209,Z1209⟩,⟨Z1945,(R Z5826 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2934 113),(R Z7447 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4526,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨Z2133,Z6807,Z2133,Z2133⟩,⟨(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z7577 u64 64),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z954,Z4742,Z954,Z954⟩,⟨(R u29 Z1473 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),(R (R Z6945 u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3572,(R (R Z7716 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z166,Z3863,Z166,Z166⟩,⟨Z1118,(R (R Z4962 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1789,(R (R Z5698 u56 56) u120 120),Z1789,Z1789⟩,⟨(R Z2677 u120 120),Z7267,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z378 u7 7),Z4314,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1239,Z5330,Z1239,Z1239⟩,⟨Z1967,(R Z6307 u80 80),Z1967,Z1967⟩,⟨Z2989,(R (R (R Z7469 u44 44) u80 80) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4575 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u75 Z1394 75),Z5448,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2184 u108 108),Z6831,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3337,Z7609,Z3337,Z3337⟩⟩,⟨⟨Z991,Z4797,Z991,Z991⟩,⟨(R u29 Z1507 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z6977,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3618,(R (R Z7748 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R (R Z7797 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z1019,(R Z4841 u103 103),Z1019,Z1019⟩,⟨(R Z1631 u64 64),Z5606,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4012,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1144,Z4995,Z1144,Z1144⟩,⟨Z1845,(R (R Z5743 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2759,(R Z7412 u80 80),Z2759,Z2759⟩⟩,⟨⟨(R u14 Z465 14),Z4395,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1309,Z5364,Z1309,Z1309⟩,⟨Z2034,Z6755,Z2034,Z2034⟩,⟨(R u60 Z3056 60),(R (R Z7505 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4642 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u60 Z1426 60),Z5489,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),Z6860,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3454,(R (R Z7660 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7847 u64 64),(R u1 Z43 1)⟩,⟨Z1036,Z4866,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z7203,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z4072,Z285,Z285⟩,⟨Z1181,Z5019,Z1181,Z1181⟩,⟨(R u45 Z1873 45),(R (R Z5798 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2803,(R Z7434 u80 80),Z2803,Z2803⟩⟩,⟨⟨(R Z507 u78 78),Z4450,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨(R Z2078 u103 103),(R Z6788 u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3196,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z924,(R (R Z4696 u56 56) u120 120),Z924,Z924⟩,⟨Z1453,Z5522,Z1453,Z1453⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6914,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3531,Z7691,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z4945,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1759,Z5675,Z1759,Z1759⟩,⟨(R u113 Z2614 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z4114,Z365,Z365⟩,⟨Z1218,Z5049,Z1218,Z1218⟩,⟨Z1950,Z5838,Z1950,Z1950⟩,⟨(R u60 Z2947 60),(R Z7453 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z577,Z4536,Z577,Z577⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨(R Z2157 u44 44),Z6813,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3300 127),Z7582,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z960,(R (R Z4747 u56 56) u120 120),Z960,Z960⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5549,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2457 u44 44),Z6953,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3578,(R Z7726 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z180,Z3873,Z180,Z180⟩,⟨Z1122,Z4970,Z1122,Z1122⟩,⟨(R (R Z1814 u67 67) u103 103),Z5715,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u49 Z2682 49),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u71 Z385 71),Z4326,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R Z1249 u120 120),Z5334,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1972,(R (R (R Z6651 u44 44) u64 64) u108 108),Z1972,Z1972⟩,⟨(R Z2993 u124 124),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),(R Z4591 u103 103),(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u75 Z1402 75),(R Z5456 u103 103),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R Z2188 u108 108),Z6835,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z995,(R (R Z4809 u56 56) u120 120),Z995,Z995⟩,⟨(R u93 Z1527 93),Z5575,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6986,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R (R Z7752 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R (R Z7801 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1023,Z4847,Z1023,Z1023⟩,⟨Z1647,(R Z5617 u103 103),Z1647,Z1647⟩,⟨(R u49 Z2528 49),(R Z7030 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z255 14),Z4030,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1148,Z5002,Z1148,Z1148⟩,⟨Z1854,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1854,Z1854⟩,⟨Z2770,(R (R (R Z7416 u44 44) u80 80) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z475,Z4422,Z475,Z475⟩,⟨Z1317,(R (R Z5369 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2041,Z6759,Z2041,Z2041⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7513,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4658 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1430,Z5497,Z1430,Z1430⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6865 u44 44) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3470,(R (R Z7668 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1040,(R Z4876 u103 103),Z1040,Z1040⟩,⟨Z1723,(R (R Z5639 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z7212,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4084,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1193 71),(R (R Z5025 u56 56) u120 120),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z1920 u103 103),Z5805,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7438 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4462,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1345,Z5403,Z1345,Z1345⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨(R Z3205 u125 125),Z7558,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z930,(R (R Z4715 u56 56) u120 120),Z930,Z930⟩,⟨(R Z1462 u124 124),Z5526,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2356 109),(R Z6935 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3545,Z7699,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z154,Z3830,Z154,Z154⟩,⟨Z1102,Z4952,Z1102,Z1102⟩,⟨Z1763,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1763,Z1763⟩,⟨Z2626,Z7248,Z2626,Z2626⟩⟩,⟨⟨Z369,Z4276,Z369,Z369⟩,⟨(R Z1227 u56 56),Z5317,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1956,Z5845,Z1956,Z1956⟩,⟨(R u60 Z2958 60),(R Z7459 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z588 u11 11) u44 44),Z4546,(R (R Z588 u11 11) u44 44),(R (R Z588 u11 11) u44 44)⟩,⟨(R Z1381 u11 11),Z5434,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2162 u44 44),Z6818,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3318,(R Z7587 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z980,Z4787,Z980,Z980⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z5555 u56 56) u120 120),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6960,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3593,Z7736,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z184,Z3877,Z184,Z184⟩,⟨Z1128,Z4974,Z1128,Z1128⟩,⟨Z1819,(R (R Z5721 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z7290,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,Z4343,Z392,Z392⟩,⟨(R Z1253 u120 120),Z5340,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1976,Z6719,Z1976,Z1976⟩,⟨(R Z2998 u124 124),(R (R Z7482 u64 64) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z789 14),(R (R Z4606 u56 56) u120 120),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1414,Z5462,Z1414,Z1414⟩,⟨(R (R Z2212 u11 11) u44 44),Z6842,(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,⟨Z3359,Z7634,Z3359,Z3359⟩⟩,⟨⟨Z999,Z4824,Z999,Z999⟩,⟨(R u93 Z1533 93),Z5587,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,Z7771,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z7809,Z35⟩,⟨Z1027,Z4852,Z1027,Z1027⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z5621 u56 56) u120 120),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u49 Z2532 49),(R Z7191 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4036 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1169 u7 7),Z5006,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1863,(R (R Z5779 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2780,(R Z7425 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z488,Z4433,Z488,Z488⟩,⟨Z1327,Z5380,Z1327,Z1327⟩,⟨(R Z2051 u56 56),(R Z6780 u80 80),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7518,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z905,Z4667,Z905,Z905⟩,⟨Z1440,Z5509,Z1440,Z1440⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z6870,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),Z4887,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1749,(R Z5655 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R (R Z7220 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4095,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1203,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1203,Z1203⟩,⟨Z1936,(R Z5817 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2921 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4496,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨Z1349,(R (R Z5413 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z6802,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3209 u125 125),Z7570,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z934,Z4738,Z934,Z934⟩,⟨(R u29 Z1468 29),Z5533,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3564,Z7709,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨Z1111,(R Z4958 u103 103),Z1111,Z1111⟩,⟨Z1782,(R (R Z5689 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2664,Z7254,Z2664,Z2664⟩⟩,⟨⟨Z373,(R (R Z4298 u56 56) u120 120),Z373,Z373⟩,⟨Z1232,(R (R Z5323 u56 56) u120 120),Z1232,Z1232⟩,⟨Z1963,(R (R Z5858 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2965,(R Z7464 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z593 75),Z4563,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R Z1385 u11 11),Z5438,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2179,Z6826,Z2179,Z2179⟩,⟨Z3328,Z7599,Z3328,Z3328⟩⟩,⟨⟨(R Z986 u67 67),(R Z4791 u103 103),(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6973,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3614,Z7742,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3974,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1134,Z4980,Z1134,Z1134⟩,⟨Z1825,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1825,Z1825⟩,⟨(R Z2731 u125 125),(R Z7400 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4354 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1267 29),Z5347,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1999 u7 7),Z6725,(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R u60 Z3009 60),Z7491,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u14 Z793 14),Z4615,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1418,Z5476,Z1418,Z1418⟩,⟨(R u75 Z2231 75),Z6848,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3399,Z7638,Z3399,Z3399⟩⟩,⟨⟨Z1003,Z4829,Z1003,Z1003⟩,⟨(R u29 Z1555 29),Z5592,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z7003,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3671,(R Z7775 u64 64),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37556 ok37556)
