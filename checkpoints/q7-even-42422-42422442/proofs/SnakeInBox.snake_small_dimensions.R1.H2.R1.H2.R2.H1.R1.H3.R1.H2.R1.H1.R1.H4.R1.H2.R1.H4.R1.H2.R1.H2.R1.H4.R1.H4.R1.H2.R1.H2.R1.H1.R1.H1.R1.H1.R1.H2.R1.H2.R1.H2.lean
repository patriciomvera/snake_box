import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040507) (lf 108860778528776) (lf 57349)) (node (lf 119307280507017) (lf 900814494413422636) (lf 8707908129171172032550) (lf 119307280507017)) (node (lf 1466523) (lf 92369580965918) (lf 1466523) (lf 1466523)) (node (lf 977398781112287384) (lf 891797947497889800) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 13355901063) (lf 3490077) (lf 6051198666989325418510) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 14362894422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295834821) (lf 12886278208) (lf 14295834821) (lf 14295834821)) (node (lf 843877) (lf 1098963530759962638) (lf 843877) (lf 843877))) (node (node (lf 25840603766799) (lf 3539285) (lf 828743700665794580) (lf 25840603766799)) (node (lf 3154436111) (lf 9297942718657935556624) (lf 3154436111) (lf 3154436111)) (node (lf 15906463885) (lf 8855301942174068244526) (lf 15906463885) (lf 15906463885)) (node (lf 16577781927) (lf 16846225512) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 1080943082922598416) (lf 108863999754296) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 8264952076524132401176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 105561572622400) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407344877742) (lf 1130538759554515012) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 8707691939896383438856) (lf 1597575)) (node (lf 1302683) (lf 95668451393582) (lf 8781713129760258621496) (lf 1302683)) (node (lf 12953559213) (lf 864777998329970718) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1130484879725854732) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111943) (lf 3227943) (lf 129751902421006) (lf 110512261111943)) (node (lf 127005875364007) (lf 138546921832515) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 1008923975550238806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990887) (lf 85222083919892) (lf 1990887) (lf 1990887))) (node (node (lf 6420178585566483398790) (lf 3514795) (lf 101165136543766) (lf 6420178585566483398790)) (node (lf 4362461229) (lf 954842291477528592) (lf 4362461229) (lf 4362461229)) (node (lf 44535523106831) (lf 117659421818926) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789159081) (lf 1071946881670430756) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 30238650343447) (lf 900803493190197272) (lf 118760544075846) (lf 30238650343447)) (node (lf 135802102669463) (lf 9298239960631389061144) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 131954818023496) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 138004279394384) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1062924286098538504) (lf 4630683653)) (node (lf 34636696838159) (lf 100066497904694) (lf 1044943972181082182) (lf 34636696838159)) (node (lf 4228243487) (lf 138549069316126) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 1130531059214909452) (lf 16980386013) (lf 16980386013))) (node (node (lf 1138699) (lf 3211577) (lf 7305739393590442262542) (lf 1138699)) (node (lf 828755251310133384) (lf 85771570872336) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852101) (lf 783720901618548780) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 1130504671606538262) (lf 7315693605) (lf 7315693605))) (node (node (lf 5435957257) (lf 3342703) (lf 9076536757075279380502) (lf 5435957257)) (node (lf 12282405043) (lf 7084252369413516525592) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 1008905279020580916) (lf 62127843385361) (lf 62127843385361)) (node (lf 13429788193594314407980) (lf 1098969578946330662) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 100615985488019) (lf 1080949679992627228) (lf 129757942218856) (lf 100615985488019)) (node (lf 1405154423445291032) (lf 7379472334386467536924) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 122609976533143) (lf 131955623329876) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056519836713138) (lf 1130534363923857512) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 101164465455116) (lf 2617319431)) (node (lf 1351843) (lf 109959619084355) (lf 1099005860212703312) (lf 1351843)) (node (lf 12953567416) (lf 1080959579355742254) (lf 12953567416) (lf 12953567416)) (node (lf 8523604047) (lf 747682759824424974) (lf 8523604047) (lf 8523604047))) (node (node (lf 9731940491) (lf 3260743) (lf 82473304375316) (lf 9731940491)) (node (lf 3020201997) (lf 92368641441808) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125705) (lf 9298239971626505338924) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986815079) (lf 1107970730551590934) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465171) (lf 3539325) (lf 107763145932836) (lf 29139004465171)) (node (lf 101716973740181) (lf 963862689435271192) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 116560447045686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 1130537659237564472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 31337759301641) (lf 94569275613228) (lf 7969885242734605287460) (lf 31337759301641)) (node (lf 864792845495894168) (lf 8855392004271011168284) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 53332287332377) (lf 698134917183275016) (lf 53332287332377) (lf 53332287332377)) (node (lf 1103514964915290292) (lf 6789041405042750504968) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 155655) (lf 2056427) (lf 129751499767816) (lf 155655)) (node (lf 119309428007061) (lf 11544059948) (lf 7305793459875714990136) (lf 119309428007061)) (node (lf 2056347) (lf 7379481342685233922078) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1130522262853320712) (lf 778323) (lf 778323))) (node (node (lf 40133852274697) (lf 3440927) (lf 7305586271203111387150) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 15033720928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295801989) (lf 963880282695057480) (lf 14295801989) (lf 14295801989)) (node (lf 876647) (lf 1130485979774369812) (lf 876647) (lf 876647))) (node (node (lf 25840603750407) (lf 3473751) (lf 891794095449096212) (lf 25840603750407)) (node (lf 96218744414351) (lf 98965710602256) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611341) (lf 8855337970971087274030) (lf 15906611341) (lf 15906611341)) (node (lf 62129454227529) (lf 16846323828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516339626117) (lf 10939924496) (lf 129754720993336) (lf 99516339626117)) (node (lf 34638441930791) (lf 7822284261949826400280) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 963875881829974080) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211053) (lf 1130522267014070342) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1335443) (lf 8523751521) (lf 8560172030501967134728) (lf 1335443)) (node (lf 10478020865789331144716) (lf 12080930868) (lf 9002902928456405270596) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 1080950779504345118) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 747682759690207244) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325701) (lf 3457325) (lf 6125057700878335901710) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 756688309945827344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 15033761888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 1130531059751780372) (lf 1925315) (lf 1925315))) (node (node (lf 783713206245908614) (lf 3211625) (lf 118757322850326) (lf 783713206245908614)) (node (lf 7583834159) (lf 116557896908816) (lf 7583834159) (lf 7583834159)) (node (lf 61028197523471) (lf 1080959576537169966) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080992019110232232) (lf 1130511269750145062) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47830836371475) (lf 13087473688) (lf 134153707094086) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 1134990677437808664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 14227767374) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 134150821412944) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 8560262102494514708488) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 13087801408) (lf 1107994367903793222) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 864785697729937452) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1130537656284774412) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476770955) (lf 3506491) (lf 882783597659455502) (lf 11476770955)) (node (lf 1044936279962452104) (lf 7084261372214724771856) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 8855301941074556616748) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724123619464) (lf 3309941) (lf 9076626829067826954262) (lf 79724123619464)) (node (lf 16308953267) (lf 6420178589958019465240) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078771728) (lf 117659824472116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057873069) (lf 882806692436803640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782210711) (lf 1134996726765027356) (lf 135255768875116) (lf 118209782210711)) (node (lf 101717107974297) (lf 7084360458003596869660) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571222) (lf 131955757547606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 1130538761970434152) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4764852231) (lf 3490067) (lf 129751768203276) (lf 4764852231)) (node (lf 1351717) (lf 131948912164931) (lf 1099009158747635792) (lf 1351717)) (node (lf 614467) (lf 954862088324022324) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 882790748645785614) (lf 15101321375) (lf 15101321375))) (node (node (lf 86321394720901) (lf 3457353) (lf 91269397528596) (lf 86321394720901)) (node (lf 95119232770189) (lf 774698305979777040) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1135001672554086444) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 16845684774) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3244417) (lf 127554355527716) (lf 46732801155093)) (node (lf 103916265447573) (lf 1134999475275661336) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 9298122883533751631926) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856700463) (lf 107762542051396) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48929945329673) (lf 98967322124340) (lf 9002902910864219226148) (lf 48929945329673)) (node (lf 417835) (lf 123155772080156) (lf 417835) (lf 417835)) (node (lf 12691792317210304249880) (lf 698139315229851656) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 69826975031351) (lf 81372987424776) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 8707601867903835865096) (lf 1106053)) (node (lf 972878684850667668) (lf 878307492130979886) (lf 891813886658396216) (lf 972878684850667668)) (node (lf 4362575917) (lf 9297942726354516951070) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1071941932593037320) (lf 1827037) (lf 1827037))) (node (node (lf 9740205143286557491204) (lf 3178789) (lf 90169483231246) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 16107044931) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848834) (lf 1376334) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942187) (lf 747682760227078164) (lf 942187) (lf 942187))) (node (node (lf 81605370723245044590043142) (lf 3277145) (lf 1107966880113098772) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 864770298527350800) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137682572) (lf 1008901980485697582) (lf 129757137682572) (lf 129757137682572)) (node (lf 1621353597059760200) (lf 16846340214) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822122132367603810436) (lf 89619862372368) (lf 108864805060676) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 10201186328) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 12885934144) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211025) (lf 1071965573368102982) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 872488965) (lf 8389533761) (lf 891787498379329544) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 98966986276916) (lf 1062957271447371844) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 116558836432926) (lf 16980091037) (lf 16980091037)) (node (lf 6510321749) (lf 882790748511567884) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261177481) (lf 3309873) (lf 7969732108252646506510) (lf 110512261177481)) (node (lf 128104447402149) (lf 7379382255796850196496) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 131952670654576) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1130537656821645332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973581) (lf 3342697) (lf 135249997512726) (lf 1140973581)) (node (lf 7583670289) (lf 9298167898639304491024) (lf 7583670289) (lf 7583670289)) (node (lf 53331750412361) (lf 819754093462863924) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960235) (lf 137999850012710) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 92369916755996) (lf 15838576720) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 864783497901375516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 15033172046) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175186152) (lf 1044953871208480856) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 8781713103371979554824) (lf 13221601413)) (node (lf 855771350710796430) (lf 109964249645128) (lf 9076843028238220197958) (lf 855771350710796430)) (node (lf 12819226783) (lf 1008900885806055468) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 1130484879860072462) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3195205) (lf 972855590743834638) (lf 1155085)) (node (lf 15772000427) (lf 783718703803252752) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 7822320301741961707564) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1130522263792844822) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3277175) (lf 1062931982679932950) (lf 1204243)) (node (lf 64325255864357) (lf 8855148807692109463576) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 138550545711156) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 101165472284728) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551489900690) (lf 819741998096760862) (lf 8560036937906308562980) (lf 7896026205551489900690)) (node (lf 106115288703145) (lf 100066027552796) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 131956428636256) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 1130537662861443182) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 738667310071709708) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 138546787237955) (lf 8781713156148537688168) (lf 10773348927598900822020)) (node (lf 1663171) (lf 100066833055798) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 85221681266702) (lf 6510288977) (lf 6510288977))) (node (node (lf 10537279629) (lf 3178833) (lf 118757188632596) (lf 10537279629)) (node (lf 846771849111306380) (lf 6715398548333900709904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044945627757707400) (lf 7379517380278345973806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 16845930564) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657363) (lf 774698305241579536) (lf 135250937036836) (lf 86321931657363)) (node (lf 103915996881045) (lf 9297933715856727310360) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 131953610063926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110621361578709332299202606) (lf 1044942876092203076) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10330573011789929414664) (lf 13087604814) (lf 9076843009546522525732) (lf 10330573011789929414664)) (node (lf 1548459) (lf 774711505488019486) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 16845438984) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805928259798) (lf 6124994647185017716744) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1597573) (lf 1139548161054572732) (lf 7231952413996934955016) (lf 1597573)) (node (lf 253979) (lf 107214061289518) (lf 1071957873766563896) (lf 253979)) (node (lf 8389107765) (lf 8855256897381701435422) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 1107970729612066824) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454791) (lf 3309861) (lf 108861181181966) (lf 92918464454791)) (node (lf 100616656707719) (lf 16913031292) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 1008922876038611028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990885) (lf 882790749048438804) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387271) (lf 3473755) (lf 9076843000750429503508) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 900799095546380304) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806795) (lf 95665967972398) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789404841) (lf 891802896575283236) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822230220957885309060) (lf 92369916723224) (lf 129755526299716) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 8265105198911463276568) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 13422411848) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194665) (lf 1130538759688732742) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 9002902895471056437256) (lf 1409392645)) (node (lf 990895282651873428) (lf 1080971125167358006) (lf 8560262135479863541828) (lf 990895282651873428)) (node (lf 8523358271) (lf 123155906297886) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 85221547048972) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454313395251101828) (lf 3424565) (lf 9076536752677232869390) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 83572547584016) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 7084333445201925619756) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 16845553686) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435957263) (lf 3162479) (lf 7305649325995941199894) (lf 5435957263)) (node (lf 1369155863667114000) (lf 138548129792016) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 53331750412305) (lf 7822284277342989189172) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 85767142006812) (lf 127557845188696) (lf 118208171548823)) (node (lf 31339772813337) (lf 11275567132) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 16912449614) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 1130534362850115672) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7231862348606289805445) (lf 3457291) (lf 81373255860236) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 13422362691) (lf 1044953867785797712) (lf 8191210140077751713934)) (node (lf 532537) (lf 900815594260594734) (lf 532537) (lf 532537)) (node (lf 6510338079) (lf 16845488142) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 8707908115977032499214) (lf 9887652990688889487364)) (node (lf 1417261) (lf 963862688898400272) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 116559775957036) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 1071941933532561430) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3219847) (lf 9076843001849941131286) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 810740302104395800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 8855337975369133785142) (lf 14295916691) (lf 14295916691)) (node (lf 16175177901) (lf 1130531062167699512) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 1080950779504255006) (lf 7305793448880598712356) (lf 1253401)) (node (lf 7084382990303170461848) (lf 109961632350236) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332287348809) (lf 138554572243056) (lf 53332287348809) (lf 53332287348809)) (node (lf 134705544077493) (lf 76974940848136) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 9076626823570268815372) (lf 10134610055)) (node (lf 99517413499013) (lf 14228676692) (lf 9003083094431732973676) (lf 99517413499013)) (node (lf 11953940565910847266882) (lf 105564391194688) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 123709958095064) (lf 1044920335231418382) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11610988677) (lf 3375445) (lf 134150351650836) (lf 11610988677)) (node (lf 1062952877763625100) (lf 7822203192758487072784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925323) (lf 100067235512366) (lf 1925323) (lf 1925323)) (node (lf 16577847527) (lf 2056272) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 89619861979152) (lf 129753513033766) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 95667712540696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 900825483825446976) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 1130534361507938372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84122774184073) (lf 1597608) (lf 8560181054193896308774) (lf 84122774184073)) (node (lf 1564843) (lf 900812295054622750) (lf 1564843) (lf 1564843)) (node (lf 123709622493337) (lf 828747552714588168) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805122822326) (lf 90169080578056) (lf 135805122822326) (lf 135805122822326)))))) (node (node (node (node (node (lf 90117) (lf 1007723) (lf 9127460872) (lf 90117)) (node (lf 119309428007063) (lf 94568939372588) (lf 9076843010646034153510) (lf 119309428007063)) (node (lf 2056371) (lf 6420241643651337650206) (lf 2056371) (lf 2056371)) (node (lf 1008925627905540248) (lf 1130512367248523272) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13356032135) (lf 3522845) (lf 9002677718788222386190) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 1135024762163740739) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369576645) (lf 1135012670488936512) (lf 15369576645) (lf 15369576645)) (node (lf 876645) (lf 1107970730014720014) (lf 876645) (lf 876645))) (node (node (lf 43432789811215) (lf 3359063) (lf 8707691946493453205524) (lf 43432789811215)) (node (lf 7449468967) (lf 783705508455759888) (lf 7449468967) (lf 7449468967)) (node (lf 15906611397) (lf 105564793733166) (lf 15906611397) (lf 15906611397)) (node (lf 15503777959) (lf 15838961772) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 1080953530431176720) (lf 12348686392) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 98966247473176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 116561118134336) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 108862053679174) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204363) (lf 8523849841) (lf 7305793433487435923464) (lf 1204363)) (node (lf 1269907) (lf 107214061682734) (lf 7969885260326791331908) (lf 1269907)) (node (lf 12953559197) (lf 900806792127774750) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 698140415009931276) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3260711) (lf 130851414065166) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 138551552360572) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 1080981569588297814) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 137998642053140) (lf 1892547) (lf 1892547))) (node (node (lf 711647915559436422) (lf 3195235) (lf 107762206408726) (lf 711647915559436422)) (node (lf 3154485265) (lf 1080943082922950672) (lf 3154485265) (lf 3154485265)) (node (lf 61028331806735) (lf 963865986225324078) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 1107975678689460260) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47830836387863) (lf 1080953530968047640) (lf 127556637229126) (lf 47830836387863)) (node (lf 100617327796375) (lf 1080947481909264408) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 138551887888456) (lf 48934106488855) (lf 48934106488855)) (node (lf 925801) (lf 138004547862608) (lf 925801) (lf 925801)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 1071931485487497224) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 100064014393398) (lf 1062958370958999622) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 10604232734) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 1071941932861472780) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3277113) (lf 828740402130911246) (lf 1006739467)) (node (lf 1044936279962468516) (lf 756691608480759824) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 98967589650476) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 882790749182656534) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389073414974177288) (lf 3482023) (lf 7305658333195195957270) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 8264843990133075312664) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 12080234548) (lf 62128917192721) (lf 62128917192721)) (node (lf 13429788193594314358828) (lf 1130537658029604902) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 118208171532435) (lf 10940022812) (lf 130857453863016) (lf 118208171532435)) (node (lf 1405158271937314840) (lf 94568469331996) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116066455) (lf 138552693194836) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1099005862830047336) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 108861046964236) (lf 4764803079)) (node (lf 1368227) (lf 109964250038344) (lf 1108013059601662032) (lf 1368227)) (node (lf 12953551032) (lf 11678318638) (lf 12953551032) (lf 12953551032)) (node (lf 6375989279) (lf 1130494775464869902) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293049483) (lf 3293511) (lf 6051207677487115059220) (lf 95118293049483)) (node (lf 7315234853) (lf 6420241635954756255760) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 1080958477025542188) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1130538756467507222) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004497941) (lf 3359103) (lf 108862657576996) (lf 29139004497941)) (node (lf 99517816152213) (lf 1008898685709058072) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 1130538758749208632) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 107213927809068) (lf 8560181053094384680996) (lf 48929945346057)) (node (lf 864792845361676440) (lf 116558702215196) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 48933972287513) (lf 1130480481410842632) (lf 48933972287513) (lf 48933972287513)) (node (lf 1135041811574325428) (lf 7969633025762309292040) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 548871) (lf 2072701) (lf 130851011411976) (lf 548871)) (node (lf 119309428007049) (lf 1135001672419401772) (lf 882806687403638840) (lf 119309428007049)) (node (lf 9224227824150015983770) (lf 783713201815928862) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 1044920334828765192) (lf 680011) (lf 680011))) (node (node (lf 9739988966106397196292) (lf 3473695) (lf 675618014800035854) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 15033172035) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 1080973873006903368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 10403086356) (lf 942183) (lf 942183))) (node (node (lf 43433863667727) (lf 3539287) (lf 9002902902068126203924) (lf 43433863667727)) (node (lf 131403384971407) (lf 819734302253563920) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137682628) (lf 109962840309806) (lf 129757137682628) (lf 129757137682628)) (node (lf 13282160193960349040712) (lf 16509747227) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670533) (lf 9664225296) (lf 130854232637496) (lf 117108525670533)) (node (lf 31339772698647) (lf 105563317338136) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 123158187999296) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211049) (lf 1044943975603830854) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1597587) (lf 8523751489) (lf 8707745983091911983112) (lf 1597587)) (node (lf 10478164980977407000588) (lf 12080144436) (lf 9076689904751377694788) (lf 10478164980977407000588)) (node (lf 16980091061) (lf 10603839518) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 1130494775330652172) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111941) (lf 3178801) (lf 6789140487533087719438) (lf 110512261111941)) (node (lf 8486322024707295297670) (lf 6420151563962208682000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1135030262674980960) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 1130533258775068692) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3228009) (lf 127553416003606) (lf 783713206178758790)) (node (lf 7583686673) (lf 954842294296150032) (lf 7583686673) (lf 7583686673)) (node (lf 100949364644900102929465414) (lf 138550143057966) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992018976014504) (lf 891803996086911014) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47832447049751) (lf 1134996726496591896) (lf 135253218738246) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 86871887822876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1080981565829988430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 138005084799056) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 8707836055084459556872) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 109956397858851) (lf 8560262136579375169606) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 900814494748966956) (lf 12953575583) (lf 12953575583)) (node (lf 2072797) (lf 1107970729880502284) (lf 2072797) (lf 2072797))) (node (node (lf 11476787339) (lf 3350935) (lf 891790796914212878) (lf 11476787339)) (node (lf 3154485291) (lf 7379409277394614468624) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 105564659515436) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 85222218137622) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731948684) (lf 3342709) (lf 882787995705966614) (lf 9731948684)) (node (lf 16308920467) (lf 7084261376612771282968) (lf 16308920467) (lf 16308920467)) (node (lf 101553901350691461298454544) (lf 123157382692916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484331) (lf 1130511270958104632) (lf 16980484331) (lf 16980484331))) (node (node (lf 118209782145159) (lf 1134992876326379548) (lf 135255903092846) (lf 118209782145159)) (node (lf 106115288719529) (lf 8264952078723155656732) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 1080981566769725526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798452) (lf 1130534364192292972) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2617434119) (lf 3195157) (lf 134149814779916) (lf 2617434119)) (node (lf 10773132750418740527108) (lf 1335374) (lf 1108016358136594512) (lf 10773132750418740527108)) (node (lf 680003) (lf 1008905283852566580) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1130511268139532302) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743109) (lf 3359055) (lf 101165002326036) (lf 95117487743109)) (node (lf 130303739125925) (lf 8855211853688846254096) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 98967723868206) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 12349300792) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 711647910458277904) (lf 129753378816036) (lf 29139004465157)) (node (lf 101716973625493) (lf 92369178312728) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 963870384271835190) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324303) (lf 138001863278660) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 48932092846101) (lf 100066832859171) (lf 8560262117887677497380) (lf 48932092846101)) (node (lf 94905178124558540946620442) (lf 131951865233436) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509781) (lf 1130484879457419272) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798700558169410289718) (lf 8707529810309797806088) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1138821) (lf 139104664527037) (lf 7305658325498614562824) (lf 1138821)) (node (lf 972878684850667656) (lf 900815593925050414) (lf 8560181064089500958776) (lf 972878684850667656)) (node (lf 4362575901) (lf 783713205037154334) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130534357481406472) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143287027277830) (lf 3195173) (lf 91268994875406) (lf 9740205143287027277830)) (node (lf 100617059377319) (lf 16107724912) (lf 100617059377319) (lf 100617059377319)) (node (lf 98530627489893313900199942) (lf 138549740404814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106994141370981130044981282) (lf 1130494775867523092) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365067) (lf 3359067) (lf 9002983966861419020308) (lf 87420906365067)) (node (lf 131404458745999) (lf 8855301925681393827856) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970471896088716) (lf 1080959575597367342) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1621357445551800392) (lf 747687708499165220) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7822230220957885309074) (lf 79173293465616) (lf 13153992772) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 83571340066840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 963880277192065096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 925807) (lf 1130534361642156102) (lf 925807) (lf 925807)))) (node (node (node (lf 1409359877) (lf 8389402689) (lf 7969885227341442498568) (lf 1409359877)) (node (lf 103914386137229) (lf 878307492667850806) (lf 1071964470836330564) (lf 103914386137229)) (node (lf 1564735) (lf 8265105202209998159902) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1130511268005314572) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261243017) (lf 3309875) (lf 8560027918612425900046) (lf 110512261243017)) (node (lf 101716168335497) (lf 684626313432203280) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 16912810108) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130538756333289492) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898509) (lf 3457387) (lf 6125057705276382412822) (lf 44531361898509)) (node (lf 7583834129) (lf 131951059927056) (lf 7583834129) (lf 7583834129)) (node (lf 62127843434569) (lf 7896026217641687826484) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 972868789379727398) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879251) (lf 774708756574732316) (lf 15972810832) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 954855490448949276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 123153758814286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175169768) (lf 1130531064315183192) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 9003074032256896827400) (lf 11074183301)) (node (lf 999886538786652302) (lf 963880284506996808) (lf 9003074066341757288518) (lf 999886538786652302)) (node (lf 1581121) (lf 11544100908) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 698140415144149006) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888523) (lf 3227973) (lf 1044913185855504398) (lf 24740957888523)) (node (lf 11745452171) (lf 819747500822282256) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 109962706092076) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 1044920335768289302) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3342711) (lf 1107967979624726550) (lf 1543675923)) (node (lf 64325255864341) (lf 86871619387416) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 12080627764) (lf 7718215763) (lf 7718215763)) (node (lf 132507057823917) (lf 138001057972280) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026202252887867526) (lf 900806791725080606) (lf 7305739405685070168100) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 7822284264148849655836) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348821) (lf 138553498501216) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461525) (lf 1108016360619688046) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 9002749775282748817420) (lf 10134560903)) (node (lf 99517413531813) (lf 8456355907) (lf 9003074085033454960744) (lf 99517413531813)) (node (lf 1728707) (lf 963870387090407478) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 137998239399950) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11611021453) (lf 3211601) (lf 127553281785876) (lf 11611021453)) (node (lf 1062952877763674276) (lf 7084333429808762830864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 819750794927980590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 13288824902) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 783715955024183312) (lf 107763280150566) (lf 99516071190675)) (node (lf 134702859460773) (lf 774702707247513624) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762089264516544363790356) (lf 9298239977124063477814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090799) (lf 1130531062973005892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10330573028832560988180) (lf 131952670957680) (lf 8781713118765142343716) (lf 10330573028832560988180)) (node (lf 1548443) (lf 783718704742776862) (lf 1548443) (lf 1548443)) (node (lf 123709622509721) (lf 738675560167014408) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805928259766) (lf 7305586267904576503816) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1138823) (lf 1139548160517701820) (lf 7305739390291907379208) (lf 1138823)) (node (lf 221203) (lf 963865983540813870) (lf 1098979471933440056) (lf 221203)) (node (lf 4094009373) (lf 100066161770526) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 1130538755527983112) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499207) (lf 3326245) (lf 9530114062) (lf 110510650499207)) (node (lf 127005875314855) (lf 1335422) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 1080980470076670036) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163))) (node (node (lf 96217938927759) (lf 3318163) (lf 9003074038853966594068) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 7896107262643771342864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523139599) (lf 8855392014166615818286) (lf 44535523139599) (lf 44535523139599)) (node (lf 128108608430249) (lf 1130512369127571492) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 774708756306296856) (lf 130855037943876) (lf 1237015)) (node (lf 105015777091735) (lf 117657945423896) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 116561655005256) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 118757658394704) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 9076689871766028861448) (lf 2483134469)) (node (lf 990895282651873420) (lf 12215148598) (lf 8707908145663846449220) (lf 990895282651873420)) (node (lf 4228309039) (lf 1008893186406088734) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 972862741059141644) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 7305658328797149446158) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 6641530507245635469328) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 783720898397323308) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140957193) (lf 3244399) (lf 8560027923010472411158) (lf 1140957193)) (node (lf 1466419) (lf 9664708624) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 105565196386356) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930605) (lf 1130533259983028262) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834823) (lf 954870333855924252) (lf 129756868477016) (lf 100615582834823)) (node (lf 35737953558553) (lf 92369446748188) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 1032270) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 1130538760896692312) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1105927) (lf 3195149) (lf 666609716033650700) (lf 1105927)) (node (lf 303139) (lf 13423370312) (lf 1108004263508508752) (lf 303139)) (node (lf 106115624304824) (lf 95668786544686) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054863) (lf 738668406630473742) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887652997286160605188) (lf 3162439) (lf 9003074035555431710734) (lf 9887652997286160605188)) (node (lf 3020251173) (lf 1008898685172187152) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147973) (lf 117659287601196) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3391869) (lf 9076870023447705403414) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 864783497632940056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 109963377180726) (lf 16309215443) (lf 16309215443)) (node (lf 16980484325) (lf 1130533261190987832) (lf 16980484325) (lf 16980484325))) (node (node (lf 13745439023113) (lf 10940039198) (lf 7969876235535350530084) (lf 13745439023113)) (node (lf 864792845495992488) (lf 1080949679992717340) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348761) (lf 16107159664) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041812513980628) (lf 8707493781512778776584) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 8707754992490189996044) (lf 11208351879)) (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868501719538221060) (lf 954868685393788992) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101313244) (lf 1130531059349127182) (lf 15101313244) (lf 15101313244))) (node (node (lf 11611119757) (lf 3391829) (lf 135249863294996) (lf 11611119757)) (node (lf 1433647) (lf 7895990169053459496976) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 819750798149206062) (lf 1663115) (lf 1663115)) (node (lf 16040911047) (lf 14496784472) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 79170072240144) (lf 130853024677926) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 783709906502271000) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 109964048269376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317913796782) (lf 1098986071620747332) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101715094462613) (lf 11275624574) (lf 1062940778772955174) (lf 101715094462613)) (node (lf 1564827) (lf 1080956280149770270) (lf 1564827) (lf 1564827)) (node (lf 119311307448473) (lf 1130504670667014152) (lf 119311307448473) (lf 119311307448473)) (node (lf 1112522164304265398) (lf 91268592222216) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 286725) (lf 2072827) (lf 118756383326216) (lf 286725)) (node (lf 101715094446217) (lf 107213927071788) (lf 8781713119864653971494) (lf 101715094446217)) (node (lf 1400987) (lf 7084324430306089467934) (lf 1400987) (lf 1400987)) (node (lf 1008925627771322520) (lf 85221278613512) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7305658333200028598407) (lf 3359007) (lf 82472901722126) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 1135024766928781398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495621) (lf 105564391587904) (lf 13490495621) (lf 13490495621)) (node (lf 942181) (lf 1130538755930636302) (lf 942181) (lf 942181))) (node (node (lf 43433863553039) (lf 3408215) (lf 8781478922788425629716) (lf 43433863553039)) (node (lf 7449468943) (lf 810727102998806544) (lf 7449468943) (lf 7449468943)) (node (lf 14832672909) (lf 864786794422992942) (lf 14832672909) (lf 14832672909)) (node (lf 9076870068535266164902) (lf 15973179502) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 1080943082922860560) (lf 118759604551736) (lf 117108257235077)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 9298113881832055013440) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 138001997496390) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1335435) (lf 8523849825) (lf 882780299124572168) (lf 1335435)) (node (lf 1269899) (lf 900818886352986164) (lf 8560181070686570725444) (lf 1269899)) (node (lf 16980123837) (lf 8855337962174994251806) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 10403020812) (lf 2056403) (lf 2056403))) (node (node (lf 92918464454789) (lf 3309863) (lf 134149948997646) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 5756068777307456864272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035937878814244998) (lf 14362673238) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892515) (lf 972862741596012564) (lf 1892515) (lf 1892515))) (node (node (lf 783705509597364358) (lf 3342691) (lf 108861718052886) (lf 783705509597364358)) (node (lf 7583686701) (lf 9664315408) (lf 7583686701) (lf 7583686701)) (node (lf 43435743043599) (lf 123156980039726) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992019110461608) (lf 1130504672680280102) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 47832447000599) (lf 10939990040) (lf 129755660517446) (lf 47832447000599)) (node (lf 105015642742935) (lf 138548666662936) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 13422805064) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161873) (lf 130852286480464) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1098953083654373384) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 12886237248) (lf 1071965570347958342) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 783720904437121068) (lf 8523341855) (lf 8523341855)) (node (lf 1810645) (lf 1130534357749841932) (lf 1810645) (lf 1810645))) (node (node (lf 80396297311661228071944203) (lf 3359035) (lf 7969822180245194080270) (lf 80396297311661228071944203)) (node (lf 1044928033423917192) (lf 6346391609265000529936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 100067101294636) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 3195253) (lf 8560036930209727168534) (lf 79724190736521)) (node (lf 16308936883) (lf 85772107743256) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078771784) (lf 8265096207105371308084) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091627) (lf 1107976778201088038) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782145171) (lf 10469531676) (lf 135255500439656) (lf 118209782145171)) (node (lf 106115288719541) (lf 7084333436405832597532) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 14228111444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415253) (lf 1130537662458789992) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1543626759) (lf 3326223) (lf 9395896332) (lf 1543626759)) (node (lf 1400995) (lf 117653516173379) (lf 1071986461069115472) (lf 1400995)) (node (lf 565315) (lf 95668786937902) (lf 565315) (lf 565315)) (node (lf 8523603999) (lf 828747553117241358) (lf 8523603999) (lf 8523603999))) (node (node (lf 10537246859) (lf 3342663) (lf 8707538824106122330132) (lf 10537246859)) (node (lf 7315234829) (lf 7084324422609508073488) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 138550008840236) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 11007123492) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190542357) (lf 3383707) (lf 11006509092) (lf 46731190542357)) (node (lf 134702322573477) (lf 1080956279747117080) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 8855401025763917086774) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826572574799) (lf 891820488761327684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 48932092846103) (lf 95668787241006) (lf 8707755005684329529380) (lf 48932092846103)) (node (lf 516147) (lf 117658213859356) (lf 516147) (lf 516147)) (node (lf 53332287234073) (lf 698136016694919176) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023543) (lf 8707502788712033533960) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 8389566573) (lf 134149546344456) (lf 155659)) (node (lf 828746454143238280) (lf 94568939765804) (lf 8707746009480191049784) (lf 828746454143238280)) (node (lf 1548349) (lf 8855220868584682405918) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 1130531058946473992) (lf 1007699) (lf 1007699))) (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 7969669057857863204878) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 15033983072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 13423149128) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 16845537300) (lf 843843) (lf 843843))) (node (node (lf 81604190059559036492267526) (lf 3178841) (lf 9076689878363098628116) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 7822239221555506102288) (lf 105015105872015) (lf 105015105872015)) (node (lf 120959836651660) (lf 900815591442022446) (lf 120959836651660) (lf 120959836651660)) (node (lf 1621357445551800420) (lf 16510050422) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136348821) (lf 13087408144) (lf 134152767569976) (lf 117110136348821)) (node (lf 65424767508519) (lf 900803493592891416) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 131954281152576) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 1130531063107223622) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 7158066364012550996100) (lf 8523620417) (lf 9002893888271801679880) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 13087703092) (lf 972885277557784644) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 1134993975838097438) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 828747552983023628) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001391241) (lf 3211569) (lf 7231862345302922264590) (lf 92919001391241)) (node (lf 101716168335525) (lf 6641512492847125954576) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 16107503728) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1071941933398343700) (lf 1990851) (lf 1990851))) (node (node (lf 1187857) (lf 3260777) (lf 129752439291926) (lf 1187857)) (node (lf 4362444817) (lf 117657408552976) (lf 4362444817) (lf 4362444817)) (node (lf 100948774286038799349235726) (lf 11677974574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546404981246148614) (lf 89620399243288) (lf 14496235600) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 9297870667660967264284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 14362001486) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 135250333057104) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 8707908112678497615880) (lf 10000375941)) (node (lf 105014031999119) (lf 109962102161480) (lf 9076770970644182138950) (lf 105014031999119)) (node (lf 12819292335) (lf 94569274916908) (lf 12819292335) (lf 12819292335)) (node (lf 1810589) (lf 1130538755796418572) (lf 1810589) (lf 1810589))) (node (node (lf 13624270987) (lf 3547567) (lf 7969885230639977381902) (lf 13624270987)) (node (lf 11745468587) (lf 86871082516496) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 9298023798844391161900) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 137998776270870) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731948680) (lf 3162487) (lf 9076680872263355498518) (lf 9731948680)) (node (lf 1482805) (lf 711652309242986520) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078722576) (lf 131953475846196) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906726061) (lf 891813891691561016) (lf 15906726061) (lf 15906726061))) (node (node (lf 6715326495144419672198) (lf 85770363232284) (lf 135256305746036) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 98966515908636) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 138552827412566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 1130537662727225452) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4764917767) (lf 3277077) (lf 135249326424076) (lf 4764917767)) (node (lf 10773348927599370608674) (lf 639043) (lf 8707908156658962727000) (lf 10773348927599370608674)) (node (lf 1614019) (lf 12080971828) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 891797947900542990) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 9731940485) (lf 3408207) (lf 108861583835156) (lf 9731940485)) (node (lf 130304812884133) (lf 94567664025616) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258756) (lf 810743598894448686) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798631) (lf 16845832248) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 107213659176976) (lf 130852890460196) (lf 46732801187861)) (node (lf 134702591025317) (lf 6715389545532692463640) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 123157516910646) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438094895) (lf 972885282054144068) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 48932092846089) (lf 109964250382408) (lf 8707908128071660404772) (lf 48932092846089)) (node (lf 1564861) (lf 138548935098396) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 1130485978969063432) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805995245751) (lf 9002677715489687502856) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1204357) (lf 1139548161054703836) (lf 8560036922513145774088) (lf 1204357)) (node (lf 972878684850651272) (lf 900827139535339566) (lf 1044936275599687736) (lf 972878684850651272)) (node (lf 4094074925) (lf 98966650126366) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1098963530357309448) (lf 1810635) (lf 1810635))) (node (node (lf 9740205143287027277828) (lf 3227941) (lf 101164599672846) (lf 9740205143287027277828)) (node (lf 96218610196615) (lf 16912769148) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 11275321422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 828747553519894548) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387275) (lf 3391835) (lf 8707908119275567382548) (lf 96216999387275)) (node (lf 855780147877691534) (lf 105562780467216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 129757137633420) (lf 11677581358) (lf 129757137633420) (lf 129757137633420)) (node (lf 1621357445551784008) (lf 828752501791981604) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7822230218758660702340) (lf 702645109250031640) (lf 118760409858116) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1008916274136858696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211025) (lf 1130537660177088582) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 2483101701) (lf 7584096321) (lf 8560181037701221892104) (lf 2483101701)) (node (lf 846763051944411276) (lf 900819985864613942) (lf 1098986069003206724) (lf 846763051944411276)) (node (lf 4362592303) (lf 8855401012569777553438) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 891797947766325260) (lf 6510321693) (lf 6510321693))) (node (node (lf 6198790635083801870468) (lf 3326259) (lf 8781388847497343172622) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 7822104113566684741648) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852103) (lf 1376382) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 10403102742) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140973577) (lf 3195245) (lf 6789140491931134230550) (lf 1140973577)) (node (lf 1369155862459154448) (lf 9298239956233342550032) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 44535523123217) (lf 8855256909476329340980) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943787) (lf 1130522264866586662) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421443301511) (lf 878300893853155356) (lf 16375513168) (lf 87421443301511)) (node (lf 1515577) (lf 1008898685977493532) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 16107044942) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 1130533263338471512) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 78074720927756) (lf 13221666949)) (node (lf 999903581552459926) (lf 1080973869248479299) (lf 9076870049835984470086) (lf 999903581552459926)) (node (lf 4362575929) (lf 819750800967778350) (lf 4362575929) (lf 4362575929)) (node (lf 6510338127) (lf 1130485979371716622) (lf 6510338127) (lf 6510338127))) (node (node (lf 24740957921293) (lf 3260741) (lf 1107963581578215438) (lf 24740957921293)) (node (lf 15772016811) (lf 864783497096069136) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 11543363628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 1130531059885998102) (lf 15906676901) (lf 15906676901))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 8707908120375079010326) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 711652312464211992) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 105565330604086) (lf 14430150867) (lf 14430150867)) (node (lf 16980517101) (lf 972878684984377400) (lf 16980517101) (lf 16980517101))) (node (node (lf 7896026205551489900678) (lf 107212987547678) (lf 8560118002699601379364) (lf 7896026205551489900678)) (node (lf 101716973658265) (lf 105563585773596) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106603593) (lf 15033417824) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 7305739392490930634764) (lf 11208302727)) (node (lf 95119098552453) (lf 14228414548) (lf 9076870068527682142312) (lf 95119098552453)) (node (lf 1613893) (lf 1008906383364194358) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 972862741193359374) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95118293049477) (lf 3244369) (lf 129752305074196) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 7379481334988652527632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 7896026214343152943150) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257863) (lf 16845946950) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235091) (lf 878297594512916496) (lf 108862791794726) (lf 117108257235091)) (node (lf 134702859460757) (lf 6715398552731947221016) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632852) (lf 138550679928886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 1130533261996294212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330573028832560988168) (lf 131954482937968) (lf 882796791798988838) (lf 10330573028832560988168)) (node (lf 2056381) (lf 819747501761806366) (lf 2056381) (lf 2056381)) (node (lf 119311441666201) (lf 747682759421771784) (lf 119311441666201) (lf 119311441666201)) (node (lf 135805928128694) (lf 8707538817509052563464) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1204359) (lf 9335178535360133824700) (lf 828737103596027912) (lf 1204359)) (node (lf 221195) (lf 11678277678) (lf 1107986671322398776) (lf 221195)) (node (lf 8389107741) (lf 864777995108745246) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 698136016963354636) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325703) (lf 3162407) (lf 118756785979406) (lf 92919001325703)) (node (lf 127004935774343) (lf 1032259) (lf 127004935774343) (lf 127004935774343)) (node (lf 118210990497927) (lf 14228455508) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 891797948303196180) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3375457) (lf 90170020102166) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 8855337954478412857360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232238784583) (lf 116559910174766) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789388489) (lf 972867689868099620) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 17044108140563) (lf 810731500307120152) (lf 135253084520516) (lf 17044108140563)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 117661166649416) (lf 48934106587207) (lf 48934106587207)) (node (lf 925805) (lf 138003205521488) (lf 925805) (lf 925805)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 972852292208951304) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 12214362166) (lf 9076843027138708570180) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 131951999451166) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 1130522263121756172) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 7969741115451901263886) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 7822122127965194256400) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 7822203208151649861676) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 747682760361295894) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 3285391) (lf 8781388851895389683734) (lf 44531361882121)) (node (lf 3691421747) (lf 1134986279391297552) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 900818886755680308) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429788193594314408036) (lf 1071947981182058534) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 118207768879239) (lf 963856087936163868) (lf 130856380121176) (lf 118207768879239)) (node (lf 35737953542169) (lf 6420241642551826022428) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 117661971955796) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 1130533264412213352) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 82472767504396) (lf 1006706695)) (node (lf 319523) (lf 1135017065582231619) (lf 1062977062656868432) (lf 319523)) (node (lf 106115624304824) (lf 963865989043896366) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523604055) (lf 738675560569667598) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720907) (lf 3211591) (lf 9076870019049658892302) (lf 86321394720907)) (node (lf 3020251149) (lf 1080956279210246160) (lf 3020251149) (lf 3020251149)) (node (lf 110514274869385) (lf 123156845821996) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1098963531296833558) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 91270471270436) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 900812294651969560) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 963870381587415094) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 1071957876786708536) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301653) (lf 10603749406) (lf 8560172045895129923620) (lf 31337759301653)) (node (lf 864792845495992472) (lf 10469621788) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 16912466044) (lf 48934106505241) (lf 48934106505241)) (node (lf 1135041812513980596) (lf 9076428662987640897544) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 8707908114877520871436) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 14362632278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 1008911880922333248) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101313240) (lf 1071941932995690510) (lf 15101313240) (lf 15101313240))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 7305649324896429572116) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 8855220860888101011472) (lf 3154468903) (lf 3154468903)) (node (lf 15906463941) (lf 864786791201767470) (lf 15906463941) (lf 15906463941)) (node (lf 16040911015) (lf 16846094424) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657349) (lf 107212048023568) (lf 135251071254566) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7084360455804573614104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 1080969471202017344) (lf 119311307530437) (lf 119311307530437)) (node (lf 131957436268718) (lf 1130537660042870852) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 119307280507029) (lf 783720904101576748) (lf 1071947978161913894) (lf 119307280507029)) (node (lf 2056383) (lf 11275583518) (lf 2056383) (lf 2056383)) (node (lf 123709622395033) (lf 882790748243132424) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056315) (lf 101164197019656) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90119) (lf 2056435) (lf 127552476479496) (lf 90119)) (node (lf 119307280490633) (lf 1080958479508570156) (lf 9076870032243798425638) (lf 119307280490633)) (node (lf 2056363) (lf 7084333437505344225310) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 137997836746760) (lf 761939) (lf 761939))) (node (node (lf 1122313) (lf 3408159) (lf 6051207674188580175886) (lf 1122313)) (node (lf 1368103) (lf 117656200593475) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 109962437705800) (lf 15369674949) (lf 15369674949)) (node (lf 827427) (lf 698140415546802196) (lf 827427) (lf 827427))) (node (node (lf 25840603750411) (lf 3424599) (lf 9002893894868871446548) (lf 25840603750411)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906414733) (lf 900815588220796974) (lf 15906414733) (lf 15906414733)) (node (lf 1908841) (lf 16846274670) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 1080971122617221136) (lf 127555697705016) (lf 117110136316053)) (node (lf 31339772796967) (lf 100065759117336) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 117660629778496) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 972886381565771846) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597579) (lf 8523849793) (lf 7969876220142187741192) (lf 1597579)) (node (lf 1286173) (lf 1080962877555081268) (lf 8707755023276515573828) (lf 1286173)) (node (lf 12685058221) (lf 109961766567966) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 738675560435449868) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499205) (lf 3326247) (lf 135249460641806) (lf 110510650499205)) (node (lf 8486285992611741450374) (lf 5829855753602429288464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 1080987067146436704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891))) (node (node (lf 783713206245908618) (lf 3178857) (lf 10066984982) (lf 783713206245908618)) (node (lf 4362461201) (lf 1134986279256702992) (lf 4362461201) (lf 4362461201)) (node (lf 61028197556239) (lf 131953073193006) (lf 61028197556239) (lf 61028197556239)) (node (lf 1049465172316979368) (lf 882796796832153638) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 30238650327059) (lf 10201096216) (lf 130855172161606) (lf 30238650327059)) (node (lf 135801968320663) (lf 10201579544) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 1080980466318344270) (lf 65427317907527) (lf 65427317907527)) (node (lf 925777) (lf 138004682096720) (lf 925777) (lf 925777)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 1107960283043332104) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 12885450816) (lf 1098987168514834502) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 810742502201393196) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 1098963530625744908) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3391803) (lf 9076626824669780443150) (lf 9597722763)) (node (lf 1044936279962468488) (lf 6420178585559972954128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 7822284272944942678060) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549))) (node (node (lf 79724123619464) (lf 3277173) (lf 8707691947592964833302) (lf 79724123619464)) (node (lf 12282388627) (lf 6346391613663047041048) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226540187664) (lf 116560312827956) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177963) (lf 1130538757541249062) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615985488007) (lf 13087506460) (lf 130857722298476) (lf 100615985488007)) (node (lf 101717107974313) (lf 95667980976156) (lf 101717107974313) (lf 101717107974313)) (node (lf 8191327264458147414166) (lf 123159664394326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415221) (lf 1108013062084804712) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 127552744914956) (lf 2617368583)) (node (lf 1466531) (lf 131948912164899) (lf 1099008059235991632) (lf 1466531)) (node (lf 581699) (lf 864790095776448564) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 1130504671069667342) (lf 15101321431) (lf 15101321431))) (node (node (lf 11610988683) (lf 3375433) (lf 90169885884436) (lf 11610988683)) (node (lf 90673421238057828838834188) (lf 7379472327789397770256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502109321) (lf 11543756844) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 11141341222) (lf 7449927751) (lf 7449927751))) (node (node (lf 46730922074117) (lf 3506559) (lf 118758262374436) (lf 46730922074117)) (node (lf 103916265447589) (lf 11275534360) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 117659958689846) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 1130512371275055172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759285257) (lf 107214062026798) (lf 8781541981979301953572) (lf 31337759285257)) (node (lf 1007679) (lf 963856090620674076) (lf 1007679) (lf 1007679)) (node (lf 12691760790363645214744) (lf 1130481580922486792) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 69826975260759) (lf 9076437670186895654920) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389566525) (lf 135249057988616) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 864786796906020910) (lf 9002893914660080746552) (lf 972861642219094152)) (node (lf 4362575925) (lf 95668115193886) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1130533257969762312) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9740205138888510980100) (lf 3522847) (lf 9076473702282449567758) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 16107462768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 131952670539854) (lf 47834058006599) (lf 47834058006599)) (node (lf 843811) (lf 738675560972320788) (lf 843811) (lf 843811))) (node (node (lf 81605370723237347941498886) (lf 3211609) (lf 1098959680724140052) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 100065222246416) (lf 131404458746023) (lf 131404458746023)) (node (lf 129755929673868) (lf 963865983540903982) (lf 129755929673868) (lf 129755929673868)) (node (lf 13282160193960349040712) (lf 16509788278) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6641530511650192507012) (lf 1134986279256612880) (lf 135252279214136) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 109961363914776) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 138551351017536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211049) (lf 1130533262130511942) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1089541) (lf 8389533793) (lf 9076680864566774104072) (lf 1089541)) (node (lf 10478164998020038606860) (lf 1135006073083625524) (lf 1044942872669454404) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 86869874950174) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1130504670935449612) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3244337) (lf 7305649321597894688782) (lf 110511187435657)) (node (lf 92919941079177) (lf 6715299469142098378768) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 1135039058768003184) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 1130534358286712852) (lf 1990819) (lf 1990819))) (node (node (lf 9346855575561) (lf 3309929) (lf 130851950936086) (lf 9346855575561)) (node (lf 7583834157) (lf 123154966773776) (lf 7583834157) (lf 7583834157)) (node (lf 100949364644900102929432590) (lf 1135002772065714222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 109412288176133265261412394) (lf 91269867634726) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 87421443301523) (lf 83571339976728) (lf 15570108496) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 810740302372831260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 117656200593486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175186156) (lf 138005219033168) (lf 16175186156) (lf 16175186156)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 9076842994153359736840) (lf 11074117765)) (node (lf 122606218043535) (lf 109956397858883) (lf 8707908146763358076998) (lf 122606218043535)) (node (lf 12819292319) (lf 963864889532268588) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 698139315632504846) (lf 16980353181) (lf 16980353181))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 8560181040999756775438) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 774711504548495376) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 864785694911365164) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 972862741730230294) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731932296) (lf 3252619) (lf 9076689879462610255894) (lf 9731932296)) (node (lf 31339638464533) (lf 8264852997332330070040) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1080962875072053300) (lf 1728595) (lf 1728595)) (node (lf 139104396091621) (lf 1130512370469748792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7895918115861830975622) (lf 810734798842003486) (lf 7305658340891777351716) (lf 7895918115861830975622)) (node (lf 101717107875993) (lf 7896026204447548293148) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798001593970114710) (lf 14362329174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576213) (lf 1099009161364930670) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4765048839) (lf 3162391) (lf 7305649320498383061004) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 1597518) (lf 9076843038133824847960) (lf 10773348923200854310916)) (node (lf 1630403) (lf 900819992307105846) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1130512367651176462) (lf 1843297) (lf 1843297))) (node (node (lf 95118293082253) (lf 3457359) (lf 9932767252) (lf 95118293082253)) (node (lf 130303739076749) (lf 774698309201002512) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 7084369475098456277038) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6912794663) (lf 13154607172) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840614172431630340) (lf 774708755769425936) (lf 134151425392676) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 94568200896536) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1008906380545622070) (lf 64327135043605) (lf 64327135043605)) (node (lf 110620845065368920025317422) (lf 1130522266879852612) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428896601853558792) (lf 11275624526) (lf 8781695104366632828964) (lf 10330428896601853558792)) (node (lf 1548467) (lf 10470015004) (lf 1548467) (lf 1548467)) (node (lf 119311441764505) (lf 10402988040) (lf 119311441764505) (lf 119311441764505)) (node (lf 135805189939383) (lf 82472499068936) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1335429) (lf 1139548161054703804) (lf 8707610875103090622472) (lf 1335429)) (node (lf 237595) (lf 95668451000366) (lf 1062950674377605176) (lf 237595)) (node (lf 4094074909) (lf 8264961087021922041886) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 1130537656016338952) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432583) (lf 3260709) (lf 107761669537806) (lf 84122371432583)) (node (lf 127005338443943) (lf 16912449603) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 963886879764824148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365063) (lf 3440987) (lf 9003056024455457079316) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 864770301748576272) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523139655) (lf 1135002771931119662) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789404873) (lf 882795697320525860) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7822230220957683957892) (lf 711652308504789016) (lf 127556503011396) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 116558433779736) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1080973869248528456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 1107994370387132486) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630585349) (lf 1729450434148171840) (lf 8707754990291166740488) (lf 4630585349)) (node (lf 990878240020267148) (lf 900827140072210486) (lf 1107993268392165444) (lf 990878240020267148)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 1130512367516958732) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379382255801213173892) (lf 3391797) (lf 9002749776382260445198) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 8855121781696298680336) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 138549740421244) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 10067337238) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3244397) (lf 7231862349700968775702) (lf 44531361898505)) (node (lf 1369155863667130384) (lf 1080943083862753296) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 62128917192783) (lf 100067638165556) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023324234301610) (lf 1044926383417786406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985504407) (lf 900805692213452828) (lf 16509747280) (lf 100615985504407)) (node (lf 35737953558581) (lf 1080956280015552540) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 131949851967566) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 1071975468972752984) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 6051171644292049518604) (lf 13221798021)) (node (lf 999903581552459918) (lf 13423108168) (lf 9076897071433748742214) (lf 999903581552459918)) (node (lf 532541) (lf 864786797241565230) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 10403037198) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 8560262105793049591822) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 900812294115098640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527523827993837576) (lf 1135001672419491884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 1130533258909286422) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3187075) (lf 8781695096670051434518) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 774711505085366296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 900819986267308086) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091565) (lf 1130522266074546232) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 8707691955289546227748) (lf 7896026205551422750854)) (node (lf 106115288604825) (lf 9298023790048298139676) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106603545) (lf 1135030259856408672) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664330421) (lf 1130538762775740532) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 8560117989505461846028) (lf 13355786375)) (node (lf 125906229469349) (lf 14227767363) (lf 9076897090125446414440) (lf 125906229469349)) (node (lf 46734143692805) (lf 12215189558) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709958095064) (lf 1130522263255973902) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10537246853) (lf 3293521) (lf 130851816718356) (lf 10537246853)) (node (lf 1062952877763674252) (lf 783705505234534416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 8855256906177794457646) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257831) (lf 1269840) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 900799095143686160) (lf 11140726822) (lf 99516339626131)) (node (lf 134702322458773) (lf 783709903281045528) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974708232082422267924) (lf 12214845494) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 131957436268774) (lf 1071964473856475204) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330573028832560971784) (lf 1376419) (lf 891803991053746214) (lf 10330573028832560971784)) (node (lf 1564851) (lf 864783498035593246) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 1130494775062216712) (lf 123709622493385) (lf 123709622493385)) (node (lf 1112522164304265398) (lf 9076473698983914684424) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335431) (lf 8523800687) (lf 8560117987306438590472) (lf 1335431)) (node (lf 1286299) (lf 1135002771931029550) (lf 8707908139066776682552) (lf 1286299)) (node (lf 12953559221) (lf 105563719991326) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 698139315498287116) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370119) (lf 3211559) (lf 127552879132686) (lf 110511187370119)) (node (lf 100617059360903) (lf 1597566) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 116559507865684) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 1130512368053829652) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3408225) (lf 91269531746326) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 109960827043856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806791) (lf 8855401021365870575662) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388457) (lf 1044925283906158628) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 17044108140551) (lf 819738699561877528) (lf 13288210502) (lf 17044108140551)) (node (lf 135802102669479) (lf 131951596797976) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 123158724870216) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584194641) (lf 127553751547984) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 1044909887320621064) (lf 2483200005)) (node (lf 1302559) (lf 13087719478) (lf 972886377069412422) (lf 1302559)) (node (lf 8523341879) (lf 1080950780444147742) (lf 8523341879) (lf 8523341879)) (node (lf 1843421) (lf 1044920335097200652) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793767399556) (lf 3178809) (lf 9076545759876487626766) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 8855139796094808195088) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 8855220876281263800364) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130494776001740822) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435957261) (lf 3309935) (lf 9002749780780306956310) (lf 5435957261)) (node (lf 92487031301390908245950482) (lf 756690509505986584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 109963242962996) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429734148749317144620) (lf 1130534359494672422) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 118209782161559) (lf 1080953531236483100) (lf 135254426697816) (lf 118209782161559)) (node (lf 11511056563710617616408) (lf 7084324429206577840156) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 118211661586583) (lf 123159530176596) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 1071984265065775208) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 90169349013516) (lf 1543577607)) (node (lf 417827) (lf 1135017070347386952) (lf 1071984262045827152) (lf 417827)) (node (lf 12953567420) (lf 1008901985317683246) (lf 12953567420) (lf 12953567420)) (node (lf 6376054815) (lf 738668412469018638) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3227975) (lf 9076897040647423164430) (lf 95117487743115)) (node (lf 7315234859) (lf 11275468816) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906183) (lf 131952938975276) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 1130537656955863062) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3506557) (lf 101166076067876) (lf 1220629)) (node (lf 101716973740197) (lf 954855490180513816) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 12214452278) (lf 16309182611) (lf 16309182611)) (node (lf 16980484269) (lf 1130534360702631992) (lf 16980484269) (lf 16980484269))) (node (node (lf 48929945346069) (lf 86869874860062) (lf 9002893903664964468772) (lf 48929945346069)) (node (lf 833265998702641304) (lf 8265096193911231774748) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287332425) (lf 137997836312584) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513849524) (lf 78074452492296) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 81373390077966) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 14362001475) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 1080969474960392256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101296856) (lf 1130534357884059662) (lf 15101296856) (lf 15101296856))) (node (node (lf 1171471) (lf 3473749) (lf 9002758786880050085908) (lf 1171471)) (node (lf 3154468879) (lf 95667175669776) (lf 3154468879) (lf 3154468879)) (node (lf 13624713357) (lf 7822284274044454305838) (lf 13624713357) (lf 13624713357)) (node (lf 16577781959) (lf 15570526312) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339658901) (lf 1008895936393117712) (lf 107764488110136) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 810731501045317656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 12885540928) (lf 134704470319301) (lf 134704470319301)) (node (lf 131957436235950) (lf 1107993270875504708) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 101715094462601) (lf 810742501865848876) (lf 8707836071577133973542) (lf 101715094462601)) (node (lf 1466539) (lf 1134999475678314526) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638552) (lf 1130511267736879112) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1024123) (lf 107761266884616) (lf 1024123) (lf 1024123)))))))
set_option maxRecDepth 524288 in
private def p37149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24bc9fac09110ab246c42a53f384024fc603980ba87631bfc03b84a6875f0ebc1fb83b0a7df1b2c393535784b64d5a9efc25d27bd4fb617d8128a7d709741c6828f27061c4a9f4c8a110c7253c43153e78b76129a9f2c015002207329f1c011039d4f8612e828d272602429efc6e500d60a3a250c46f09414f7612e815303ba0e2c14781ad114621c649e8870a7b70afc9ecc4eb01790e0e03e84a486ff0e0c1f7837ea7af18f49eac6670ced4b9604192e4a7a706e433585c8a7a316e425041d583aa43ac0f4918483ab079c0f690f083a3075400e81d0a79f3fa480683551ff14f360ab818e8fc718f42fb86768fbf1f8c34c87dea797008c072929ea793190433d48a9928622a29e3c6e30e214f1636d8284a787160431647798e621de29e0c0c701f94efe3db87dca77b1edc36b87dc8557113c22882aaa77711341d453b982ae073a9dbc8cb126147de37186e523ed4ed60ab81948ff3031c09047f58fea1a843fc53b386623372956c221255a18b29d8c2630e020aaa33fc3f107f2117a33ec67f0c2219f245ec955117908ee10f823aa75f19a433b53ad8aae1f024a2c95912894eae0638122a7530994167802ca6f7018c9bd53a7a5160f5c0c753a5871a0a3a9d1c44908b54e8600f86b0a73f1bbc24ac46709294e76233806f092d251e49e8946a7370d04205539987e61014178539780aa06428fcc2630dfa1ac280ad1f9206a01bc80a51f980c2018c8fc5395851e4e4e3be884ca72313a4391538f829602f27eec13f02823f722bec57d26dd4e36047889391264e2e4ac884ea71324ac457c94f115d4e1e3879385851a4e0e3be892691ef246c47b538192ae22aa9bfc13f20d54df69b488f0a6f7119c24a9379811e4dde46d895710994dd600e802302454dce26884b71c054dc6166831491fb255447e536f88da139c9b6c04b09151ef635888070f7a18b29b5c6f10e4911f6232847c8923119c248536992ae236a9b3c6190c5614329b2c00701b109be12d826ea6c701cc05b5361862a1dea9afc6f10e454d664039358a6bb119435c84c308f94d6e42e8894a6b31ee43165357869e1aec01f8270a6ab1ae42638710a6a70f0444e8957117d4d469a8813f0262426a9a8d055027241929a7c7d710314d360ab8190a53b113c94e534b8c8a12042865349843210f40d08246a68f0864220810b04914d163e987cf0d61095611082548b5f16bc9a1c8471111206e6e88463904637520ccc64b1035064e0c980150331118613080490db20db415c8282817f118c1f68460817b02fc00880bc907b213c41dc00f107a20ea254c081095121de4aa8876895311bc2e186ff09514d06131839d056a0aa299fc78f0dbe1c4a98cc6bb04dd16262bf85890c59002e005800126314cf61a4840aa6771914288533986820eaa99bd32511814cd601181cea66710ac2178284a663255c493532f82ae074a461c93d11854cb6236826100ae00b2995c5550c594c5e98b85e6a5b7136c98f49498012000496d486b92b221aa49cc957127121064208948a65339fc73e862ca64f246c46b52db82de4b6c2f3532592b2224a991c7b70fed4c861a683dca63f1bd498a415982b2102a98ec1571137014c1bb8194908b211444d531b805a033e11280cea6331ae438892d508fd4c5e4968911927a2442251c46f09454c5623784a4a6271bec3818316a61711bc9854ce190522094670531184ea00b2442c3f10635062e0c58884a61f14b4424888aa61b1cc43bb530b8e061292984c70105514c1e13182aaa60b055c0e652838c864a0a48ec42d0471062e4b2891c82f3062c0bc802ca60705d40c2802ca6030b3418d42398c9208e297fc6450b214bf637f92fb88de12a297cc46f0e0612a2971c21f25c54bde131870305554bd6211845e90bb253c42e52f3884a117a978cba707ae32d2970c21f25c123ae4b288ea90db24f44364937929e24da977c7b70fb54bb631f850ca5b74b6c4354969929e25a2975c64108564ba6402881aa5cf256446852e58e060aa2481c965120523be43d891e909321244774847908e241a968c21f25a14b8e32692e1884608ea96fc8d71236226296ec421256d4b6e4ac890ea50b193494252d99172255443e52d78372084a968c64f25a14b56468895912514b4e110822502454b46218823aa59f1cc43b052cd859a0c5a965c6f30e451cae34a87f28e531ca434a872aa5931a84353877692bf1a5434b87769097212c4af52c78df21fca962c42108b54b0e1eb845aa5830f4c94452bf87664af61ff831ea57703dc11d52b984ca099c20552b7859a0bda95ac3f1062d4ace402842f0ebe2072958c0710172004c091487b92ba21ea957c273084e0bc212bc11f04ad4ab60ad8254916f257445b52ab88e211cc31652a986824a9e166842708154a9610b863b04594a8e214817f24fd4a8658c810b15954a7e11d82370852065294ec221036e095294dc6cb0e451dfe36b848a8efb255c44e41298efa1a7c3bf4127824e006c0945299879e02740dd8212a52f356c1db8d3ea52b055c016529381960bda948c22104ad256e4ae895aa51f2594442528d92ce2236490888c92c725944b1528b87a24a2620f845aa50f109c1795285843e03ec941c42d04754a0632a86591855212e42588808473087c0c08238a4ff087c11c527d8166085293dc4f90a15) (ReplayFast.packedGroup 6 0x23a2433c94310cd22e64aa88b890d32574434485992ba2162459c9651165232649e8950918f253c47a485b92b2216a007c957001d1cbe499872e8d272494349460f922e183a45ac9190c1d22ce489860e90d3245430743eb91920faa42cc8c707d50cfe459833e907322d419f415590d20552062c8590189003e41c800e907f20fc00748439086003aa80c6ef00de148424a547b843e51eaa7fc6fb094152560349494a8330824a0c53d78bd64f5a9edc20b27b550d60379434876311bc1d85453897a514a1c1c46f07050aae13182aaa78b09849e253ad900e4eb29cfc06f273d06664028198a68f198c9a352c588924b12999c26126654a0e10f928282bb088c0ae47c1900e1f0216bc26505ad0a9e13182a6854b098c1524235843e08d211bc21f046d08f610f823c850b0984142428384c20a0a13fc26104fd0a0613082808547098c151473790121cda40cc8051031205e4028816902b201440a44a788de129a2b0c4730ac109f6130827c84a70884129425984420962128c22104a12076402881ca61301fc98454a98dfe52a29a0c07f26814bde04192f6a567192c95954fd80d201bc85454fb87fe0fe41d554f985260742a7bc1af005953d63c18776a9e7044c0165451898e514217cc6830edd0a3e372825d29a60a3a17ac2f507e20be2a78c4dd262953be03b92faa7ff01049ff54ed804603f2a75c07729d31bec98a54e78dc2534c9fd533189c211bc2dc83b0913b1b8c44e9331278d53963348602a5531134954488191020fac49088c8a9c70d340ca48db80ea0acca2348a79196229a44ec25d08ce227446d828f092e0e142cd81d2a9c313ec288538584ba4cfc181938490e71ed42d4839110e5537e37c87f0a70f0974181878f270d53769c1870ea9b7012c27393f2a9b3008c09254d7819a0492a28c04126aa4b549ff4873835a1faca288872a9ab0254a69d3830e214c2613183a726115346a04870ea99f1ae49e354cd84c60e7c38082a4a79719349e5544784c6511a9e8c6ff27a123ee4ae88faa9970d340b753ff88ca1ae49ff54bf88ce52fa991c701073e4c8a9e1c08325f1162e2c593c288ff119423f54c98d6e1c42a63c25d051d51a612e86e528d150ae12e9495060e50aaa62c12f011d530e02a802ca5cb098c97254c1806607a404854bf8b46125aa03c25d280d241e307890712aa245a972c39d25c952f6372942ea97701f497d54b98d721b7c3c7870ea96f04ec04754b58d6e4f1aa23c701288d4ede42b93b70e1d52ce9db8856a9631e64387549d840a5272a57d393011552b6453869311962492a55c6f509564c529f3c08127cd52a623780810b86129a9eec06b27b9529e322859292831bd4252c46f00ee129249dc5df172d219618086ef04ba119c29494a7127625044a788cb11be22844328499052206ac08854a78a521cb43c4876ea94b079c1a994a4926b256449a54a5871a4d4c04a485f92ae217aa51c94f12754e069c08334a8cf080ca3354a1804604aaa3bc25d28ed527e103949d808e02eaa18c6cd2861526e16983149297229c3e688cb129550c62c29430918b259446283eaa8931bd4a2454998ad201040b7542f84ba50baa4bc7b70fe152062d19480a92b1b9c2948494a903119c377948129270e2ca1a5491808e02da486c8db12ae24342f3548f88de1bd427184a4a91b098c972548b8fd65144453548983f202ea2ccc047016916562ca86130b31521e1a98aaca8cb01bca32548588420bc2a41c6f32645122e236848aa903505424b547f892a51f6087886311bd51ee3248236a8f31bcc3925477851a51d619b9381a7022272a39c3f1062951c656f80af16cd51be37b82b728db13a4a27546b808215a40a9847f035a233c437c95710dd1a1e343868128d30e2c14754678b7a0e840e8436986de161c3f0436186d20d842055465a84e505404ac25d0129518e1b78192a8c3166c3fa545f82a606b29f3c6f508de137c9f3545d8d461a94016545b85f60492a2cc46707224fe4a1a9415a82a238aa2bc50509fe18b2a24c6cd289151560df8212a8a7018ca1347798f521de2a28c8cb12a5248e4ac89230d25235e3b48dda8553098c15448419082235a4a6c9571299513e3668726a89b238c3b7891b127d512e40f8ddaa74b097403080958dda4e92049c09300020252a24c4db0e45511e1cf82a8a88b119401b847ea88707ec99754418f521bc43bd543f8f524c32a1ec0d1029d50c62369430a8771ea43bd538b90f6221a468d38b11a150e612e86ed07220a3aa1bc6f508de137c252543180aa50c2a1ac25d0dde0a3a9a0c6f7268150ce3ce8459066d50c6272848aa72b09740f0838b272a024aa17c301051950b617d812aa857238ca0a828ca85301349a6542788ce1bac2d08496a84b24bc38849319262229aa11c38b06a64d4c9ef54218022008436b85830915507e12e8105051950762c28190a8374b9c46e541980220074a0bc58706de0652a0ac91b1149504e33d94118c3a142aa07c6f90ff650363538780a8171c44a04d369124d501e181828ca6db1194361856708fd173623784dd26d9172e2e5861b0b994c2e041930aa80b17bca01c5550b9150063db86d70d614ffe2b4847ea7fb1b5c2c1936e8eff11b43bf53fb87224f7a498c8cb12621c32838c035006241c29fcc6eb0b52125a9fbd3c700c6)) (q (ReplayFast.packedGroup 6 0x45942f4873320ae081c8ea951f27d2458488e80c3007a549c23280651b26292c5268b1914a2028c04b9135184606a48b1800f1086233c47291d8a3ab4fa489fd163095a458289bd139095a44da82bc7330bd245948ea940120ae42b484390b1227e42bc03685a32a6642cc8b291d523d154ce01e86e326ba506c24b55318c461432a97c61d0ced50069f491650e6647542f491eba23a458c8b385210b46364a8edc8c711a54756a008077270a47548ed84c323d547a685885e9210e2c2c85785a322ca547c0a58b1aa27f421c1d890b90b4a367289ac2530c3647a2871d0e3226a0d4c89f4715924e1c4e38a86810e2554b60a98039018620ea399d1652a3e1ccc0a58b1eaa53459c2d1911ca9cb16343bf53e980ee128a8f3cd9d0356356a399c73321212c2e03b93848e6754342f491650e66025c04e807700ea479c103820b27fa547ca3686f10de62c2a8f3c73300ee25fa87ec6f128d925fea8291648e6754349c2804b0d9a122c322846d0bd245948f3820704164ff42be85f90296547c87e86f10e461ea4288873309f625fc358802d0696057287ec37f22ca547c0a5915f21fa4c6e2908b24a3d3094412983f707f218740ae931a92ff25e4298897e96170ebc1bf915f22ba43f49f485211615479ea94950ca1fb41bc87e91e723d204cc29194e4aa5345949c29504aa1b4594a8680772a0d549627d80ce9e373c6478d862ca57f113495f551d87fe0ecaa72c35316094fa61c5838d2281218641f88a48bd317a4022952910c24e3a8ecc47d0d021252430c0730bd20054a9481d3070a073c11f91d9270a01148b282b710c25494857906f239e04e49f44861a3b20adc2f480a500e60054a9481d3070a53949c28047008a459443094332a3a42a2430d0af20de04cc4305529a9ca01cc8ec93850bd254a48b254e580e647649c285e9009600548b294010402073c0e9844f29ca4a429f4c0c300ce0c049f4552ba15e12b485651d9a3b201cc2f4801503a6073c227804b008a4a44308950b8c3a14328ecd50b22ca17a402591d92a53028ca8f8b192122549e2909162aa3f04e484851d980e64762a8ec1391631542e03984a2a7f34b54a8951dda706544a8ecc4a32a16478c26191d8a3ab133426091dc8bd301cc2f491d527f20afc8af51d580e617a48ea93f9aa3e02ea8eac07322ca17a4251951d2a3e02dc0a591d527f20acc855852123a54fe6251916527f254962909090aa43544c35c804112524b9c23f53f9a3c642bc8e793f90dca52f43be89270e1e544c35a91d90a0e47928eac0730946547c05b812d2a420acc85591d523a601a43d286e32a47125446f88c70a8d54862519508aa3f07fc8af551d80e65436a869164aa371adc38655198dc61252a5ec0672979545e372828caa2b23dc49755138d721c3aa88c6fb094d543e85984b7215d524e85984c321594fae37187a5092a4df42a545e980e6459425185e927d608049f993e1016d50ce9cf941528694f8609682b722ca42448b1814b22ba01a429083010dde4f8414684ad114245844578507286645aa9f5d3eb22c94fa608693e905114fae2f4807309464244a8291630a42321c9f0c2b72a1117a603984a30bd24fcc9f0909122c6148464345e980e6128ca8785e9040202dc096909122c614849f54d95a3c207ac87e45e9aa1e01cc25191672122458c29085e91b262e340f585db21ce524c6ca550f80e654362519506aa1712dc25691dc86eb0dd42c75509a122458c8ae80690dde0c04a15d42b273d4ffe35b8714a7d742448b4916300d21b8c3d293fe8bd34fac0ec81f9015a459c848916922c6439c03486e328a212548b093690bd2249c3898543163d4fae03984a729524e1c37d909122d245748b8916d00ce4faa430d0af239e43f4837825d0602019c01c80c3021e218443188a105120a341c2868d03a6054441d5507a2d212dc8b15505a2ce12d48b1550381ba00b2a6ad5010dde0c04a1554b192be4d7aa52d2c929bd524e0ab93b903a6113ca40c669252151ae290851f2169516608793e905194f869f091e1096e47aaa15c8e5114e0a32a0bc6fd054d5006a0091e1095a476aa00c4c1096a47629ffc49511be231c2a5866f0c054fe63d291e2a7ef0e140e853eb8f1a4c629f0c4cd096a478a9c3c703094d4e1637a84a68bd31b8c24a88e126d2244449385e9278e158c359848aa69f077ca35486580ce219298cc6e527d54aee03093e0a53f12fc9fb4965843e4a7a4aec6e5270d256635a94b092af1b949c249558dca53524a8c6e72855253e037948092870824a0b493d897652d2499c05d2979249603094a492430184a17468780d61a1a48dc46d280124660379458922f119c9fc491580de524a489c25b263123d6402934e845b085c11642438432090a124c2190491233632692ba90231ffc408426d84b609b2135c25b04d509c612d8270845f085c1174231842e08c2114c217045108ae10b822a88f3119423c447b88ca11ea125c2190495091e10c8246848b0864122429184ba0a42144c25d0511125e2338496851b0974146428b84ba0a2a12bc45104ad208640088208927119c249449988ce1262465c4c727fd223e466888e9107233444141559242055241cc8cb1071210e465884290af232c42b483f923620fa471c91b11c51cbe4a1872e818b250c06248e99286) (q (ReplayFast.packedGroup 6 0x108422d83f905ed4fe636d8280a7c342e42d1890ca7bf01cc0ff80b4a71f012413e536ba64a09c2984c07709c602e28f7c077291d47864368896a3bb012c27480b898e70ed41d7838b18e547662c38194a3ab05fc8e9c42923a3193493f51cf80861aec8b4c70f22cf24a48b0d2e708f9457e021847f04e2158ca71451d8dca147228ac0612981143e28786150a2917a63be913f286a008c2f451418dde01bc181851f2855397e0208e5ea27f1bbc037877d28b60a3289ec7590f5944ee18886fd260d44e60ab94f3277144de1889416a26b00b40e08120a2674fe46ab511d8abe1efc0ae50e392524b9c9ae50b980da52fa005c00b212142de1e6845aa16b111c22e50b3807a151c47988f125ce4da48ec50ad80d25254182947c9b270d041bc48e18e020a9a46dc2d50d611c5696a87128d0b1e9438543b1a8365252005c00b0e2a01a48b28521076212ac8b384eb09ce45a46c9916080171c548b2848d001601d41d884ab0ba242b485990b508ea13b437b82a705520bec1c290b711c2236c3429170a16f04e48b248e18762002c38a848d22ca42b485985d1216a11d4276915f00ea1bdc1548385054e0bec2e8848d09561a148b8930921c6447459681e5015e2e6a342c0690a421baca1385a111ba237c47092e710c6232408787eb00061a1423e50b5a15a0ec48b084e922d142ce15b9168a15b1c548b283b1095644ca855c7a50e2542063f48d5e8e2b458c005807525f10446225845e801742448ae9165027242ac00583b109561c5427584e922c2459c034950111ca229c377830105220e1429088df10c60444087800311ba4b9c9b6911d07224202088d0ad022142ae8ae83b121561c52858c58f032942be4af936a8e2b0ec4255871522c942b611f93f705211c5638a9168a1531bc436487a90e49002e1d8800b215142ae2719162a153459409c81d928e1421e3269504a10345c4a41916e9cbf15a423d4e5b8c8220526cac6b70e15263603594688adb1bec97d400b876212ac05580b10166028400584eb09c60afc8b2856d2152473c09c931a8adb4594848813906021ccc4c68ab913122bfc8e991e11b2a079489c81572772074c016844f2935002e1d89165001612ac85991d10e6615b48f1473380ce53522b6c0a1016242cc39981391649002e1d89165001612ac2b68e5b215242bc03586e50f4a255c48c8713216a42e4493877d27be0a341c282fb281d396e0328715239e1e9429090b68adb12ac26e90ab215242b403586b929ce0a3c85c83850fe9002e1d8800b22c91476a5e87a523b9002e16180a1016612ac00591351cbe396c84390a9215e097437287a508ce53f438989571252249c973877d26d250d4146939f092e0e1417d82fd0a2e1474a2181d32102054489b90b109ce42b46ab80412a4220ec2b68551018a22d289bc385216a509ca0790b8a26b1c548e791338f4a148403490b78dc65002005c0a1016602ac25584e109ba42ac84390a9216242b437286b928a242040ab9443070a0f1c14781950ac6002a855d15d0e2b52f43d2877d0e29364e37184950d72502a5c6c6b90e212dfe31f850a8ee31cc448d47338a464bec37d91ee8bd30e140e943b1a1221dc403a8733226a45942f4873307621dc45c68075270e2dfc8b1417b82f605726abc03d26b92e3603a9387227201a4290913a96ff45942908b7f1719308e361847e96ff364c0d281a31aae475461147718ee242425aed4c7282a125a4bfc58509151dc69f483b122ca549ca84454996ba32240d18bf887631ccc8b28771076242a403a93872a56543c0258499856e02ea1d8c5e90ee2421c4bf873322ca01ac1d88b0b215e54ac37786cd16fe02f40968d3d0c061ca4a3690b90cde1e0c37885a928d612649be854896ff17a43b8908722ca1ccc4bf83b1161654aca18908127fa42dc85786ef057e42ac1bf81dd06a64f742478b7e8763543c859949300ee0ec4a8886e527fa42e485a90b707221e3435b893127bd1dc63998771226601d489ac2b7017601149c751338ee201d48b293872a0d21961f683b28ee31ccc89a80bd025a54349f4897f0bd24594301866f27c21dc48ae80bd02964594096913f28da141c378916b10ca45b23b8c0690a421ca43c1913722661b34a3686ef1a7a1bc48a0913d0a920c1c478877d26d224e414884990fd21dc29f0d3e922c544d6a8682bf22be45942f493e92a1a1ccc4bf813927c2447415f913f27fa50c41bf915f21ce44d48b751e98c3a19ea89ac1dd290d34f63798726960b1bc43934733a12247a4105820727d22c1439980450bd24594a8f9135015a458c29095230dee4fbc1bf90e722de34f41a9915eaa4745942909508a26b082c8b28d4122c6148488e915f226a4572a8fd16300d2459429091690dc604e43d29522aa0b108c93f54338896094289dd13b0dc61e94a00c49523d7502438951e9a1224fa458285e923d645928eac44f04a144d61c59432a1c754a48b14b05a2ca47545829090a0af343c0d58cf29a830adc03a80b89a631bcca4b4b05a2ca4fa458282072a092c169f48733008a17a48b2897f04164ff41bf950d0d9a122c2fc946f20ae458c873915f22ba45bc290838b06a63504698853f075e2c1437980ad28d9415e1bf913921c614846a14a4b868e05724bfd3e912fd1cce39990909087193411b4733a0be) (ReplayFast.packedGroup 6 0x24cae8812d02463872b48c1a3048923d6323842b11e924362d0890d284d5a3e38180832b2909fe1b6827ead1b0a4c1e782c68e8f1d1c3a886b0ad1709941318314ad1318d4afb5687a5a20134b2956758eaa192c2aa85ed090259d42c7927b26895a162e585cf0aaa1812b41c3772cc95a06169831a8e9f11b4238850a8e8b1d3c3a286b08fab1f443ea86b08393113c33581c904a959fe35086950fc159f627b84ef0dea4beab3dc6352ce559e622781b704a124262968849121159de33581b904a9071e22781c704a159d638b849b09d959ce20d80d5045d308632b8659184159c625684c5203559be1498318acdb1614286566b88622062b34c5510bae15d2b1ac64f2c69594e3279652ac230fc41f682952c21599e056814eaccb1b64142417f8c9e05fa18ec3cf05320b0218cc31d07f20c62b31c18128f559863aa850aacbf0b1cb2b82c0acbb1544459565b85260ebab2cc44d052653ec18b56578d9e0a12951c643254505fe0bf9652acab03c49685653886249fab28c0f1046d593e32092e8ac9b15740ae564b88924b0ab24c4231fe5591e2128ff2ac8b1094974528d8cca11143f4928cac8701ec1515641815a051ab1fc6d5050158f61ce807f260958ee20f95f0a51b06ac410928d049522ee42c88bb072558e61498316ac6f03c4971563588624ba21f4c43104710d661f482db06b158ce333867aac630a7c9dd47498ea61d24358562f8146053ab16c3cb08b5585e217961681d718fc33b40df81d6037ab15d137075d58a61398378ac4f1bdc39140df81be00b2b12c34106f954be079875f2a5d588e30e8510ac431434b0fc6d309155876079814eac3722f444456198be619f2b0bc6412c05585603d831aac2715640ae561182320c52480c8831201583e17886d505055836139837aac171084af856098aaa171a33cc6670be619e2a97d52f0a21581e03d802cac0b01c409556038eae4ba2af2c2b92bc958063ac80f305ed4a76334929cabff1094af855eb88a257aaafec6ff094157ee33181ab091e4c3c12555f98fd23722afbc163045957d61c095f387fe0bca0c6c18d24fd57c6224845eabdf190ca8255ed867a2312af5c11b290157a61eb80beabcf21d40f755e5809202ea252c6ff094903be077823a90eb21ec43a5289888e0f14944435da5b20d72af1c29306295786424852ca5c3190c97055df9a4e042c6da50b78c8608ea809c08109453fce22390b69fe3450c7f9806f00da3fc27f9d143202601ac7f9514380be01840319142abbb018425e86ef01224ddc24b55db8d8e54faaecc1f92771575e5598aab02162a9aaeac6cf00920a02ae9cb0b09c606fc05d4b0b89c62c2a99bd56106a24cdaae8c05d026a022aae7c1e72a7a224c04951d982ae07f402691d8a52b01e494a55cd8282024aae5c15726595726377828cab8f54fc09d938cab8b215404955c3850a03ec0c955c180f644eaadfc5871135528603c94a103ad56f601a813b271a562aaddc66b04a956e689d8311039204aaadbc1ed2b6b04ec04955b38dca1aec342541b8a76506aad8c07d29d1308e027814e8adf15bc6114b5d8b360e145ae55afa5ce56b601b9572a26f01ec89b55ab8dca1c42ad4c42308b5569e5cf8ba510462e9aa5fc033099252faad2c04f0501568e2688712ab430d3c135541b88fa506c9cf55778db655daacfc8a509562154047559d8d8a0d54045889304e155a60299568a2bf1b1c8af559b8cd64a42accc2b10505565e22c83c2ab2b1b6c02b946886e3014c1b8827d085a4f32ac9c0530db20ddc1415591920a16aa4bfc4d912fd563e01981e7253d56362e092faab171aeca9f5589888e4b02ac3d4fd0125561604794fd90aa53f2ac1c6e3097e00d435d93b685af1cd416b5581806e0242abfc7830e251a9e35386970fc155f635d86df0f1e541ca9f54c580620174a62557b855a4b92abcc5bb09b24e1aabbc05709154ede9db808ea3c34784138542590aa5092abac1ed012555ce35c847ca9a31b7c3c6851f29a155c636394beaadf015ca3854e580aa5392ab6c6c52a7d51c61589470a80f1ba4a03556b85c20362ab4c2bb0d9e559e1b58282aacb020c96d556186a25582ab1c081263d55863628270aabf1b1c23e555d8dce00c409e851f26f51cde27c8736aab70d041d65337a66e0f028f0d1e102dd556643688a2aaaf1b342728726aaab023c9c9828caaa71b3c39355518dea137c393554f8dee1c9aaa6c07f28e1552e38182a6aa930174a4a93770119551e3d284b70e1d55161009362aa8712b439954d1a9a21252aa0c071028a031c89f553f80760b84137553d808254ee1a78270aa7313ac02482bd27e554de035838b298d54d636c8282a6d74dac4945533868211341d6552b866a4e269c48712aa531a5498a5527884e4adaa91c0f30a1d547e0d9815caa1f01cc0ff80baaa1b0af4024807528e154263678280a51711249455383a85e4e0c9aa5507a64a24a438754fd925e1c4a9f5c52127d553ce30d8676a9cf010c36394bf069e538e46c884504e1535615f80baa97f15a423f549b80861aeca41847f119e4b9c3be8929051a0c943875483898e520aa49c06706021b94a3b54878b4612d424b54838d8e09bc96f847ea8e31bdc367946985520a9c14192a90501502e36d8282963706740074acb96362ac40d18acaa803)))) (q (q (ReplayFast.packedGroup 6 0x3d42b7fcf2f098a3c9aa57c061295e501ab7ecfa5098a3ddab7dc7a928915be6111821f00a60dac104818eaddf38a479e8f2b28fe3982b53c3172d4d4de601880371c612c4e37b937895fb3bbc2598ef295cb2bf45758ae5064a2c4a575c32106522baa57ecae315fa0cbc57956e78dce4deaadcc6c72b8d4de615a8724a6b74d6c06c5071806a00c47134b1b80a65a0a4b8c06326f2514a02cd5b900b212ac11182252d264cb44b88de11be63814170803b2b1612dc44a8e0110ba56c4b658de492e30fcc202822504460164b49932d05e256e4255822109a6134425f96b11f3638e483891651f06096c170958b2b6254444488899029239c42dd885512e22b14061805d1d962c6cae855b980b2088c11295b9265a5a4eb4984cb09a23da2b49ce05098637f2adcc059044a0884adc8de11c2237cc702878f05c2562c09f8895115e5ab419a8de505f6053c09055b98446089426984cb09a212fcb588f691f3638e48388fa522ca3e0c236878f05c2562c44a8899115e215419a83031e5e098cabc802d1d960154abed6cd1d413ede7db94b91ed951463be89329dbb213c973957280b337bc02c96992d6255f471d8e390f4a56e4b738e270d7600d4b498855125e1c3c36e86e128a23b72b76c7a51ded55f63158619044a088cb78957cadd75b94761557d9bde5ac402c96fb2df23b94ac5957d2dde2264b7588550f4a5bb47d256fb8062089411086e300c64decade91652aba14847908e5d2d4204ac1888f12adf31c1c31586210c32189c78d95bd2afa018402e805f1f223cac7368ec7226e44ecb7bc39d05915bd67b295831e2d5bce31582230c320894b78d32d0a195bbeade957d00c201747db8f332d7639d2069c0d3001d5bb601895b5298a023c0ec806100be5b9475e96bb1ca55bae170958b2b7a225444c805d00be22bc42a83352b6a0bec0ec96e52d4e394ab49d693011e076402f96eaadcf56e42378223044a098436a932d005a38c401780531c3e5b9cb4996cd03b25baeb728e22adcf213c42a92e7125e15bca5c95131c8e390c37086e50e62392c71487b723f156e611182251c6a56e43718063265a38c401b96af2a255ac60a0813b1c7156e67138e352b07018cac155b7811e018c77954f5829e4b4aa3fc0c3026242b629490aca8c701a4a3f54518b724bea991c5b926453c8e242802c80b3088c11280591e4637846fe932d1be6562c99289290e261e947024f239e463bba9aac6fb26193c8e111821f044a4cb47918e270d7600d49aa8929125e4c9442a82712d260d340ec81e303d2388c70f936d80aa4f329aac71325cb1e9471c4f239e4604ec1128223265a4b9442a892f0e261e948b252e58062088c11095b5011e07640f681e300c23c5475d96b11e253c8e09d803105c2562cade8895000e217406c4edd9c963c8cade957d00c201747e98f452d763a0a02cc0592d31386670c86fd0df23d1270ccfd30e023cf270ac063092d016602c884f10aa4b9c49787132dd64d5202cce1529ea1ae402c92e712521c4ca5c93552dc64f1c3c186dd0dca386476e8e351f223e5c79594c5073e57047364edd8ba21884313822525f63b747a285c91fa6392cadc94c51d053b76254930d1c865b9c76c4e19a61a3d7202cc0370d7211d4465847f26da158c77592e5027656d404781d900b2018410f8f4128c63a4202cd2e50276023c03195b503c60764111822504c638641568edd1d3a0164b774edd843e088476e52e5843e387c723836f032607640fd809100be388a70cc21f044204ecada808f03b2078c0318e191dbb58f40c9836f1db9386674e92e51d0d3856a7a8de11bf2385436e86df0dc21b947088e191bea0e7ca2393072b820ab417d8de51be604c4170958b2a56226499396ea9c2b00f435c8223043e1c44a2889291bd24b9c992847f26da576c2b18e151be60dbc0298196a9eb1ae4111821f29ea1c44a288929125e4b9c99288552dda37846f4803d2bb611fc9b68df30ac638540298377032d53d636e86df2de2213c49495b70e261cc4a7a56f18dca1b8c111822525ce4c9446596eb0e2624bc42a96ed1bc238046fa8de92bb6098c6f980532ddf11bc01656ed806e07b4ada9692ab6f3844adb8e42add71b7c36e86b90f065bac9868e10add700dc23e56e98e6247e2b73c1e32b695b9611182210b76073ab71c6e10e215b861aa8a28adbf018cb6ec1ed01215176111822528b95b6e20283fb044a088437886f72db30c5c09556d79aa2209c6a956d58d921ea439156d38d9a1394aa756d18f0a1c32b67c89301155b3602f81db01155b2e061813101b15b262558712ad8f018c112822102560c4471496c58dde5a829dbc0630f321ad425f86e3276d5b0e3cc8efead8312ac26895b11f155afeb5f8f83099e3e1ab5fc4b9097a3e6ab5ec47d11a2023ab5dc22504420c4409556b990b60362b5bd32511595ad61ce93e4ad67088c11081d903ce076c78a8ebb2d630e740e656afa966023aa2fc05f03b6517ab56c30502620cd2b55c6f7054d5aa6b54830506023cf2b54c62b0c4218643138e6106064ca2b53c225044204aab52cf27060239a2b4ec223044a5a72b51c0b10e4213c2b50c225044204ac96982fb025a5552b4fd393011d5a7614082610d3600b2b4dc6890e195a6631586190a215a5e992969592521c32b49c2250442) (ReplayFast.packedGroup 6 0x2f26f0c0591c4a04c409d8e5700e237ba626c0430d8e3134aed4cd188b62b9265dccd1197612c42638f8699a33d947b884bb1ed932ee7c584af1f61313696f847c9897562c35d950692df12dc2618f6481b73d9428f8f7680b3036c02c862b0c32098c4b7850c800f147c00348b188b23baa06dc8b113c622c406d805926ce3bcc5e0c4dd2b6125e631586210c32189c71a82e11e3522c606d84052de63bdc02c969907f60c5445889792d5227844fe803b05c22804ac58895113221749938bc11aae5a925e0d6cb1cda012ca2e94f0940339e41808f3693fb3c4c1808e5c93c31cc4a20497991620fec202831501b60fccb7982f100b225e435289fd05c23c64a78936692f301649b3896f84460894236804b005922c61fd8405062a036c77b80591c6a38a470e8139060211bc111822511625174016931513ca02c44b948b18c561864025850c81b73bdc02c840504460fec11288b101b60c544b78e291c3a04e4290830118b6285c57b80a5005925be20280db0c5622c41f996f305e23bdc02c96990c3214341fd8405062a25bc09f8223044a012c01689e112f228045e08a4c92f302c44bc8c478a42395a4f0c9e113de2f061708ae98a4239724b7c223044a12b44b7804b28ba00b43558bc128765aa44fe8a1705c251aa4b7cf171cd23c9c1708521060232ea06dc8b107e61014b7982f11dee0164b4c862b0c3238944f18ae90a1a04fc1118225009600b45e08c471dca0b8406d80b112dd311e50082e11dc92f061f98401095612dc25a961f1e3e3ec42c1858505c23f0c753838106aa27fa574d69900b21b24b6d87a927224d9a4f1c40507f65a9a458c62b0c3211b428640db844608944f089e30059016620283fb044a088475280db1c0a3e0cb588ae91f4a016418b8f2f02560c0c0a48e710a522bda02cc0db1c0a3a947c1806311625ac471c80591c16101411183f3044a098c5e082f122ca0b8462382b51ea23134625802d08da3da425995b89897018c625805509663da2626cf511d425c04b6795a0988f45941708f830dee098c11186210c4e08944f1802d188e4d04a2385cf1d963eb42d48c4e988f45941708f8300c60fcc2008f51189612ac9f78fa906f60d446234c4b85c2023cae3884f0d8e4c947b495a12e052f0602c8ea51c161bdc574840507f60ac415394f506352ba657496990e6201647528e0b0f521bc43bd80db1c0a3e0c03188b1080a0fec5e083152d8a3cba5e0d69900b23a9470587a90d925c449b34ae99d4a01647059699095622b2573c6ef26f522c6111822520e24cb49bc42f9a87e390a06dd69900b23a947058223044a036c6f088b11be64cb46fe8a0305f1001e256803d0a8e42cc47980072d71280e378943e85f33804256803d027e08941108e110f2a147c373947f2e1e379447988f102564b9c49c82fb05f211f2458c3f3080a09a417880db1bc20b84b4c80591d4a382c364862b0446087c11288b11bd2280c3d486f126ce5c4423680550e4600b49a589e10322065c502c3d50581280e7008223044a384428f8a03140a530c9b348b187e6101413482f11bc20b8401d813f1d4a380402c8e0b07f60894110815f116238443ca851f189a2ba4b8296d9029122c61f9840504d20bc46f082e12d3201647528e0b0d92088c11287a90de24d9c2368723090a00b43d38a06915b1b2445840dbad3201647528e0b0d9218ac11186210c32189c11296b115ce12ac25c84c52d7e38d47b29431265a3a7478d82e101b622b47c888b18f524d7a456c22504421e54b568335285a39b206dc031115a22c442d932510aa036406d826b000e058c0454ae7ad6201647528e0b15ce38d40318223044a2f04713932d26f238c4047884f10a24b9c463847d2e1e1a04721937b0a425b1c70e4bc180c65a643648035011e213c426885125ce4da4463955f1c625c3c72187a92e2238a4a8086ef2d423872573c62b0c321434b4e96f107e6101413482f1189611b41f9840504d20bc4b588223044a2b9c016814f12dd2b9e1f9840504d20bc401896b11d4a087c02a848509122b9c5e08cd102923c8c74e816502da024c449826a9e4700c4112822100c65574ae3808f0d02213c992826b02565a840b68e911d5a0a4c89d4c4b844608944f089e318963c8c9b356f180b23a9470596990c56188430c86272de63c6c03180312d621b24aae808f1e4221343d4936926ce5c44b7857138dee1c92b87c7950a3e151ab78c0632e255a76b4e884d26d20b84018969900b23a9470586c92e1e5bc4aae96f31e421ea49b397112e273c4ca8086ef2d423972b88c46d0de2088c1128263005a121439156f185c218ac1118619044a5bc2b87cea50c56088c30c822500c65bc6b788f18ad3b0b8416c96b100b23a94705970f00c6018402f8f2b1e323b1c158969d2682014c7a68e9d03ce024ab87c0312d62023ab86cf211eba55a47564e0b8c56088c30c82251c7e382c170970e9c1738fc7058f9f1f165ac431582230c320894b86970fade23c7ab86c063097200c411282212aba023cae38fbf109e1a0442d96cb1cf25a8409583111e6d3a9602c8ea51dfd5c2e15a90a8ae135c247b684c51f355c2626484cf1ed15c1e22c867118f93a96315861925b6143274acea503da3a52b82cde9056a37e4ad08895115e116419c570380aa3a82b80cea103ce)) (q (ReplayFast.packedGroup 6 0x96e2838f64834f141c7bb40db8a0e39a2069c0d3001e3c1437280611e060c0c3c7940712ba228434186b929461dbc28380db1ed1034e00780871e063cac79e80630f1e560c78986d5299a0bbc02782c7050a0db47a08f2f0d6e5342007c00f01a6043602c840507f601ec18b825a81a70434781873100b2003c03c807b034e0a5406987711f163cdc76989192de23f1a3b8c1a7001e0a5402c807900b600446f08771114a2154471808f01264de4018803303b238d47118e1f25aa1b8c85c8e3a8ee3069c007810d052a034c781873100b201e403d96f10ee23cac76393fb1f2d1dc602c800f00f201ec02d8de112361e947978ecb12323eb2069c05900f201ec02d82fb0232034c7c58f2b13d6545a069c05900b6378423380d31c7e3cdc01886ef2aa9034e02c805b1bc2021c10f877113d6545c7148ebd2b7a1e940188f1315ba260455f8b1d011e0b1c27a884d10a25be44578e91066a054c06949eb80b2016c6f088a510aa023c0188e248ee338e479780312d3e545a14ad5b91f3e12fc7c1410d80b2003c03c807b034e016c6f0878313d62ba4086829505f65c846f0805900b6069c007807b00f21e0c0868bf11c7e38a43b886e32a2e1edc3be8e47124e36525f8c05900b63784018808f109a1df402c800f00f6016c77f95171dcd2ba602c801f00421d1c78149eb8f061be448d8f8b1c6a3cac7638f831f2e00c4268969f27f5246e3b8803112365c7479b8ed312323f1a48dc4bf2b091dc671f8e231c52392c25f8918852b003c12dc087285904367c58e351f0600c42689584801f069c0078f8b1cda38d4b6c94c510aa24bc8558f82801f003c0d3805900b6378408684bf0dc6096c14a8031011e4dec426885526d224bc48d939100b601fc72989171d061b8c78186d500421d8c398877123f23a04aa3491b80b201fc29085291d961dc602d801f122e533c1438e191e063da47d28fad0e62246ca5a8fa8852b1b8c25f8e1d2e3e21349b484950a4238e212dc4bf04b600c470e8e290e6638e212dc3fb080a0c540438059010a1b8c25f805b1bc23c0c31586210c32189c110808f109a21543be9369125e125c2cd825b1cc2501ca1a9329070a1cc40e882951d0655fcb784295811e21343be8971012a39d41018e6484b712fc02c805b1bc2023c426877d0dc612fc9bd8521297a3cba0d4c6ef1241043673c8de1010e052498d8f9e801f069c02c805b1bc210141fd8221273241c4b8b808f109e2134992936915d2119c3b882fb062a0a7c03f8295001e3c7c71f8e791da6096cae382e1018620ec3408bf10352125a007c4671bc2016402d9071011e213442f93690dc6125c7df8e5d1c4e3aec061810d035206ac4f5800e9f7f378402c805b2b0656f49724ae99f1625e44898f188ee30164b498087058a0a746f0805b20e2069cb8b808f109a4da43b886e326f62ba4a2895832b7a1e3c7214ae99e061cc43bd87832b062ba48b2477180b2021c162829d00fe378402d90711e06069cb8b808f109a4da44279325003e3c7c71f8e791da6576cae3947f122e3dc43628fbf1f8e1dc47e15717ae2e5c8625f971d89723e7ab8bcf8b2db313447c15693810e5c5aa28ce5d292a3c827d8c52926f5069e02c8087010601f40d382c52e2d3a9e79b8f3d29723c9a0d3c08700b2020cb8e82c707f601f420283150102016c0088de1029251440d38e7909a239c20d3c4ab010e3c0c75384d12d26134c7658e391e5e587c7cd803101860c042c281a71d422134b664ea79c7e3b4c79b8a011f3e00c406184cf034e3ec442696f92d9a3a9aa28c07d0102020c02d94511c7e3b4c73c8f3714025b62a28c05b0106020403e96cb04425c84b548ac715ea2bdc24e8afb28a239847298e7d1c3a068c01894aea8a35c7c291884d28a23cf2b65ce711d9638e4797971f0062030c18096caae43007c78187310daa008437d86b100fa0204041805b0f4a5c847308e531c3a1b94018808f109a21543be892f27f61c3c7418e818d6e1edc740572181065c7c426877d297a3b9ab8fd4c51c495c76043805900fa5c5e0a4913aac2b3cbc1808e70a99b013cb8b5447880a0feca669615288d5c6e02a92d4828f01340a3571983f202d2b8bc6d505de0a02b8ad2d32e23051402c5705860e14a482bd05718155c0e008804500b15c0611182250d521aac01656f38eb203f2b78c6f90ef55b6e46894c0a2c3458442751e18d8a0d548f056d98062531406196cb834e2132aa8c2bb2aa15b1e18081e1071657449c98288ad8b160c3f056c1808a02e2b5cc223044a098c041802ca71b4e3413756b783c2024aa2cc36b0b251a3618386e90a4651620d3c25d10be1df41468289021a1a340d3800ead6317f42f984a0ad4f517498a56a58a423bcab4ec66504915a660968126ab7312e4b60555d802204aaaa5d1db08f9541e35a870ea9eb01ec09554c3965e51ae59d882d162951067d294071e5d3b860d587e91dc150b6110814f024d2fe66438c5902162fe2a0ed3910a4614847c853eb8106552a9c8c62b0c4218643138e712652147c7364ecf8bba068c76753818a42316a993c4b727d52c461108ac915e62c440858e56a5ab088c10f941ca277378456f4f23ab165adc19a4f1ba9662562775c4b92ab93a961819381280d38c696a94c89c1712f44a74df383c6168caee4de987a2) (q (ReplayFast.packedGroup 6 0x27aa1dfc00f14063c0a152c02127410436781800f1406018c6f0808f10a6230c42693690efa213c02c846701a63c0c00786c90c56101431083fb0c32189c086831b12661bdc03f8e230d021a3c3738e4326523b64ae380c328a220ec158959902a60a941a6970d070a078422c83be9c4718ac31086190c4e4dec71193290a423e92711c51f0a5239c264fc087029d2fc637386ef1e7924ce24696ef2d525722465cf05280e3b9a14ac47d25be09ba069c01100b2013c0268051005e003c20283fb01a624cc37b8c9f052a388c18d82a7056a38940318bf11196079c7138091157621349b494509c4f3ddc73481352a91232e0088059009a00bc75688cb1c9e1b9c7d84bf19eba39943738bf095772aec0f393f5113138967b28e9d1e3239b47a686c7026a573a711c0d3193e0a54008802f25a604b47798ef71c3b3c1470cc51f2dcd327e00789330dee50fc78149339266034c781800f1406004402c80511e4e3cac259802f1e7a278c3738e6117e304d47d8493381a63c0c0078295140624ca55fc6ef285524ce143802f0022278c3b88e6d1ce2450473e477180c20a1c09a808f109a1df49b49407288254047c84295802201640288afc81a7004402c800f01a650dc03086f5009e0134028802f002e004400c8f030d925c2414a87711d1e3a840a08921811e213c973955e8ee30144b848061005e1dc4427884d25ce1df4a03847d009e3c0c34086c7051a3c84422c2fb0ef11dc604794c102823e6a14ad70900c23c0c74c8f171ed23db414a8141298252bcace884d1eee3dec3be87310d621edc7bf86ed12425a8473440d39dce034c007801100b2013c02680511e06186431387710b2224cc0a08f691d423e6c4228569056a5c2ca238fa51f5a207c64f4933801e004402c804f01a63b9c3b88051005e24cc55f8bf103d2024c427885325ce230c70c8f492ae23c5270cc01100b201440278e191cbe3c5a70cc34f2b2d2fc67b68f1d1eaa2ba636395ce95771b1ca9e4aa5954a2ab40b28aba954b05b40b48aa4957f189c0088f030c420ad49a0970b288e172497c4933802201640268e8a908b3da475091651ea2539c7cd4771802250da14ac1e9052a3db2069c0112956003e781800f01a63bfc26884cb0ee10a560ec81db2dd5096e130804f0059034e0698efe81b714849bd40d3801e3c0c06d80d3006e1dc2069c00f01b60a5406d80d304b624cc02d807d108a3cba499c25b01b63cbc03086e52d42211673881352d3e24ca1cfc135011d096e06d80d308de003c04196b9009a2114096813504b64b4c727425b957e04b423796b9009e020c35c8fa5073e1b7c3c78929125e5484992885517e20244969825a957f020cb5d89eb826a39c2465c1351c9d2116069800f01b63c0c4f5846f2d72013402786b91c3a020c047825b2d760e7ea5c8fa484b7017473840db81a6003c12d80db00220144026804f157e05043d28ae92d76386435c8e1d2972544c7908ead0dc2573c7e98f5d073e4ec417d88cb11a623644578857108a0cdc049827108a6076499048cba97215bc4658fcf26463eda70ec011044224a449792e7264a215423f808f0126017c0ec8bf11d0e5ad4b728e9497e32fc4b594e1984423c5c74c86bb1eee1b7c3878929125e4c9442a935701265b347a481d92d6a3b0a574c7a500a20504027804d08de3c0c70c8f171d3239a435d805d011e213c42a9325125e09c438783550dc21b7c7bd8f7f15d23dda70cc7a502824d7411088d925ce215c494808f0126544c02e805f03b21b847298e83074e4f925f8c16904e12ba639887b70da247e255fc141001e036c026801104b6034c55f808f0126018402f81d91d223af4b7281e91e652afe00780db009e0134028801704b6034c42a892f157e2ba442a892f109e4b9c2378f031e4e3a9c74887a50e621bec2b795131e821b843688f450f6e1ac2574c855125e56ca55fcf171e261ae43d286e50e1d036e12d80d308de003c7818223044a5ae42838141157e2ba4047884f109a4b9c3be935d1e2e3c9c1308933005a01f406d4ae98446089402d8061005a09847894abf801e096c0a080d308de5ae455f8f030a0e213c42a92e7125e4d74ad98f26957f023c4c0c0611dcd096e069846f001e021c781802f006e00d401996b90a0e3c5c74c86d5299a0bbc142836b058d034e0078f0301a6096c48dc0370a0e3bba14ac7711e05096e781821f044a0a5448d8abf025a03f44c082d905de236412d9164957f246c7818f8300c6023c4f5c84f25ce2606ab987709237050448d884f2b6d246e973891b26ba3bba48dc5071e050a56781801100a2013402780ed052a4b9cab98f650ee23c5c489c1410f4a560a14ac2950446088442788dd011e024409a81d91de61b8c24b859b25a6073c72781db1ca50a56112822100c6018402e8f2b1cda0c44090425b908a244a069c00f01a605047d28f030ee200dca5c81a78d72459a069c00f0446087c11080d3052a069c7c8825b29721ae4494892f25ce215423f808f0126158c02d805f03b23b1c0e6839d1e9a079ca148e9c84b7096c78141a79e06018c371937b011e213c42a92e7125e246cab981a692373c0c28f94b90ee3141c7b4429584c63c0c1118225000200bc00180370066069c3c7825b215a036c03d802d08da5bd474c82ef2d063dec35b94d11ed1) (ReplayFast.packedGroup 6 0x227ca968ea092672fe404c92a115e9034e0698efe8ef3034c111822509561de445884e72e0624cc7c58f9f130e279c79b8263005a5c5473c81390a4227c4058897c93cf261c39997151cf1261e03a80711e6e1ccc73c4933930e24cc4f349e3843e08944f149e79e06087c112936713c70bbc07e4987a6ce12ac7818405043e18841fd8627044a24cc07e82d90e9a1a3c02d807500e201cc3b883152de2173c00586bb052a25467b28f691e4e1ccc734468f843e089407e82d904465174347802d12a21ae414a91650f4a261c96988ca92a33da43d2898725a62482347d2d30d1d24e60378abe852b010c14a468f84c60fecb4583bf0d1e5aa450b468fa83a4e443478f831f4a01bc4a849338162026cb768223044a27d44f9802c923715bc1aa94e28ef3003c6f787790956034c78184e71266011448d810d1f163cac7b28f83028a1474736493380b2026c050913a92373c0c202822307f60894022810d0162051404d83151236585462389ef13e200b23bccf030446089413188b100ea0164022810d005a02c4b8882f993e23bdc6238ef281a7003c06984eb1bdd034e78186c901a6589c0698f030d924d7c069840507f60c5c17c88b100e25aa449989390ef226066f0840507e62b8c56882bd05e124e66f083f307f60b643948099057e3342499c0d305f20044458821f044a24cc16c877901f924ce78182f90022034c02d88b10a0e01c43b8877981321ca23b8c7791e06087c11280fd05de1dc23bcc62b0c4218643138f3d1eee3e947c8954326511dc6b54840507f60c5c3bc88cb12421dc4448877d280e510409c8e6092433da409c8e689197459409c8e5c9163003c6f7477180861b1c13742f9801e3c0c02c850705f201143b842f99e06034c364945d0e45034e0078f03080a18841fd84010c4e1ea406986f70de61c6418b82f900b237bc03880730b9e0eccb54822117e6319462e8ee118a90be606986f30dee3c0c3d4800f0a0e22c4008810d0ee2188430c862700e6025c2e7867b0c05034e78187a9001e034c02c85071162232c086804505f122c64f1840507f60c5c02c822307e608943b896a9008a117c48d82bf1162283c508802c9237088c11289e513ce00b2465c2f900b210141fd8145056e0c6c15342f987e60fec7008e051c2237f428f84ad190e0ad46fc845d08b235e2069cf030f521b24007840507f600440698507021a0be403a807b1c0238147088dfd1bca0c6ca0e84ad060a341a17cc2f90ee338047028e111bfa37d4256914085f30264393410d843e0894b7940d3801e37846f7936707f601d42028071062a0fcca368099057e11744588b10801f3c0c202822307f60894043800f01a6043417c88cb04c61bdc48d877115fa11b4283802d1bc201ec18d81490ef20c149c88b24923712acb6a48cb9e06003c08684ab115a043417c96bf12361dc418188ca92373cac25c8f2e91973c0c08682f90ee210141fd8317001e021c57e8507286201646f0805b0ef2052403c891b114a215446580310066387a48dd407288212e479548cb919612e474e96cd1d8d232eabe8eca8ef308840938af7283a4e442948f828ee33e4425c8fa485f3034c0078f03080a0fec23796b905f2016403e83150ef25aa41fd8405062a021c0a48de115fd1a3e7978e610a463cf217cc10d09563c0c283846f01a65ae4202822307f6089417c807d2b625bfcb7e802d062e0c0c50e42f99e0611bc06996b9001e10141fd83150ef20434255800f2ac611bc06996b92d520fec2028315021a12ac781850708025bfcb8496fd27a20ecc77b84c51cd23b0c7bf8523072233ca086c2f9021a3bca1dfc40507f64d8217cc2f901a63c0c23796b90a0e1a3c1df92d3025a2604777846f2d720894111802d04c21dc401b808f109e4b9cb50868108f90efe23780d32d720efc030805d1cc10efe1fd846f01a65ae42028315044a088c347802d04c25c0417c800f1e06141c37a943b077d1a3e17c800f1e06141c23780d32d7210141fd805b010201f434783150ef25aa41df94cd0576232c01b808f109e2134973877d127211f4a208681051a398479e86830f4e148c3b748cb9d863c9c7bb8f490dd24e523bcc6f50ef10efe34783bf11963da4a2080372d3d0efe79083bf1eed232e3ca8771280e228445288c710aa151c0478523006e39a23b8cf131e4e0efe01a892085f3043406980591bc20be402d80211f065ae4040807d2d950be69b38059004237840698f03001e021c20283fb077e0be4b5c807d062a052457a96fb2d510be602c805b1bc204340078f031c6a22b4018808f109a21443be88c705f10efe9b3805900b63784086800f1e06136c71a8031011e2134428877d118e280c17cc05b1f221e54a0385471e5601eca0e410d801e3c0c031810d006200cc1df8de126f241c470f8e39286255a471d8e2d03da024c426885126d2231ca138e4b0de65c3c17c43bf9e06246c086c3bf021a018c24680d3001e3c0c3b8883b11961a3c047884d26d251444999391283a52547d2493380c6023c42792e71e064dec37385072abe3dda465cf031076098c1118225044201ec9d5802d025a11b470e8063011e213c9738f692abe459241dc2b129991dc6031840507f6088418b8771024e04b4047884d0efa232a3b8cbf1091a1a3c9bd9391283a1dc4797468f8282))))) (q (q (q (ReplayFast.packedGroup 6 0x542273ec04f278139e61a2840a9ceb04041244e718356090a3fbc6990d2a1fda736c255252239a603c81249ccb008c0e94c5f864e317a276c4f729de13b2730c0750545397e240850a9cbb040c33182489caf12042fd859486bf0d7c20549f18c9227c2729c29301660b1a39bc2d10e6d393e32f82489c9710b407d82f692e709cc4b983789c8f10a40c64e438356197c1234e3f8c46142a71ec63b2ce51f163e289229c7710a493f4e39884e09ec71ac2cd05e538b63b987750d6138a621e95fa9c4f1504a0d4e25809a570a711c03f2b39387e25690b2930711244c1447f896211fa70ec0612d8d384609c93269c0b1b94a834e0180c25b726fec4bd2dbd25c625e897086b310541ac4df98c8254ba6fac0432905379625b94d09bc31b8caa34d7985625532668c4c322651476261851c997701849ca4c6580264f2a62ec6b72dc50a3e362828e95d70c9c575431d813a0c7262cc65f2d21311e01996cc97f3105cafb4bf3884e583228ac4d30a292fc601f95a0900701b4a43472f8076557a10dc067285d055610d8154867f097c19f421d90061cba062c21d018920e612f883896230774a114951883a254257ec0432abd2bee03795c884ff1b6413f456f808215ba571c6fb2b192b660fd963c959701ccaec40ef885a03ba0c6c649031925fe02a897e95870204abc4abf88de4f4248bc06d122d294622594808edf14a43c486e7060a1cb43b748cd843e233212bc22104ad293621182388a071b542814a1788de5ae2509c05727f12846212964e941f193cb354a01857a57524fec083270d27d602b93c493e7112cb3b49f1a4fe08ec063817893df18dc0b2841d045927ae14993ba93cf18e4b3949e5852e1dd496649e39c7a38ec31645af8b5e091a4c3c65f0346091a4c1d2b508b92606334867a92f31134af14975836e113c1d4497387fe0fbc13982f292df0c5c18d80c72c0d25b621395f306f5254631d822e92670fe41f689218eb20bda48dc64d047524263af8198919709cc16448ad8fd23672281c04f05de0a1227ec4fd0a0618b223fc0370d724a7c37186b9278e00dc494892725ce4da423f85d71c291dc632d8551121216b23aec0612a2d1a3e973932522bd1a3627489408a9301cc0ab81f903a50efe0d181a518350be663183271901096e111822504b50a3e1aa8270821b537414640d387160a3a050c07903ad026603c812a801f003c04c8dee813f0f5c1604099813e0264038971081330fec2028f0301a6027c05082f900ea0c5404c8077021a3e1c73a8f3306024e047cd410d9e06034c04f80a105f201d404c807300ee04b4310862701a6171c1fd8405062a3c0c0868507077e3e0cb0a8ecb0b4631721dfc05b09563c0c25a84cd1cda38d47958f8b018622b43468f9085f312acb81805928ba141c98a810d9dde3bec2578ef28143027cb8180d304460894050810d1cae3bdc17c802d08de5a944c342f99cae0fec131968b14260c04773410dae06088c11280b1021a00b423782f8821b0fec131968b13ca3b9c1808e568143101431083fb0c4e088403b809b00ea01cc04c8097062a171c62c854912a1027eb818f030446087c11283bf0956027c02c80fd13c6141c16c810d04c600b4237868f2e2a0adc050896c821b027c02c82212756027c02c97031e06278c1df84ab0a0e089410f80fd05b2101411183fb062a028408689fd12e625d4016410d877e12ac7819703013e01644f18507044a087c07e82d901420434111875d052a11bc2718f711ed200b43d289828143248414a88ca813f0efc255970301a63c0c310862700ee01d4050809f00e201cc2e387711bc2278c283875d00151dc61fd8405062a08845688aa915862b640d18950877f034c1df80591bc20fec03a840500e20c5448d877100ee188431380730b8e0884500893312a22b5c04e8aca92a33af41808e529267585425b84cd1f0d246e03b86210c4e01cc2e3822115ea2b4457d8ac7013a3b3c5554771877e016403b86210c4e034c03985c707f601d42028071062a378478188ad2d521dc415e8ad08ee3016403b807107f601d420283151bc25aa44c08af515f62bdc2478978877f5c0c0698f03043e1884313822501fa278c28382d9077e517402d807700ea01c403985c700161d7465d86f10ee11d76112821f01fa0b6414a8950877f3c0cb81850713c6034c3ae83bf017202dc347846f2d724b4c16181ff1dfe3b9c72b8eb51df63bbc372806b27051a3e7818225043e03f43a682d913c604340698cbb0d1e3c7c7b882958d8e0a521dfd7031e06089410f80fd0e9a0b64086805b00ee01d403883bf0ee11d767819703021a089410f80fd0eba1c8a458c6c70086246a069c8b101a601dc27097032d4d1de605b80b904160b0a069c00f1bde034c3bc8f032e0624cc02c850712de3bcc77b89870a425c5472b4987844608945268a51005925be4b78f8309623da2499d70301a61de4781840507e60fec200822100ea01c418a89871e563e0c73694bd06021e9409c88a1126622bc4b783350da64ff49b7850705b225e42c28281050a0ae41be498780e2395c3bc80d307f601d42028071062a01cc02d97031e06087c1128221130e2fe449980991bc204e428380fd13c63da416c91650d720a524c3c4671e0612c425b8f691e5e3b2c369936f0a0e0974a5e85851c72) (ReplayFast.packedGroup 6 0x40f2564cc05180e0c8c56455d998ae578c6244acfabb22b3a601c6a10d2a1f6a563c4b9228128161398a04923703c448d4ac5958e300c1938ac4958f0c841968ac6abdb360c2ef8d7aabcf2e2c2f08d82abc70c8c56a55db8ba6360a7e1c3bb15a53a667e18e9895a3176c2f08dbc959f2b3c56855d9865a0c9c62255d58bb6361a732c01b1cc92b3e1908aceab9f4e849c58e42ab9300740088196ab8f0ed405f55c383463f4c4c355b98f8620625c2c33d2ae52d3e5a78b84ab6f1b2496755b38db21f7255dc03715755666048889304dd30ce03c81ce814356640504b4f98662d3a43ac07110ea048aad2c1ff04a9568600980110245567602480b4ab33008c00e8120872b10f41ca4237888e117a0bec64d02fa08da185c1b1061556361e680be846b10b411a4e75888639d2a6ec16329b907be0f78246881f0cf4a67435b881e0d6a11bc0f7046d55fea1f87b7273155f62ad862c87270bf41c947bd8dfe1ef2abcd573110d35be21e84451add55ce165841510b1392e3ac8e4a8833106440853b38d42503240dc81b12124ecc6e8557187720d6aab1c01300460652336c66d0c59557eb299687032955362188110aa8f108ca1d552f8846044213ac2752a5d550e217840a92eb0a4c1e78974a99f105ca6793a0a77b4bfc9de8592aa7b10ecaf64357882e058c1ab8bf8aa5f03e4178552d885e1d7c9c38816a8bb362ca2e8d6caa430d241d555178abe1f02a83d061027e460aa7bd6770fe93dc67b88d6ca9df1084a1d481b9036374aa71c7390f862042484c42f121153760b48bdea9a3098413182c2a99f05b496c54c584ea03e417a54b58326059487552c388964b0aa55c3470759525622594878842117aa41c755102951761db8d4a90c3119c43041f3834607ca95dc4bd0dde4aeaa28c7210f65502e161940b058d511e0818c58a8831124b16543f8f6e1fcaa1dc4472c5950de37a86b0a85f1edcb3f87f2a85b112c979542b85264afa430c06f10c22beaa14c4450cca112414983cb285222344b3845d07de0fc41d58f05062d50a61e584450cca4ca412380ff03365076a0e8978a8470c5c1e7941d87fe27aa7e7cfcf10f90c2e1a389ea81970c2c065541b879602faa05c0492cc94fe602693c0a7eb0a7c18a53e587460c529e8c34708154f2e3678282a78b4e2c9944f3382c63cca9d0c4170c7205b41164e43887a390a9ccc6950fb94e5602b940a86af21f445c8356872b06ac32f83952c36091a96cd2d906b54e4600a801d01693d7631d841d1eba25429c3c2f705e64e0e0279534a703013c0268378a6f335b46ea8f718fd2371a75ecebd1f363edc7b84ebd9d7a57fc7b853678e420b229b0d3ab00fa01c4278535f802206429abc027003203f2995c665088a091a3ebc42b0fae191c40e5329888a5a72993c4ab15f93dc67b88f2e8bc7178c5ce4f719ee23cbc75e9323883e4e8a990c2d301ca549298dc6cf0d960dfa619c1a5034230ca97cc5ed0aaa4b9624092fea5bf09941318316a5ab0de47e18280a5a701c49d552b58daa1d82956c30927754a962aa85ed0c8a12042c74ed990b23b62950d13b00fe0c528b3c43d1cb939e64038e78a2bf0134027837ea2770c6c18a86fd055144ce322932a90eb004c05a42d790ea283a065c0cb05ad42ce7a68045003603f2838c55d0c593f4e4448fcf90ee07ca7e3cfc32b4a0de27e1c3790db20df27b6c65f0bae3db20f7c88910ee07ba7dfc64b10313ede2158ef29f6301c405a4fad80a24f027d4c66b04b13e6e7cd8d8a9d7b34941918ebc9f4b1fe400893c09f3f1914285483d907a024275ecebd19b93d764418f5c987711042218c3a9f373c546ea487586de594a2d7c5510cbe16ba0fbc87503ed3e2e31c8f8a9f2f1c5c3d647418e8231f27c8c63908263e2e0b2822c9f0f01c403a83149f0706ecb184c5f98be31f27bfc3d1017d3c4e0b296689d7b3c4c75e4f7b8d461aa43bb47ab8eae1eaa7b2cf6511113dde20e92a49d7b3af46c580bf1ee30f446544f6d8aa216ba7b4c34107513d9643b81f49ebb25844084f5584aa01e49484f518606472a7a6c04501693d2602280b69e8b04047ef4f418de61fca79ed3e500e602d279bc5610c593cce20e95e725493cbe75e8d8a9e5701cc0e94f27808a0bc24b6c27b12d93c8615083169e3f112c22d4f1d86360c5437e8f1980ea0aa278bc04706fd38e622892a698eb1d4c71c45e39b3e178c6df47438cca4d22114c15f04511d065b183bb18e908a606882288d071d0c34187409e2b20ac6e84f1388562422782c7e50ec6208277fc27305e93bde3ac82f49d7b3af46e94ef38eaa0662777c07100f2083a773c20304a93b860de849d0b95144e30986230a253b6644382429da70cb466e4ecf84ce3a3a763c75905e53b0e30896229ceb199473a4ebd904e375275dc1b529ed3ab603880b8846b03ec11a4ea7835e584a750c44104913a761118343254d3a4608f8e909cdb4a440638e6c9d331f6c1be418982ee06240164e5f8c8a397a729c7211ca53a56240850e973303444a848db87fe0fc420288da969f2e640d58b4e9d2304740164d6382e600b260bc255255a074a5c2cb851ac6068c60b4e8f868600b2743c645090238fc2c7418d8c9a10a40c688cd24fe095c6328177005931461968c509d07014427b48dba572236c2054e81809e)) (q (ReplayFast.packedGroup 6 0x1df4a0394c7070a0a3417d87f51012166c24b9742ae830ae477697390efa025478850b1855e3ba213bc40307fa0abc15c9741075611bc0248809100e185c31282612e621ac479486d904ee3d0c2b78e930a9207e40ab85bb21615d0623788090c52102430f861704c21bfc99887bd2e623cd436a86d91e523cec35e8f4295e32bc42549740ae875ccc7c95741855e5d02578c2af15e25d0677a806f1dd15cfe7a7806f1e4933c6798806f1f092bc615782b915e233c4774573b88de0af4404880704c21bec3bb86b10daa1eca678ceed071a3c42578c40307fa0abc15c83ab2e721df440484072e760c545788cf1297a0c0cb9e8e7e99e3202473183052e7a3cfa578c28b19e2398c0588f3102722bc2b9dc2af2e721df4b9d828b1dd15cee157880905f65cec7a383031faa5cf637d8780ae770abc77482af05725ce418182fb08060ff41d58073129a5cec05980b108de20244038261024a39942cd849b0fd61ac43c087b50db23f42b9dc2af0572100c1fe83ab1ab55ce615e82af0572249c5c68f00ae6f1a543f857338df21e02b98c809100e098423686db0d611af635e856708f15cae17d8780ae4b3ce41c6840707fa1bec18b8fc1060633c424d80b309c233d45ba8fb30b4a07ac76a85491d514ffe2378f391eb220242038629100e102430f83fd0c2e100c13086db09ba1ef43588fc907561bec1c683171f820c0c6784b8d9012201c130972508de2e3436d86b10df65c8a5c6c46f1012201c13093ff0d621b7437d8b8d267e3de29ffc6d50db25cac3728f3b1e861e649ff572b92b253247e65725ae465c94b97972d05f65cc4b9597331ece544c3d28f84ae67201c0378afb114a238c9ce859b2e665cd498c94df1f015cd63d28f6aae6701bc35c95131bc225543c194a51f5d5cc67a78f4b0d7237847a9572f8dc61b94796572d8e261e0c094572b9e5a5c2479457259012201c130846d0db61ac436e86f92e4a1c4c3d28f30ae4b5c94b9587130f4a3ebca328f84ae571c4cb94c7a51ea55c96b92806f2e523d5c7b193fd18ba3d82b94d4c92e523e747dd87a526315ca69fe8fd726325c9e3d28faaae4b3e24a6493fd1f295c8e99f90ab1f4d24e61818938ae433ba4a5e8e58ae3f3cd4a5e8e76ae3b1ae435b8f7caa971afcaa5854cae2f109440c571580de0432b88c2e304dd5c36033830102195c2e03a8049055e02e2b84c6b909624f1ab81c6f50e4d54c632295310b2d0436372810c828f011c0a353e587fe4f92accc1651f9e3e2aa44c7590f5d4e0e334844b04a9486e0d0934907723f4a487c2e32b3123061b693828d174f842d1868b0bce1f344a2890e917f01cc02394888d0f1e5475243c187160f0445f88c10efa1a1a460c8c1117e25143be921aa6cb1a2c3e65353a6a650d2045d36501155c06078850eadff0e143be9434adfb01c405b54b7806252dab7dc035011d5be6030808ea73b1bbc9ce521b8f9a1a2ca9b5101a2ca486c1aac35522015bd631186150b1d5b06b5396c0ade719142c742a780ea0a9a9afc01d26bd5bc64778672addf3ddcb76d38b048d5bae5fc938b130d5b9e2108ff2adcb109477956e38dea1282b6fc41704595b7603d96aa849711141254f15905a3c52729c3cf1ca538460348e109bfb00d46fe4c65843e3192666c413199939c621e8e7086170f3c18556d988463c7a753c1751d4d0a3e01f828eadab1b2c5895689882e5a22a8bc34b2a2d2b8e0408ae2880b1014007873907e60bdab66c03522c92276037889ca9371b94a4d45e980f217a24b7d2df12dd31ce0cd8c72a27301e489c513580f244d2439c06f10e54d3e232934ead9710f42228cfa92db1b2c4b656c78b765aa2813d0270986412249dc5e512755afe0118190ad77106c11756b986fa5ad61f683ac999b106c66648ad915a356a2aec1730ab95a4636696909f3f16147cf56b3886e261a750c1011d415aa604084a6ad4f006c00880fcac371c0c3584fe3974e17946d24fdfac363f7c0a0909a980b3014b5381411fc55a9e60290d0aa3f488c813951f20915a9634a84a6ad43106c1164ccf8646333a660c327065a3302b4fc3f707da0deab4ec06126315a2e130968aad27193c40e4ccd883a33320bdc55902f548b6265922c8313062493f5477860651dab48c0510915488e91192390966492ab45c26505e5547e2589032a44712fc2659222978b1ce40074bbf834e544a2aec55d2a3d2ef65e28bbf064e2ef25e2c32d06462f1274cc55f1d3151de3749476ad071b342454d858c6618c46c2566b8fd2361a577caef16060c8458b564f9b9e174c6e2563d871a31da79bc64b0a150d160c892d486870d0c20183451e6d57d613095f4ac5b03b4016417b868605eaa8fc3432a3d588e0e8815cac3704d409c90028243004c00881209ac701346b155f584c60b0291fc3c70591419691f9259097e40f282ac4272be93f6684a918302664182097d0551fb2419409790029fb304cc09b8fd8ac2b01dc02480b8ac1b062c1235055a136415409e8fdeac0f0124756435f86ce0d7a568c20f06d6084a069c06b01a52b265688b9b0ba62e5a562cac5159157eeafd90650276400aafdc13f02823f62aedd5db1b0d57ce1a195f2abef17842f28d9aabe705cc0ae55d980f201ec7b44acf959e5762747d2b91d1e102aaf1c305060245ea602c1350272) (q (ReplayFast.packedGroup 6 0x3d7c18189391a1a1d946844a159e4a2024203880707fa1ac45e783171ebe0c0c50a8938979f3dec511c72114b528565118a150eca1c845494b8d9012201c130846f14c63d64367943694c708d438382c694a7160c3ed4a379f123dbc7dc86fb2e6126362659580894b1ad4b68427788060ff41d48235080e187c31282c704ee129438c86f10dea0c5c2e7898d1ec63d1c7718fd507162e324c6c3fd08060ea44c68a371473101c1fe83171e5a33c47c94a37880e0ff418b8a371d7e3cfc1c785a919f235ac3b38d64946f0e3451b8b8d1db528de1c685a91acd263620383fd062e100c1d48f251d823d3c7af83910b524ffa439c38d100a35546ba88271aed15261fa83fd08ba100c1d488731e9d1296130840307fa0ea411a82c70d9e09dc40488072e621ac4163846f08060ff41d48549094a1f1c4c68a339c363e642598f80931b28fc1c683911d811f1e6fb8f2d09663ca22a4c46f08060ff41d483f509561c842a4845d0f8e3afc7a38459071e28ca3e3c7c712970e3451f47c79dc63ebc1c587a7147115267928ec11e9e24647b144a58c3e189423785cf08060ff41d48a3714a6298c3f48f631e8e0e2c7714289851238247c484b31edd0a261448dff097a3d9a144c4af0992380a13bc8071e8108d615782b904ee12ac1448549046a12943e3840307fa0ea430f86250b8e1fd2464cf5709763d3a439c40707fa0c5c7968ec91f260e2c181845919dd1f1e25593310f8e5cc4abb93fd0b0a21cc7a78f2d1ad23b22439d3310f8e16149fe84b715e21be420183fd07521fd42f7972f10e61df449387a30e1921ce1fa840306fa23244398ebf1d263d0c0ee8353170523267928f5f2e7e501a439c06f122a501c76d47c788060ff41d487c709623b147948f4b07163ca4203880707fa4b1c18b8b8d1ef11f1eb97840307fa0ea47a78f2d1d923d9c4c686b90efa249c38688070f1e4b1c7c942358a920a2413b84ab05720abc7768ed11a6a187c31285cf00920fd420186db2aee4ff42b1858506fa0a1411a87c71ec63d1c7718eb316223f5a3e3c3f508060df4b9783fd07521f1c7928ec11e9e3a5c7b083910b52054c4398d3302c62f3a3e3d72f0f8e3afc7968e931e860e3c2d483531a651f1e1c687c71dbe3a2476486b706a61ed44a594348f8f263445188c90f8e16a46b4cf9516223a7a3e3c38d100a4f746b48d330fd61f1c7584ed18c3e18942e7840307fa0ea47688f891e9e3cb47648f99071616946b34eed8a9209dc255861f0c4a3bb42e493e8a7ff0c0c67a4eed8a920a2413b82b9055e3bb2784c6db12fd3bb677c8eed1e223ae477484c30f4a1b844c68ef10efa4ff4493951b1e1142c6493877d2e4124c66b883bb1b19152613b84ab0a9224c467bc5bb202524c613b84ab0a9252a4039828905720abc8588cf70f064ffc79a86e529d224c29ffc4c71de133de25593ff098e53a467b53ff88060ff41d584ab1e6a3d5c7dd838d1ae21e3ca758fb899ef101c1fe831708060eac7c08f291e963de41c6878f060633da498cf351eae3eec7dc8f6f071a0c0c35c8931051542c620183fd055e0ae413b84ab0a9252a41d584072e621bec18b90b11e6a3d5c7dd8cf11f7142c615785492e621bec13b84ab057252a414484cd1a353eae66f8d270642363268dc40707fa0c5c20183ab1f5e3cc47a98fa719e30e345c6c30319f1152615782b904ee0a2468d84ab0092152469a95772a8a16f42c28cf08a9312ac02483fd08062e341d585491a3655146788d359a6a12dc2618f669a6b3e142588f6a99e35cbc2558049080e0fd420186db2aee4ff42b1837d050a580469a84b71f5e2bc47a98cf11e623a8c7d5838d0f6a531c1a9894a9a6b0fd4201837d07fa0eac7a78f2d1f323a7c7ca8f85071a0d4c3d28d349f8b12dc7ce4b8d971a346a76bced7096212ec7b74ed79f12131c7b34d1b9a363b4625d8efc9a373e242668f84971b3bd42558807096212dc3f880492a8a04b410083f508061a5437c860119e23cc47d38f6b0f1e4ff42c28ea506fa0b641424af18d6e3eaa455c335115622bc3be892b15f61c3435b8f428b87148c6794289857a3c0213bc2b9055e0af41fe84032e721df413b8f591e720a2476a8af11f1a170c99884e11f920eacb9296c695e309dc15e97390efa0abc79c936900de2beca1a939d280e0bec1c297410b36503c7e045c3857a0abc15c827727fe11bcb9c877d1eb23ce440484070c52102430f83fd0c2e0984b9d83171f821ba4181828b0b860e343de8fc88b873f047b98fb30c2e189436a86d91f7a3f142c785670f121eb468d4289901201aca9b838b280e1b74144972b1f8109deb9c93690efa0ae4157880907fa100c5c6892925ce09dc1d490b10dca52f457885c3100e187c3128ec11caa3b4403897431dc63b5c76485c700de1feca0386f91db53b5e40486290812187c30b826108de1bfc3de97310daa1b647628ed70d7a3b7aba1ced10c3e18943f2838d28ca17241458ec9060615b476d4af1a97a1b945788ec11caa5d0c771838d286a0a2c764830309c256c476d5743a6623b240378afb273a501c17d859b281e3b6a578c6e51012170e035953727f60a34a038f5f1ec60becb994277855e0ae45c6892925ce170c36e86e504ee5cba2e1d7390efa201c57890b1298e0e14ba097430dfe170c3fd5743a6d2) (ReplayFast.packedGroup 6 0xa6e49a87c50e79049611a8df1024a09dc1588f00852f4ddc249412584ee202440384bf074e11b436d91f92e46145413b83a72e621c0414e829b052e202440386db08da47e425f86e3124e4da470a859b125e21543fd812528a63c423fdc4bf0dc6018c4939369092a147c783412580c61fec01988e5024a024c0ec81d302ae3a8a092c12d026a049477e81fd1d45239676689171f5d1fee048808f03b2079c0f0812d026a3b34092ce6503a604940ab8e508a2b09dc1d38809100e1b6c23691f9097e1b8c03182ad1ebe1e3c389892726d2125428f8f52874f12fc3718277055a0e9c7a58a632e52544a1d3c4bf074e00dc0d39708874f33c47be83a703b207b40f381e11ede3a6c762858726390e9e6788f7d097e1b8c0318515074e385228ac8e511c6215c49780912b6a25640198e331eea3a6c1bb8502874f166c6788f7d0db209dc25f86e300c6342476283a71f02514c7b787fb1c6614544978855012200cc74d837723b11456404880512b21c4c7ba87830a291fee25f8807006204ecada93b710aa3dd44978713267e1e0c7bc8f7b2dd10e9e4038701074e1fea684c59b100e245c6778f8099e33bc467884bf2b5933c625f86e31c6133be38087f08f8f201c3e3427784ee3ba25aec503029d09de11a82771be124e63d28e068f8f1bfc2dc87f08a2b0bbc95a427784ee1f1c28a877d124e2d7425f89390f8e4f1c38986b72e4d2f3eb98868515e213448554b8d8d72132ca224b5d8a2a1df449388a510aa1f1c372827712722e34b98868500c21ad435b8af11f9a1344a5b8b5c8d0b2f3c2688684979f3e1437d8a391f4d2e3613b89390a2a1df4493889f25ce1f1cb8e8b8d09a2132c7b54b8d8dca1c3cad6973494731e3c386451580c21f1c28a84ab09a212fc519d4bd280e3e9c7c295b11ce5145613b8807100a28cc3e3851514722e3403082770f8e14544978855296e249c9b49407297a1b94a6383850eba0bec7bc8e6b1c66031c5e793fb1d8a01e46778f67273a44fc2cd812d2886023c0198e9a99df2024b9e4bcf9ef22024b998f80971b1f1c28a8a3914c756bc4944a39ae3a56aa49cc807100a28ca28ac0610f8e1b9413b82bb280e14547d387a5028224e41b6836b1fa23abc35b803312971c3ca5996f892730184a0394bd1cfe1b6c23686e5298e0e1440486290812187c30b826112963f543de8f93144652dc0498e450a063f2c702892726d24e740d28edb00f224e2511c84d26d251849ce494b80c2501ca5e8e7f2e62201c40287e527f61c1476d807d12723914a5b8855125e31744a5493980c2140c0638fcb265a38140ab892f1d5e2154019808e8a2b1f1ca5e97310eba0bec3728061298e09dc40388050df2288c51c94b714c6145449c8c5d171a2f3c28195b31c912f3e40388052b663f325c6c36d1f9a2d762838e488a2b1f1c13b86e500c2531ca5e97310df2288c3ae82fb1472298c9fd8385124e24ac9b488af273a14542cd87e902522d7413983d119ce0c846c84b5d8f061f1c13b89f505b22e345e78e732e3e05041018b5d06712e363c18ecd02822e325e7c2350c3e0ff4a508bcf025a39b4afd4bcf8f062e36049833903b22d7622983dc94c70184a5b83851d0a3ebc72687a50282023c049803303b23acc1b58503239238144939369273a166c0d28ee300f24cba51cc855125e5cb2511d7310df21beca5e8807100a39bc7cc8f8527f605047648a2310aa24bc62e8f9514670db4ad94a2380f20184a5b808f1c6e00cc06395cb1d3d14569ce859b0dca42e428a94531dc63acc74280792885252ead98fd092731e6470248739e72202420383fd062a39ec3c087330df63e323f9c809080e0ff437d95b1062a1e023e3c27705763c02144c2d92e62018437d8fc1051239041778fbd1f421c6e3c481411d490a26b9886fb1f820b64030813b1d4a1e547d0427784ee08d4163427794c624e411a82770e321bcc38d86f1051220146d18da5104636822ded2971af50a2620183fd075609843678955051255dc2de8a391f3116f620183fd07560fd425e845d0b7a50c42c1837d0fe621cc74987c71e851fce7598fd70f8f11641a98d3a8b7b3eec4398f348513100c1fe83ab07ea1f1c519845d10e509de13086cf12aa298c49c8277046a202440383fd08065cc43588a231ece3cb401b85bd05121fcc1d5894b1f311fce4038cee8b7b201c5ae87f10fe616f40df8b8d1f112d7679680611f324e944528855011e05047c24a2396ba12cc5118a9f100a2a644118a92971b07b44d44b5d900e3ca43778b5d1f021fc43f9859b0b7a0e141449435282a38525aecb8d1e51298e531893904ee08d41308e0d0d9e2f3cb988b5c979f37dc20383fd08061bcc37883ab1c360c5c6788e1296bb25547018df71012201c3588bcf1c362d741448cef8b7a1fc25aec6ef00de201c3f88b5d0fe52f3e6fb8b8d87fa100c3f2838d075628fa4aac809100e11bca1b4925806200cc7104785ae621b6c23688090c52102430f861704c21ef437d89251faa1e148e44925ae621bec23a8b8d1f963cfc35a806112aa12ac2699577146e3c242c18eaf124a3f425c6c7850f1a3e8a49cc9391e965cc45318f590e321bcc3788f631ebe1e4ca254a15806204f40474939846a0b1c11a8dfb171a3d3c2598f25080e0ff413086cf142a1c6438d86f1062e)))) (q (q (ReplayFast.packedGroup 6 0x187c1fe970b1d5a02e47968e6f063e01cc1838d0715ea09640818c08946f0c0c3ae4a3385f60c0c9f58df693c704ec03095549293202420383fd0eee04a437e8314924301a42909518921b209c9c483388e131c2465648c99f6a53344f14861991a17dc65447fb9f7a34c48e447c7824a3f34a668e488e131c5c38447c5807a11f239ed1411f951c264fc86b08d2707ac2d08949121915262d08f4683cb07949f0449f80c600cc0f380908523014cab3427d893e09f414884ab024a101c1fa861f07fa1a4c50997310dee1bc439485492c020c5c73681271dea101c1fe83170e12381c7098df71bce0c0c48b470989723be2349c27d05223bd46f884b31de1170e09286290c2e1434a66850a8a93049431486170a92284c2864549880e0fd4490449f9e020a4413e93731c0e12fc7c2427d85220494024827d27964e5424f8d351f19127e092827d272a01249e582911a6a127a13ec27d00e20a440398075004212ac0928809080e201c1fe840304c20c543848d350a923e147378f2d1d923e3418086cf1a7a1ac41d98f990de20e442e18f928a9309f42a482910e1234d401081251012201c130849f14021b3c3e286b08a930a443848d350d260ff4203827d00e201d418a8073004212ac0928809100e098405e8f0104161b3c35886f10a923ba472c88c91d711c2613e807508ea0494255829114261b6cb9887c5017a1cf43e3957700e201cc3fd87088f8f3cc425a8f3504161f1a384c4ab017a0ff420383150c3e09642018e551ce612d425b8e771e02082c69e85ef0de20ea438447fb8e7a0494255829104fa284c36d97310f8a02f423a83fd080e01c403a83150c3e01cc2018301122e3b3462d85291f4e1bc478088610ff5245e290813915ed1cf609284ab052209f450986db2e621f1405e83fd080e01c403a83151f0a39bc796873d06023e3409c8af70de2148c7c947c585b20ff4203807100ea0c5403983f5025a025cb0081290f8a3e147378f2d1f26148c51947c587fa101c18a812909561f1448b8ebf1d9a395476d852114671e541808d12922f0ff420383150252245c7988e631e7e14843ca8959860a344a48bc61f02520ff412c89171ce639fc3ca83030a3e344a48bc1290c3e0ff42018625060223947e08fa70de614841d985cf20ad2396180861f0c4a14a46058b771a26068c3ca8d0f1f4234f42e747c5896e39cc79887c51f4d23261fe861f04b2202440384030c4a098478086cf0d621bcc37883b30b9e5c14783473d84fa01cc1488ec900ea3cb40388e6f012e049430f83fd080621847a7820b0e79218612c83b507160ea45698bf5020631c23e3c3f508063cd479482070f8d1fee1fa84030e7a082c1038f4b0f8f4ff41be473d852212ac30b86251dae2324abb846128b11c2639e8e631cce1c24742473d8e7a3c947a38f3f0b520e3c1828cf48e7b5c147af8fd50e1316a4639427d80920a442558125017609f4236869b0d460a0c25583f508061a4c69a873d27de3e3424fcf73095a3e8213ec4ab024a012405d83f5080609f43e38709272909f609284ab009202e424f802301760a441fa840304c21a4ca4f820b0ff6037c7e3827c8ff718a430b850c893f049402484ab08061894130802d093e1f1a3f9c25d10c11f1e2558125009202e4148840707ea1a4c50996010e521f1c3f98f8509763e823f9c4cd096a3e323e3cf891f8a3eca349c6930f8e3e242568f9c8f8f13042578f848d273d9c7b584b51edd127e9f9949f02b90a461488ef109560a44349849f074e0494024807701765854237848d1012101c314840907ea187c1fe8617080618941308a130db64e54b9885cd053a1ef437d81872c024b34384859308c2346c26687a5146e3cd43b5c30318c11c269fe873c8d270a4413b86931ee60a2613b82610db60a7479c81250512284a349c29109561344269869304c23dac36d9731053a1bec7988fa72e621b7451c8061124e1df42468a328d270a4423784ab101218a4204861f0c2e0984359829d0f7a3cc47b5812507fa100c9ca957715e20db42c183ab1eae58f47dd449f852209dc0928e0d1bfe284c24f86b50e12383c3ac8cac893f09841488dff0db65cc437d8e130c3e11bc30b88090c5210243de8e1b04ee383470384ab2aee158cb9886dd024a4e541a684cd0f1a38242c18e170f6a1f344a29694852311bc40484070c52201c204861f07fa185c201826108ca0e9c35c84cb0d260a743de86b10dba1bec3e3805b010201f403b849f1bda0ecc18f8de71bee386c7098391060e097467a8cf319f60a443b587e729591f1e1d384cb0d2612ac26384c30f8e381a11ace131bee101c1fe831704691f1e1308807101211bc35886dd053a049402480bb1f3a4fcca4f820b27d23cc47668ea31ea6166c9ee47c58f1e019c752473da93e082c1be4693874e131c26584ab0db21b5434a86b908ca0e0ca94805b0102020c03b8ded1bee38247078e171bce1b943f98e130e5a0c1c34987c71c351a4e12e87b507221a4c4538290874f3c0413bc2610d9e255211ac30318a9049613b812509564c2c39e41258e7a049411a827705620984381829d0daa3c043e2878310120e9a3e2ca630e250e9e3cc878f0eee3f2a092cef1024a09dc13083a68e7b049477a4515806e4d721d3c6db1dea0a76404880708de586a11ac2351be1) (q (ReplayFast.packedGroup 6 0x1a14796892b125e47e445788551f260cd4b568c4705f639bc764839d2c850a7613085c30db60a7477485c32e621e94092939504ee098436d829d0282187c2368617101218a420487bd046a0db410e85490dba09f40308677011e21544978bce84ef04942e1821d0a92284c16c973104fa383c70194cd04ee1bec6f18e0d0f4a384c09f8a332a5508d610e85c32e621b6c2368125101218a4204861f07fa185c20182610aca380c6fd829d0f7a1bec6fb83ab1c360e3411a4565843a170cb9885650e063bd22b2c141043a04942e18a1305b25cc42b282891f1a3cb437880610d0e3e4a2b2c141043a15242e197310dba09f40928705299a159471b8f4f1e5a00c43d289e300c24c641818f990df23e4a2b2c7070282170cb9886dd024a284c16c86db00ae11b413e88090c52102430f83fd0c2e100c13087bd0df60eac3d2871b0aca1cf47af8ad31e491cf6236873d1e7e5c8ca95892b125e0c1445788551cc60ce4ada96b703b2079c7e181ed1d7e3a4c79a85bb22711cf603093191d4a3f52382c1250b86284c16c97311f1e3d6c79d86fb0f0a01847528fca8b4f1e94645421d8b4e050403185c32e620874404846d100e1b6c8fc86f70a9209f4092873d0e0a3f2ca668e452e4600c4b5747058e7a1e940a085c304fa049428f87051c32323cac989250a0e1eb239ec549024a3ef47e094cd1dd63902382c0630a923bac6f286b70f8d169e40485c308da201c36d821d23f215240928e0f1c26533428f8de3027e053c592421d8b865cc410e85a712721e5470686f11c25169e10e87830a92170cb98827d024a05043d287950b4e3f047e58f3f0de653343b58fd500622b9c4b885371f72139443095768b4f170cb9886dd04fa04943788fbd1e725334720803127da278a10ec27d0b865cc410e85a70282018c2a481250e0a1bc437c8fbd1e723f24a668565011e21343be9369286a4e74384c7e919691c160a080630b865cc436e827d0e0a3cfc28f849511be231cb8747058a92170c36d8125142609f4404880704c245047e58fc10e121d6464545a7880e0ff46fb8e0d0de20c5c709851f0606341c38b8d12843b09f410e85a71bee450470945a78e0e12342e197310e0a1524092827d00c6169c3cb8141011e00c43b594cd0e791e5e42696ff14451dae8a08e448b4f15240928f3b1e7e53347758e2a843b1c1c2a485c32e62049413e86f9043a018c2d38f3b299a05042b295848b4f170c03197310df2152433b827d0282169cb7c46778e0e170c36d827d024a00cc2b294cd23923aac98c82911eb5169e13e94fc8acb170c36d827d024a00c449282910e3508762e197310df21d8c23385490dba04949ca834d14260b6436d827d0ffa383c6ef8df71c36533412e806f1bc64c6409f8dfb06da0a4470b8deb0f6a317435b88ab1252249c17e894512464da43e587cd273a4e7c31b85650b4e145c10e88b48a93170cb9886db024a098439c8549163a2fd470687970ed619dc701476b880e0ff414e86fb1bee1eb470983170ed519de09285c314261ce420383f505ee09f423686db2e62152458e8bf51c1a1e5c35a8959018e1b742468c091bee19dcb8a86f905f6386c48c8ded01e639a2604cb1d0a922fd470687970b861ce436d846d1012201c8fc87ad1c26147c6da49599c1a2024203880707fa379cb868df70e0647e470187ad1c260c6c439895897eb170c5fa812514261ce420383f505ee2c7460487b312912fd609285c314261ce420383f505ee2c745fa87ad18aa30244398c8e994f03cc5094c09824a170c9ca805708da100c31282611811315609285c314261ce420383f505ee329c62a8f92994f04942e18a1309ba03ccb0a4c55963a1ce43d68bf5024a170c509840707ea0bdc647831f8b860c7c26e8125272a015c23684030c4a09842918e6f181301c40a280c7275602d49968ebb1ac6057218fc1250b86284c0799615063d2c7609285c30e721524b9886dd04fa09dc37886f70f3e19dc27487af0e5121ce290851f1cfd19de7018e131bee1cb428f8303289a4e7a2a4c7390cee152238dce411c563934b4e8e2e8cef04942e18a13080e0fd417b973104fa1ecc38b80f302822b5a2a4c873010e04942e18a1305b25cc433b82890f3e152427a8b1c8a931bc437986f718121524030871a8a93187c31285c51e5a3cd428f85491b55302630f86250b8a3e4c7ea8fb915bb1684651467790e6187c30b867715b92c7613e812519152bd614894a695bb1e5c2e1812514262bd46538c8f0a722b7257ac5c30e7204946048a1290e704942e18a130e72101c1fa82f710e62bd2578c61f0c2e19ea439c5c32e622c7437e8af109ca1ce436e8125142609f4314861f07fa185c3c187750a2203cc736812710e61ad4858870e9813101c1fa82f697eb1e5c3c38fc0963b170c57884e50e720494509840707ea0bdc3d68af582821e7c09285c314262b760798adc95e31ce42e19731024a284c13e86290c2e14440798af104ee1bec58e4af18b86049431487391426185c28880f32e6209f45788af50dee2c763d681410f3e2c7257acf071dea45047744af18b8655dc31487391f3e5cc413e86f10dfa3c047748e8d0d6a00cc4a5c6e502821e944a54ad38606278a464c1250c52187c30b86251191298e10580ba947301ccb8c431f80921d8c13e8125080e) (ReplayFast.packedGroup 6 0x154492492550b561464483401980321dac385846f233e426429191a680331c2c48c898107fa00ac010801908e211b4013812b2be21ebc206841f0e7214340c7847301a2245c4e38a790c7208c44418961153218e440887c91459245e4d48917137605a44a4491793c629e23b5c70b0ed6148428f90a28ed7426c385852923651aa6079850c8d37082405f43fd8d521a6c211927f07fa1dac491867d0d361ab411a8369017d1dae508892507fb2ebc10f83fd255619a433e86670812108c38586a308de008435687b1017e117c9ed84470fe24c1c3a791ab0042009c095870b0ed6481c86e926b0602245a3b5c021004e04ac3b590d51fce2b1c85f476b8a52275450c810112f91d3e51f8a9f0fd22a021fec42307fa117a385c6a90d461c2c6f1874e8e171c2c3a7cf7b12722514524470b8e163dec6ac8a8d0e9e1ea433e85fd2bd21daa385cd59151a3dec49c874f0eb211b4238863f0a1a4d5c35186a90f0257c420f802b0032063c239867b0cce19f4300870b13f111ce34d86ad0fba11ca3b5c76b13d937de09282f09be30f349624ded87ee4b026f5d215241612c49084de7883e04426f1c4090f01377e21092c29ad30f4c78f429585c60a526b1c11b0f8935667bd89391a6b2a7c4128a989a671d5479b4d1b941e161cb294d0dad86003a684c41b05ca08ba477c125080e0fd417947858c6a23ba3b5c76b08de11b48c98785233d341e209959899f7068c8934cf5ade24e82679c34125a916be0d585ae99e30eec8904cbb9f1605940fb4c9b82d2486a477c67311de5a22645c18b0ce511ce2368473190f19142cb4c6988825baa1abc33d06ad3176092946898ab0af43934c0988623bca5fac42f0eae205a5e7c42f2c0524e6325893897674e844808574975f11c4236864d01e2143258ec6470eae591256ec7571c6908f6218823c95a70f1485a4a17883e285a551c64d2ca128ce259900694470f4c05f4a1786820f141be49e382ca26a24dac0ff048925c61c0820906f525669738afc9293108c20f89b4928b2a7c4138a98927311c42369660926b0af414147fd8c82201423884730ff92466549893512322a8a49ac82315312496354869b0e9e248e94287608ffb08843fe491990462a7a487c27d22512436225959a91cb1e0c39148c988924dc2455c45922fd21ce360971090c30afc05f47fd8cd218b23fdc61124fd1f6e91184bd09a6132491247cd895e12ec81447c7898e40d23e2c45125211ef63b291b28e9f18fc3a747978c7e4eba3c2c4b1235d1dae237846d0ed6464425b91968ed712b426191a28e7b0d0421396288e37040c994470d88a20952385c46f08da5a8a382c87d11fa15ca349c41f08bd1a460228e828d0f1b0448746858d6e1e64172870d125224d44a2873f0d221f3233bc16902c62eca314cc69175e05945ac45c380ea52722d3c05d026e1344047454980be15222d2c063006a4e322b2c6bb0e1d152601a81e10121126e03094b711a20c7a204c4232be10e9e21189f0863f1afc3e2429da13a19c484d427d84fa44942d291aa84fb168c2d0913084ef1aec6f042598dde12e40a08cba846b1904b8b421d80ae049450b968e824b3be42e18125272a284c02b83f50806087412c823509ce4ff42c2837d041602ec05e807101e6052a11ac12504fa170c12c82772e621be411a87071426120489e85a684ef170cb98812504fa187c3128277194a323424d85c484ef0c7c2cd829d04ed0c7e09285c3046a152450982d904fa201446487a5027e32d44868cb2853b08742e1828989ba4fa213bcef50b423c4212cc2350e0e087409285c314260b64b9886db08da09f440488070c3e18942e6936f04b247e438087a5227a17146588c8f194609dc28f831f0eda38dc09f952a84ef3e4c7ea85a11f7109662e182350e0e049450982590f4a44f465642598b861b6c10e936f046a15240928a1304b23ed43ac87a51959096630f85c30db608742e6936f0c4a5cc437c85c5046a15240928a1307fa100c12c828904ee0a441d587a5195a329463b8cb50eb21fa48e442598b861b6c10e85cd2e621be411a85490dba0494509827d100e20143ed82588513187c2e186db043a17349b786250b8a08d42a481251426201c402856b0fb60a2213bce9f1d5609dc75942899f2a3f347eb82778eb21e9456e425984ee3f343ac825884ef1adc3d282590e161d644938f8f1e7647249b4806f284d09663d28c9a846b08742e1823509d23c0211ac21d074e15242e19731024a4e54509805704fa0ff42019577046a09647c78f8d1e9e1d6437886f30dee3e4c7cc83ab1e5a1e541c68d5884b3101c1fa8259030e02ec05e80712c0225244398c8684b3158c1a683f50c3e100c312837d27fa096437987290b8a1d643fd8f5b1d561a4c7da42599eb23aa47d982591e721c043498fc884b351948a08fc90df23f0211ac5c32aee08741d381250db6284c02b840707ea187c1fe862508c20a44a5394db041602ec05e807100ea580418a825912921ca479c8f8d1daa39ec4728fc0843b15242e186db024a087411a829104ee0a7414485c32e621b7413e81251f1e3e3474f94cd0de21bdc0198e371f262b4c796429d84ee04942e186db046a0a449ca836d043a1524b9886dd14260b64236827d1012201c14e8f8f1f2a3a7ca6686b7006638dc0a087a51296))) (q (ReplayFast.packedGroup 6 0x5b9430c800f0e72207431586a50d3a1abc3f085952536120479b4595804a0994133842508165b942ca8d0d140d1656517800e804b1a743578861133602fc5048e77083e108c73d87dd13d2114c00b8261004a16544d880fd028a1cec15f89988e77005c0128261136203f4096873904c61ecc4d18e5513fe058c4d989be8b2b27a439c89a51312272439d8a8f0f661a9434e82bf0e4e51b427585949cf702fc1eb89f69cef2824430826504ce102c517c26105c63b924f4c017005208140c749c984c228bc73b89c893630b9417190729337218422f80bf0846107c4cd89f6933300a400b818f04c226c44f489991cef058c53a499b8d3a005c01486af013e4e9c3ee82611cee43e44cd82e322dd39de4068a9494eb0b8c8734989952a29d45144861801e4ae443089889cab445c87f90830f46524a53ac7c914e9262672a89f7084602fc4e18423083e114c00b8029057e0f5c9d38a291412098c1308989134a058c87490e721e60b843d190592926051483f4e558846107c34e8263002e00a4357826113ee0b04162809f274e1f744e18453134a28a4355869d04c609849e7816321d243d403087610f521e0ca3b90f690c3003c95c88610846005c012812d01fa57ea04fc26304c2027a430c9f70846005c012812d01fa107c34e80290d5e098443094d1274e1f7472a905920d65b8482f4059802e007c012821f01fa0162739c75f085e5a2a737c44b084a4ae2735c123025d26ce4e4873b136539a63ac8510872b1fa41ca4e678cbe068c7034a27843e201421892b893ff28bc39d8a26933727fc4cd81631365398e22395a89b67196433286631b6526ae5358765151d268e4d1873b1355396617282e122d539564e180d51411103e1db840e9ca31bd4a5d4b238a7e14f42988b229c9b0a4c99c4e4986362a1418a4e45887a35da720c7cd204538de18d92df151938d67e78f769c670d04b184e318c7a120497685f70c461642129c01b0022094a717c7ff0c6e21a2716c669192d38ae22894808a5f196c29a848f0a5d389e228811b04a138262288e0884a719a4549811704a5388636592ee9c37108c32190b71c1a49fa70bc0d10285384e79580152a8938369c18dfb14a13216b348c85130d1b561669301062a4adc36a82f08b1f164c9b6858e84af19a412b4e098cd2520400c82549c0f10dc702cfd3048d380e2158818976718e40b68bb2996f068c7b64c8591fa2222176c4c512e10bae17582ed0815320e64288231056320a642ccb7106232124a6cc7f1962209c6574589aac21ed4448894d0fd50286050824f29ae16222bec6d30afa13f26ffc037098a0184b5e4dfb818e013400c4ded899255d26f1c6410cd210c493f90b72d0e520412a80c700310e7e02e839e938f076c4e34d6380fa128a6acd4bd2726574269ad1b7214e04dc8074d1f8aa2194c2d64c978c7e19ea5e2c1b103761e825d7c6592c1a19ca563c4b92b99006600c9294874f00641d341898032062254fc0191d9d2a6600c8e8e9527006475d418d80320632546c0191d21236e00c88da93e300644f8496f803225ba542c0192dd11d2600c8748950300647164a7b80324c0a3a2c0190e8929e600c96748e8f00643a347d580321f520bcc01902f1037e00c80de94df006489c4a63803244d252fc0192751296e00c91f894a700649a246b180321ac2016c019005929262628afc947f1b9403086bb006a28fca638a4901220ee49b595aa94931aeca124a3f8dca1aeca6945bf894617042df84fc945b01dca784a198d6e4d94a6440db826e036a50ac05328e127e603f824d074a4c124f6c7a50282561a370c6e12a3524d6024893493c75b6ca5f49d58dde389c871856491c323841d682a2938f00d402f80908c4b04e40874617900e185c40286250fba1f7c36b8590937707b495d49a980ea0adca4f497d8dee0adc78c49718e5e234450a494980c25bea4a2c807100a1b5c52949398566298a492c6e30ac9169625c85a49247248c4928d1f0eca348a492c76d0ed2372a491cdaf1a1e1d9c6d5491982621ff2115c1650455245e00c82f705e6031c988490780321134166834125523a741128405270200b4aec93f490230ffc1f883788ffb0b8479147a180320384b1640e9803203a4a814147a2423ff40ed90ea81bb00640a3802d01ba063a33bcb6718da0ef464046298cee18a23c8c7910f4232642ed8c968f4317842eb8ca08f232d7c5b185d316c11b5600c86d52dd1096e00c825b00b11e2ea31800326f51dae00a93e28e9f0f24a9945198b52468200cc019153e251441585188e1717e433e46ad823659e2351c5fd0cf90fce1f98bc525d1075e8d981d7233d146649c8a9288e719ac6b1440d91ea17fa015d18303ce43ba00cca49005600642068a8c88df111c237447188363e2a237c3c52ab511b62228986881b2a4c4148a9e87fb107c6f6897083af14a484d402b80322a34b728d34803318fc00c402180421e843c5926a8043498c3c89274803319ec33380190ffa0084013c44725e5008635186ad0fe21d3caff802b0042075c3519307004e04ac385846f226246ac8e590a72e0a45f200cca6f0cf6199c32883fd0cfa174435186ad003217e42fe87f1138e56343a78a9f1002085c385846f08da29ec5428a5f0c721032236c801042e1c2c237863b14f2296c540840d891e) (q (ReplayFast.packedGroup 6 0x403c8d5814103d2018c5638e190d0e213c8e591c9264a44dc18887a9056a49f48c78aab156e0c945f845a5825a51bc807814f0a0e55948e491ab0d820b8c2d2433583da079c8df943121f50a1e26e85ef1ac5086e10d91ab0d06403c374919d0d1a47148db87a5066a429c5e091cb06060a1c09681450ffa41b2143c6e9233a1a0c807821b23560cd48538bc1239646dc34691c50096137403b8269050e1de460b84cd237d0cd6341900f043646ac374919d0d1a47148db87a5060252f448c8139114241b44578507066a239617191c88dd346dc47290a70d06403c10d91ab0dd2472cad884ab09c6471437287a5239d1ba647290a70d06403c10d91ab0dd21e544a48c4d20da01140a291cf238a138c4a04949843646ac341900f00ee12ac261931f23892396341900f043646ac03b91b70a3a523c8e2413185c204c406186aa8d071a0c8ce86c7236e05046ff4683806a018410d91ab0d06471435d88e5280e52f48e590a72b6212ac4a548e5806a227c9928891ab1621cc422d06d0a0e4722341c03500c2086c8d584db0d0621148538301073e213c42693250efa21cc14691c90d02141ca9f906c908b086c8d595b1236e2bd48e54683843646ac26d86cd0dea018434190a72b6246dc8e58141099e501c8df88a512fe5b1c42a90fb188e44c2341c683237e133c8db4683826a086c8d584db0d9a1bd401a897f2d8e43ec8988c4703b6213ca5793252396512443987a923910ce626291b684371a0c10d900f097246da10dc68304360a3e8ce84ad236d086e34184ab11ca1bbc037804b0d9a122c2b18845025a46dc25a91bf27fa50c48e690fb007e0a3c44888950efa2174457821b298e429c0a2807120da0b8406c800d23c2076405d82bf231e0eec3d38338908b239436686830956012c2458563236e12d48df954527b64ff4a189131231e473487d803f02a607748f04683908a1a0c8074845a36e00d447286ef00de45040a091cb12921bc4427884d264a1df4439828d108a4722472d1c50d762394686900f006a252e4a591b69a1b2394341c683236d23968e284b7236d1cce3be9541297a429a341c6ef0e66429c34191c50d76378462589272a8241b2341c733214e01c4341906d2a82051444888cf15fa4674274850723ba472415f86c110e60b8c8c7803f04da43ec1a894e523991a0e8a091cb0dde01bc626813f05c2467427488e51a1a224444a877d126e22bc463828d0672153417d89e1239220cc3414d0d80761bc4439956d239247343d4929a91cb1bbc62591c50de231348ce86cd11c9312e3d28c4a98e745048db4941928234340399545017202dc8df82bf03f231cc8c74d0da356343415f93db237e172c13e8c889a1b44c48c7891512b2227a639d4e721f5305e03b8269050e1a3426e91c5017202dc35d895d058607fc035913095eb05044a48abba72627224b8c971157641b46fd90fa95bb07a40f190fb1bf644c2547c4e509d6467480786bf006e018c53ec1412d7908a630e861b269608a49724a6b88625a4a520c6cb0d92205251cc3cd0fe9002601b815100121a3c42780909463005400881d2945f118415c8af494530bd4513d3950a1d1b5665a8cb3104e3202202c44d059a0c5414f8805085e101406f822327a110162178805089a0b34202933d0da928863aa9700943b174c68f42eb824a0baa115c639045528560928a14941b088471c47cd897a1f32504c3f727c91af626086bc940f0184a5b44a58dbe12924ffc1252add27ee0928d7893d30494a3849c980c2501a4dfc7a92b6d26ce0238a389363289c6f149a989d626a22e1c2b30b85248625b8920935b1b2c9df424b8cca092a203c3f9080d24d6092950c8e9b1b3c49a47378e9a1cda4d5cf55182d06368ea818c93471b3c5894401850e31ca0c4c42903110d0e200834292db5cc4aca48db8d9225b21afc12506bd101e20388da933732b44148cb493330b34725499181e63bda3c8c8052a851aae01d935b04dd1a962fe93ae87e72a3c1f9882915350fce3528a8907e6291435589da87e70fcc3c889898cce325a430c7a323850fce32083f28f231a944028a45153629ac53e84252bfe26ac95c8a1d088e042c9468a3a8e7710bc56e472588565b12355c221100a39ba352ca9b10562a3a315c5511765189e1e38e4c8c332a6c4138a948b2b17c433e423d9cb241a417282e320bd07361708df4813f20b454d40598cb24d22014c6550ce5007e327823c802f005c05f83d113ed005e00b801f0896276a00fc017089201645068a21003e27ec04f83231321007e00b8449144228341658a31082a111c520833d0432112c219801f005207344d681a10b2a03fc75b8ed88b2b11245108447148226b40d08029003e112c0e68263223e0c048424059802e01642248a1c80b3165400b844700b228ea04fc0ad013d016600b84331452086402c4595802e10cc33288870492112435586a504c61e04af142678eda042c946405990020cf4ab98a08804b19647504017802e0fd422f4017802e099400f8267004a10942058619001e016439c8a11103a5b942ca87d70e4a1cec22d83c50c4e0f441e980ba8c4f007c00787390c561884313822100523cdc05880af09ba139c0e685c70f223bea39dc26304c20b144fb47258d4a1a74392929b07a202c4afa4595804a099413384250816) (ReplayFast.packedGroup 6 0x5ae23091cd0ad632720b0c4810141032e05882af016617a48be40a1843a46ac00191c5237e12ec3718093026245c436d805704c2022c85390fb1e1a3c44abb85630c8a09a42c98a2f231e07ac0f29131191a0abc8be806f12ae472c06589f5250a01c45c78bd91a7e02b40b0816b01420bec96287f30b7a0304185802c81432c7c68580a1064e5b9c6bd40cbaaee3234038834d04e60dcc1b2935301962e3c2058385015a0c4c0504269826245c4abb8563043a46ac00191c5237e12ec04590a7012601c436d805721f615642bf932d239a031c35b906d28f609a415c950f050602ec898834d03b21a2a134d1bf239a463c0f58353191a2e3c5ec8d3f015a09cc58f80d519a50876049813122e21b6c04590a70006471487d8bc109ba17348e591b7043a46fc26693e9237e158c2cd8555145e463c0f59317267d087636d8a2d0e0645f42e684dd0dba01c402b82871ac602ec2cd85bb057244c49ee918e8127000c8e290fb201e00cc049821d04b313448db421da01e45f403091c5236e1e940a0958482a31ad44224093826245c404590a70006471487d8093239644dc156918f03ce46dc26889ec8127000c8e2878f0126215449795a3236d024e00191c5026245c487d91b7006613440a08e19188e024c8d5913103ce55ec8c741318116429c00191c521f600fc09881512392087449493252b16141c836421da38a08748d58277236d087610d917d238a1c0c12c821d0e060c44398878082a3403c10d917d238a00fc134879910e622649928855125205448d5870304b215944e386df2262472c89b96f72b810966255838282a312fc4924131a38a22449928929043645f435d91b71bc246ac3818a2c8117000c8e2808b22e21aec0988151201e13748d591b7124250246f04151826212ac04591710006471402e81352b7a0544422421da3961b7c3c7856482a3000c8e2808b22e243ec01f8873113221543cc821b22fa0e7c623958309a644c48d58ac3237d04c604591710006471487d803f043645f4098906d02a205ee98591aa82631aec09841518dc61aec28391c90f325a5c439408b81fe000c8e290fb02a2000401c803320da403c04586db00ae03fc78682af00ea0874a668c5d2356472437e91cb0a521dbc12c893f0956238ca8c41518db6015c07f8003238a3c340a8900f02f60abc03a821d18ba46ac37e8069239614a412c84ab2a3251fc46f906d294653343b791c884b30abcb858ca7029505ee0a8900f01fe000c8e2808ba2fa0c04a5e88a50efa238c493808b0006471436d80571e1a3c442e68a2d00ee137437d91cb06321e3c0bd8259094a16fc8e44259a31e45f400191c521f644c41d781dd07162c445ba91cd27fa08420bdc0770572543c14082832c2a31840bd8a5f06ce58020a8c003238a43ec09a80db03ce076c8c7913102a245f4a5e88a510aa169c8db4151873a0ab4abd807f05460aa48d582fb0dba1bf425f878b0a52472a06dc0db095627b48db40dbaba221349b48d5922fa4c2c045d1ab124246da001d0fb0116429c00191ab09b61a348078033026a55948be821b22e2015c96d95770102158c89881db02a63874623918f109e0aec43594cb2795000e8db808b214e01a436690fb0272148400186f102a2036c12c917d043631548b842598d9a096206dd0fb0116429c03481390a42054400186f1201e053401984b915ce45f413582fd231e0cd424f80c51562213c340820d264a036a17ec2b52aad036e78680da84d7022c0a6900f21f61b048df4151891a3c3425584e909ca403c8df803315ce07a48be808d109e21349929369092a124c340827d01b701fc9a089ff231e54ec8b840038116429c09c90fb2396036c25584e909ca42b480791bf000607a4aa440db8116429c09c852101b61b340a88259856e553a0a8d0a70a4204e4807814d09722c6206dd0a723960c148be831904362bdc8b8814d02960af465340c58972036a045d0fb011601e4038807d00f644c480791ab22fa086c8b8803302a6076c02d80111be646fc27295770ac603148c782bb2aae4f2c378834d239605bcaac9406818b09648db408ba1f6022c8b892db235603148df84e52aee160c8e68151057a0aec807918f066a0d4c8db8ac710a6230cacb4151811645c402b80c5237e139478689ff25b646aca8493cb04d605448db426b8de2555a0a8c42722fa472c0a892cd059a114439487592c024eaca9341518606147c62d40c5a5b646ac045917104d6403c78689ff22fa43ec0f4803300c217447858f111e1e37ccaee84bd2262166c2cf859d012221343be89c9239646dc0308091109a4da49cf877d286a0e1457d82fb2942093c12689e105fa119c12e805701fe145c2d282bb042a074c2f48151029e20f406884ff018a26ac31788b48b4b1df457d82fb2a124f2c21385a5227e39b494945a5884e053c08982e9153109ae78689ff22fa0af434691ab236e12d434691ab18e643f48e5408ba36e43ec10d917d007e1b342d28683237e1394a37900f02825b4c15a918f066a0d3c37485830916014483682e104d6225444c885d10aa022a374d0fb231e0d3c8078269239a0dfc7118aad00c608349f391aa8d0743ec10d917d0b4a1a0c360900f056e012c05c46c18ba2021c0a084cf03d22b5c55882b504291a0e2e890fb0b4a00fc25584e909b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f406d90a71bf6006483680c1006256d441e89bb2bba213c426859d10b61df4a1a8389070e05548db813d01ae036420d82cb07d5036e062917101424714786800300aa034c89889fb22fa50c48df84bd2ad2463c0f681a9026a571445240d3800602848e29431237e03148b89569231e07b4043819b0426034c8d585cb04fa382c8be82b116c1034e00180a1238a50c406291712ad2021c0cd8213237e463c0f686cd00aa136c96d956529ca122c00e917d239a158c1e0834d13ea4a140c740c58142471406291ab2aca024a062c00301424714a1891bf097a018c2468035043645f4062913104fa078c048884f109a4c949b490b909261b9c8e580d3214e14848db40d38622278443991c8818b086c8be8263000602848e29431237e12f40318035010e01540ab934100fe463c0168dfd0182213c426885110b64c9442f88c7236e034c8538d350a42031408785470d020c9413740d384c637ec8368fdd2ad50286069917d014246ac04584ab010e000c24191b701b645c4098815300f601fc8c790a71a6a44c449093772d6d036e069917d0142244c8d540d38116120406d884d0efa1d7417d80d3010e000c02a821b22e20dac4fa92852c3a52f40cb95c929b2429a06dc0cb01a6022c25580030db60dac503906d090238948db81d92b99034e04584ab231e1c1c043800301a641b406d917d058e1b9451f8a0722e22154ac9816081b700c404584ab014246ac03195bd22e204c403d807f214e44c40f080da81a7022c255800301a60544050c0830141034e3838087231e45f41638a3f22e20984ac994cd239a472435b879901a65c348988dfb214d05468d5918f02a204c403f816a82a346ac0a891cb0dc61c1c0439171059200d489b90a7018a46da098c0a12356018c3718263011612ac0018f0d0db6054c8c78151239604c4836803102764edc04791c910aa2a1449794c9239a2c6c3dd82eb0eb20c3c0944131a35604c40b5d13103c21b8c04584ab0a0e46dc8e48f1b158d04c6001805502ae00b40b591bf0b0a07f4098416b810e022c38385d109e9058649794c92399054e156829082a3018c8db8de51dd60542050c08b236e028426c91bf0e0612ac4f68263000601540f681e3231e44c40ab8ad9073a00b41559307151a5a02050c08b236e13648df87030956000c050918f13da078c8988ad9073a2b8c15595c12521028604591b709b246fc25581ed13d9022e001805529ca473435b808b0142054c807816122e200d4ab09325125205acb0f91c9094a472c12c93c72356020ca74416b82c245c4045800329ca47340a9900f006a55849928929112e251c1a885630b0a286426991be82c3054c80780a104c6000ca7291cd01161adc02a95770ac6161498591bf2356134c0f686e327c24a7c5c79131006205d40c3807f20da00b407389f482a70284001805500ea054c8b886db2aee0abc14181870175054e0a991bf0142022c00194e5239a1adc0b0800329ca47341a8956104da00ec836850711c905869928929127a05ea0a9c00329ca473404586b700aa1614abb961f22e247243cc82e306a209b444a9325126e24a4b4d873e814345f400180a10b0a55dc065c21b22e102868df80a1099a46da050c08b0e0e000ca72917d0dca473435b80551e1a3c44a6480d314ae249c898877d02ae0284807807303f200b444e8153235652f485384fb1ac617042c540a1876a323404382c68117000ca7291cd0d6e463c050917104c255dc04585630b0a0ae415691bf201e45f426980612b562574493892d125e472c3be891110aa52f450390a720da56c46fd8add04fa179a050d18f000653948e686b700aa0284065821b22fa0acc807803502c21614b0f91c910e61e641718895264a24dc494873f0d121c3a0b0c0a10566403c01a80cb000646fc0b0913100be078cade868710890586131805502ae2b640fd807f073a074c016866b02a6160498585c482a70154098cc652699032e05080930566032c80740a18142403c10d917d191a032e25f817a8143000c2e18093843645f2045c6db0521015e49090a680734c2c8be40038006471404590a7026245c4049821d23561b8c01c859b00ae46fc25d91b70f4a032c050917d226e472c28f91eb0921028625d80a0819712ec157917d014347ac9ce40578072166c10e91ab0116429c0498071026245c436d80570006471427393fd26de17bc8e680bb0d6e0abc8db917d096e3784a04939c807308748d58003238a46dc3d284b70006471404980a127fa473435b821d23561b8c387813122e21b6c04980a126de158c273808b214e01c402b90fb1252249c43580cb050602ec05c94db069a07640a2913120da054c01c816e81971df400191c5012602849fe91cd0d6e04c48b886db26de158c10e91ab0dc6022c85390fb1e1a3c4415c82af231e45f41a980d30e6650d4898906d070a080434281d12392093c2be40a1843a46ac049813122e21b6c02b808b214e000c8e291bf097602848db87a502c205ac15c82af231e45f44a787132262032c493416ba38a1e948d591bf09761b8c87d816b226209f440181df11c624bc6ca91cd08c208445b0416b85060d3414091c50f4a46fc25d807102d602d49ef81d9231e1c4c493892d0efa230c1e18cad15be44f4193913715f645f20b5d1bf015e05ac8c781eb16cd) (ReplayFast.packedGroup 6 0x1c8be80610006467401b9569057643ec0ed8091109e2134973877d0ade27248e691cb118242a4836849b2391017600c918f237e001c8be93e72356017400491710d9e0aec4e491cb0de242a439391c9151e46da02ec00722fa032c4528855113e4b9c003917d0032463c001919d2ad20aec87d856f239a2304503906c8033001c8be80610006467401b800922e2017400c889f114a4b9c42a8e01012246fc0ec81e703c243ec89881572b7e4734361847c80bb000c19c919c8033001c8be80610006467401b8019119e23649b488571c02024404791bf03b20784096805d22624f9c8d5939d0b3617a200cc00722fa0184001919d006e019434086bf051a00648e44065800611f48ce405d826a429a00cc2fb000e45f44f08f508013024c003c003233a001c15b900f0672000c8ce8007056245c40048959109d002600490fb0006467400382b7201e00dc15a918f056245c4131839f0a92429c8988dfb01410026001919d000e0adc80782b5231e0ac48b891b7011a131457440078032001c8078003233a002487d80411e1a46dc262808d00ca463c574917100ba01ec89b89e92396022c0278e19029e46ac55484df042901768db8007011a01948c7900f001243ec001919d098a2ba48b886cf00323c34853814d00ba2b5c5548215041a137c4fd91ab2e26013c29087831c3e41b2046d1b70282403a032c007201e4d04898805f000646742628019001243ec020808d109e4b9c2b791cd2daa019483688c1149245c2032c003233a1cbc18f847b22e247242b1836d04fe1d5c3ef4019800e403c00490fb03ce076c8c793412261001e786893522e2006400390a720da46dc0998003233a030c36382e10d55001e00c906d1e1a24d48b88075226e472c8db82e10006467409f8795000e019200cc003233a3c3449a91710d8e01d4b5586f71e3211341c2800921f6011400c9137061205144b793091a8202d48d584ab09d606c48df913100da034a00cd0a7008a01d48db80c100320196a4791aa803344c40328003233a3c3449a91710d8e1bdc78c838500ea002487d848d095a034c8df84eb1272006405d40d384fa4d3a00ccf0d126a45c400490fb0dee084400c84eb27de4732060c04500064674786893522e21bdc78c8075001243ec9a0918f2ba646ac25680d304020302069c0450006467405d84eb0183539c8df40198006467425688b080131bdc13180031e1a3c44004859b0032403c4d480751e32011c58591bf2d56113413e815703f226cc56583a3005a29bc94882d30c36184430e840b019e08cc06e8375269900668db8003233a3c340438037098a0064898805f018245c4ab48a152b26463c03d91cd03c234d436191610119030600491b7003244c402f8003233a131401b859b0182429c89b91cb028238649e191aa8183000c8ce86c7098a00dc09b96bc803300242cd86f700fe006497d91aa80333c3403f8a1522e24d048c78157000646748db84c5006e021c131848d00c60bb44b8906d214e34d40268019011e13bc42781fd0d1d00268db8003233a0024ab49171268244c4069900f00ea011c2e182050956138c05a91ab00da035c85385210182124a06bc12d0006467489b8145239641b43ca851f1c3d034e8db8003233a0024ab491710d8e010c9a0913100be131453e4019a36e04dc07f8003233a131404380d68013000c8ce8019201e002406991b71a6a131406bc14d15ad034e0048019201e46dc045d1372396000c8ce8037098a050470c817a80130064807918f04c6000c8ce8f0d0956022c8d584df010652348df91b7142a0e140f6917101a631340a0906d1bda37ec026884d2262084c437805f001206b2069c003233a403c8db8d351bda213c9738a488117006480780630956000c8ce8f0d011601ec89b8a15239645c437384970183256446e408b803212ac853900f00c6000c8ce8037236e34d42908297011d00661318075008e5aac17d8019117e055c4d984ab09c600b40968115236e46ac06090a700d21484a3e8492803301d4b5582fb0dee3c642268f0d126a45c402382630006467489883ad068e00b406080190956138c8db91ab00da022c85380c701433134836408b8a42124c46f88630c4900664d491bf000646740bd848d095e172c64440038032403c04591c5000651bc8be40038142000c04591c5286246fc00c900f09d2034c45f827d0b9644c410d91712ad210048c740d38116471400c900f018b0af4065408b818a45c400c900f011646dc27391bf095602848d586e30006034c49393692172248489890a7043645f41318dfb189641b2069c0c522e21aec04584ab01424f1c8d540c5811600648078003018a47342c68b1b06ee564c94280b30325031604584ab014246ac3718019201e139c8df80c5226242e4471892f236e1e946ca40c58db60064807808b236e12ac05091ab0dc6000c02a8f0d1e22055c03981f9265a0304062917d055e02d4140828306e225b40968a5f06c61bf420591cb074a27e428f8e61214e0beca3140c58032403c045800302ae07e406291cd0d6e01cc25580a1113a46aa062c58d1135028600c900f0d1a137404591c4803302848e280d3226200648d5808125b5006600180a1238a03148b89569231e3c3402a80d3226227ec8be806104ba50c48df81ed04c2057c7858f0f08ce)) (q (ReplayFast.packedGroup 6 0x2772156c2e913890a1e3cb82870ba217dc2fe82ad05d329dc4d3846508d60ac631c81650e0a3e42156c2ad153a17c41368a9713ba29fc4e289b1089e28f4157c7f50fd2000a156ca9d104e0a1a154c87b17310a6e10289050b590a5e4808f8a850f0a6c5238a9705520a5c33482ad01d617c42fe8a9d0c76089c10b8a7f134e197414342ad852e19a43f18a768557277c0aa89cc855309b44ee82a382aa271214dca47285a0a5e13689dc852b119c2348663261e0922148d27b012509b6136867c851f11ac23387e90b690a1e3ff846b08d222cc43c89ef13890a0e332882084ff13ec06b427788ce11a4295852d020626143b2899284df578445a426d8bfa269c2f885d114fe2a74135c65f04d30994485888f08d909962358467034616b2131c7c304690986335960884bb15dc303857a84b3096408281011851096668981031819086e797821b04a720cc4168ddc84373cbc10d8d8e849f0ba41af421d862a2b3a10dc8251b21084616683ef068e0bcc95b804f00590816234846b10d107e60fc83b9077634ea0fccb83076e2e2a0f2c07d2709077e6a58dbf0f92374a0e9c6b72b1d07363ac92dc835b28c4a8741a987ee4af20d3d1a70b4246f20c6cc83129906260a28f4c802f005c202417b802e37ea0bcc01704a505be00b8bc482d7005c7044161802e38320aac0171c35054e00b890682a3005c48b40e9802e03a209ec0170f4104ce00b83a68263005c4aa410f802e2a4a086c0170319037e00b8a8c81bb005c4f840db802e1d2206cc0171501035e00b8a7a81a7005c3a240cb802e29e2062c0170e8d030e00b87d48183005c0bc40a1802e037a04fc01714c5024e00b8a528123005c358402d802e00b2035c06b2871023672f862325c9022e325948280af082c33e40478cd2190c33d401780ae005c02340658c8619e200bd285002d015e4fb8047002e108402b80d11ce650ecaf4845f08962a544e1895110f2269451d89db251e1d0c54d4047808e291430c83f30c821a7435793c90cfa1d54779861d102a1c94285405f8cd24f2202bc26504c2521400b4047948a027c544404182162c9201cc4510f2100363d887310f65001e2f893d4800b09e454f4003800e4714001919d000a130c8db4005800a403c001919d006e003400381a7238900663fd8254801b00648be8007238a000c8ce94b923961bf400691c90e6200e43c1804106221dea020c007238a000c8ce8005201e00dc8538edd073d00e600387132389003600691bf003245f400391c500064674a5c91cb0dfa001480780370d721e6438786e32356020c8db85150282236442b808f00be4bec2dd9130801b001c0018005001a174427b4019800a403c001919d006e001c8e286b9129500168db8039239200148be821b22e201241308007238a1b94001919d0f4a334400c851d20da46ac8538145018e140c1778077278214240c44039800e4714002917d0dca000c8ce86b90f321c3cb868929214e4b9c038831f20da051406391b726ba0004a2d810c800b003400391c5000646747868075000a1b7437191ab09c246dc8df87a5008e00e48e4829522e20abc62e86d9239a1c5435e4039800e47148db87a500064674389892925ce355c836803915fa45c201cc2af2999001600391c5000a1e948db4005800a000c8ce8007177e4712002c003233a001c8e286b9007a41b40219171055e53348e487990e1e249c9b4892925ce010487d9593239a0014006846508f2159c14d91bf0e5a13848e591ab236e44dc02b400d807224bc42a89270efa01948d58003233a00348078037000e47141cf90a72b620e0c8e58703146e45f2032c003233a00348078007238a11fcb8491bf12524b9c5c6856300c900e6001919d000e471435c93c70e2246ac00391c50dca00e2032c6e300c6249c497936910aa38544c6859b03b21802006cc8d00ca46ac006917d055e45c400391c500064674b8489591251011e00391c5000646740228047009241b487d91710ad20732032c00d007101761a3964c801b00348d591b70033001c8e286e50006467435c8de10f4a249c668873320d9003600c800d214d0066001919d000e471428e91b6801b001c8e286e50006467435c95b1239625743c7800122d100261008e12800f001c8be80cb0012017400c900f00064674367804923de46ac00691bf09d6019487d808b0416118405d8727239a01c4378856f214e0ec48e5408b8032403c00691bf2a7244c42758009000e45f48c783af0716356a032c019201e00348df9539226213ac004805d000e45f4ab4918f075e0e2c637400d8032403c02e91ef23561d341a68a0105b20124004800722fa000c8ce91b700ca55a423090fb239a01042b788cf11a623549b4885d118e21b49ce950104fa429c9ef8145025a41b406c800d2932176c3d3854c80cb463c8db85d100ba02fc33e97068013002402ec019201e001c062917c801312ac00491710d9e0174b8191aa80bb000c1474019800e45f4001919d0032463c02e84b3099246ac8df821b22e21b3caa8405d8032463c001919d000e45f402e808d21f602448b882bb00ca01844f186bf0115024603086c713c5023600c918f000e45f4ab480ca811742a48e44065a396017400c918f000e45f4030800922e255a487d8abb29810176003917d019601748988019231e) (q (ReplayFast.packedGroup 6 0x6bc0b880188783105c11743b1809608521d6c5fd01d50e9e18f8d86874b1f0c2bc437186e23522137c71f04de5a321c4c4850a1d0dc63e48dbc86cf20bc40d42ef9b9a0c7c1774365811214d40a14363900e4cf207ac64301e90816102883e85df2e6c1778b2d06e2361c5f283651c5a0d8c1b383a508421d6416681cd0f660bcc06880f90e4225449e58c3710f24a24947838886cf0d9417783631c5a2cb45f28367074b30dc1d28879251e36b438d8dce874b38f466d4393a9da073a1b3c4210eb24b1416687af0f660bcc3ba82bb2aa50d8e1778365165a2f941b38e2d165a10843ac87af0f661bc461b878106c61cd41c982f70552221a1cfc39f186d0e8e1f789ea873f34849a38dac87274ca469193471b5d0e261c487430e3635721c4cd6b22ce36ba1c3c6370f9210621bac45104421d6421382cd18ea549c73c88ef01f2036474e8e3686e710f40d081652ddd0dc65968d8708124a141b3cd210646336a1b2cdc91046373a1b1c1010206343a07dc75901f63b0a1afc63b17f10d4e3ac8e94867320b46e7431f904e373a187c0df26410c1624087b10eea13b217ec3d111950bbe6e382ed9b9e20946e642ad88a238ac12a81af01bd0aae06d82108547221c4448859117a0e4a14dc3e3075d0a561fc92f2851f1c743d942778c8e024c40a426f81520c2c04e802c84db4d0c2da426b81ca03dc0164205953a08144128a9d040a09ac54b96e510522a42135ca9d040a20b45234269822e044c016426588a2037c12841c7822e071a131c0772d4a1732102ca8b1312081454382ed04c6081414a826504d209b4233846914c227341558423123629cc4c981031c521dc452181a31fe626ba131c2fd040a09ac32f826f04c609dc0d189ae84ef0994102826b04de197c13181ab1486111c0cd82690c72085c1e68ff32c8e0fbc55083530759098e1348639042e0994232846b08ce16b414d89050ffe23ec55082630ae109be134826d0baa2962135c26d14b209a410285d513be081414a826504d2119c2348a51270603fc0cd877114e50816132826908ca11ac40082ad0cba09bc10b8639054623e413b82050baa0ce413585730ae2066c3f4815f02da1f0c9c189d1142e273a102c65d10020814482826504d209b44e9938303360ce414785d7146a4a744d04277855a1974400826904de18e410b8205110e0a8c43c826504da11144c382771342390c9d08a352b12289213bc26f088a0ab432e880104d218e410b8205110e261c15188f911ce089c14a826508ca11ac23385d509aa0ce41358573010e066c0d587e502be05b41af820d07a628aa137c9c50c7e09dc156865d052a0994134826d08ca11ac0aa95052c6e057c13789d312d617541b18573132e0bbc47f426f84ca18fca82815f2c6e09dc156829504d209b4232846b04320a8c47c85730baa293c137897684ef0994134863704ee5b944e592852c6e1024505898f0646287a13bca6d055a197414a826508ce11a418288f911d614b429580ff0eca29444e089d92c6e09da182c2ed04d218dc317826508ca2a5c11a87c304ba057ca8289c4855b200414a826504d2262423282ad137a0c3c32181552a0a108c4eb815f060a18dc54196551de608d4532867d04ee1f0c2e888ed11f60972182c98904ca05544eb82190c8654140af826908ca11ac234860f11fa15cc176c5d10cf90ab6400829504ca09a44c4846708d2085c31c82ad040a23b4532852d0a5603fc3b1876d1436112444295f0855b2624176429584d20c1431b863904ca09b414a89cb14ba29c497080f10a6a263a14ac30504d218e4132826d055a26dcb728294855b0994212826d2caa3bcc1b2831f14aa0ab4534436592ee0ab44bd4305953a18fc33d86690ca219f42e8826504d2158c4c4826d08ca11ac234880105fa18041b189c5042e183c135829b11fa1f943f4819b0ae628f40b6830486c70994134846508d6119ca82842302be3fcc2b988f912060a8c2d582190fd227421afc26504d226544cf816d08de26721a9c7ff0fca09aa182c46f14550bf64c48a7e854711ac23488010cba22ca134c269153909ae235846705f909a64c48a7f04ca0d4c151826b061e29dc1368a4d14b20c144ee8269134d0d4e13589c4854709ac1518264861f262432e8665137a05544eb426b84d61c2c53b426b84ca085c400898904da296453f89a7061e197413589dd270650b40cd8a970c760a6a19cc8010cba0a6a14ac9c10a6626e213bc66304ed09be235846708d20a54081866307ce09ba189c4f9012109961328a46853711ac233829a85d32a8c078966c855b14cc29a898481af035c01684890b21099654e831304ca59544138a9684cb19f42e8880108ca11ac2338469138a085c13285f305d229fc31c865d0c1e23f442385730ae216b42d5815f02da1f0c0cd87e50fd228ac51e834107925ae2132c67d0ba209b452c82ad0bd6099471689dc84cb29fc4d3830f04c90c4e7168312866b01443bf431384da29644c58a6d0a6a27741898a6c863f150429d8a4e85df23a41774313886e0a52187ca7f060b17744d3416b8b8e1bfc1c140f5885a4a0c071927f01ea05aa14ac10305290bf6102959085df1194233808909a90bb63308a64855f0e1415742eb8fea000a174c5f914ed0a1e0258077016d099632f826526865aca136c26d050e) (ReplayFast.packedGroup 6 0x1d76673882d19950d9e3378ce106cd1d36aff872c8e67339c4148cde8e5b1cb4399474999ce20946724747889a4e6a3a2c19b13691c163ba87048e7f0a4ca8e89788e77049412d45b58cde16d478a88351bb51cc632c87308db30ad43d8436d86da2fba307c1a1087a150a2efc82918790db64148bea85ef10945fa8757163a0bdc17988c10db20db42ef860e8dcb1b94693436799d20d9c67147378ffe2e1239ac44725e91cce6ed882f1bb91cc62f08c9a8e5f085cb39841b11011cb641488251bb11cae221880117091c5659f8b5f02da2d62382c7170f611b964148d2c8d7b302c3b28c1288bb57dc49d8b8e83ff15746bf41ad83fe06b214ec45d025a0a72336c79f0cd916063a985808b7f105c2df46898d7609c2157c59b055d0d9e3c183668d0f02cc246426389ba098a143c4dd050d062603881888cff0b344bc4627889a189a317c4c7293518a60ec862882a7109c0a9461389723862086c21f0219177e9d987e08abb20cc6dc454382c65bba061c42b01862062276d3471b75138e41a8d2689ab0eec66244938cae36ea248c1651a71117622e8d01066232e222ec32b064633221aac32319950bf66678d04853b0ccc575832d197d09d609d8ffc80930b0c1638049016d096e166825a84b3010456640b3921202cc252404180822bfa0f5cb3b10522cca0c7c7ed2a4102ce2ef960b0165061e5d38829173d039e5d28825174d02ce05987050bbd02ce05985df03d63f7c12c8759292a1ecc3d784eb09c613a428780f901ce12440c784ed030d0966059890906a907ae05989090bbe3f7c05e89f3093e1cac05f820b0539063e79e81878dca172a059c9090bbe10842a185e9031e27cc1eb9285016617d4093845d07ee0fe4219827509aa096432c8249110e21ec0f5855d17e60bf40c385471c423b820f5c5f5121207ac95292f9090205d42a3849d1dc226b427941eb8d7a1a1c9d08688831f177c2a185e9084250ec48481eb024e4a147bf867f025209d426a82590e2a124c85192f90bda184c181818f279a424c00e862e8e2b14e4371449389261b0435e86310e2a18640d08cf88bd31d64a2845438a861d640f581270bbe108405f867f05e60ae47ef454383d6049c2ef89090a8617a2307c4210eae183c3d546138c26349a392c7251a591cae08081031a291c964128d2a8e2b1864b658bae8e2717943744711996a2094659460f85760bca2e6c5cd1a2a040c607425984b220a43074705a92a049a374cda5104a368a372d2c70df25032371cdbb104a36e2360c52b104a2e942f08dc28d7b370c4178dc086ab32b44178cb286a30d441aa42ab890213ba12dc29f0556096c20542ab86920a8415546b78eca2dda35ac61128211ac634c872a8d5f430c09a901c8d5713e43c0469d84e61d64943469b824e3f7a347c19322391a361398811255d1a2e03980772c110716319863517d901760e2805c8b170b1c2c582c08d0f1a1c5f546899a9a1a1e414857e8d0b429409a900c8cc30404330460f8d0a04043074685985e041460941eba92a177a0eac1d51fd23ff40f590048d070b347c380b900923c9a340c66d24ba1e3c932466d8f121e6492f46618206345a0acc22302b118be97b93b10b9500363d8800d0f01189608081051699186632c8c8b004917a609491b3121a17a484d4613905e20a41958d2e8bd3096441788291a5e041408085e88c1f040c68c45e98ece30ba2f3c8331671177e33785d59212086a2e6c105020230aa2e1c66f0435170631a85df19e916fe19e81632ae116f626984c7204916d66c888291b1916762da859d183916d60818105180d169e3098e3e830f061c97c45a5884e25ca2d0c5550b8a0204a0142f186660c9c6304005800a0bc228ac5151881167e319863517ad16760808cfc8aff354c2bf8dc482d706e4335816b27a5162e367872280730b3401c45438a722c8c2a18d968b031c7c3d6457fa7422fba2bec0f9298a28a22bdc57b0afa12c4519457da346132c800457ba322465c25f8ffe8af3088c83845478a8e039c0164577954a2af455a8163160d159e03c930483f3159c0fc8d548ae30ccc1938d268acf07e42b3456f8396071401645699a2e040c6084567970e0ef469b45659a76363c3e48d828ab32ca459c87c9161115261a083b28a8f151c01642a58fde1fb4152454794be5492296d30b2b624b32276c1bd09d914ae5d385e11b8914a61a387908a3b19ac228929104aa070c06f451598621f2460a44ed836600b226acc41105e30f2252cb3b104a2ce224fcc43104a310224dc49b167a20bc59b449b904a20a459a449389262e8c4178ba8892720944148ba08923111ca43448d92120bba241c69b0cf911fe06c831688f71404336446f803a00440ca446b9b9220a46e7446788ce11a617796e504fd119e13f9285165a0f0caa387f519b6000c19883ea88cb03643d7427f85de09fc20284650c82585c3aa8c09102a2cb433e867b0c3a3b0c28596a727fa4eac7ef446585de017c13f404380861b1c4ea44059b92361c4158dce867312042fb84ee84ff371c19c8d86811b3a5472f808d2d4e09fa200d2b30e761b642178755256e013c166822106ea1144a9a879113ca1eec06c873701210bbe1778dcc874f1134b1c42ef85de0e9c1f9d5e919490fae6e595f91ac90f9e09390a48787313c1988ca28033)))) (q (q (ReplayFast.packedGroup 6 0x7fc0af80d1040a239c6bd4353920a11047db833f1b06176c0d18d85175e261c4448847110e08643298551143a38bc28b8d7e867f3edc6c742e781e60d4a083c2e7020e22ccb7282ec85cf11ac083c107144622ca0cec14d0296025c09e41079166244c1b3963709c6041c944819c84bf1d443d9422d9aee20946ba419dadca242c0ce80e7085a1d243b686350836221c43d822d02be4be43748713040a1b8a0ced6e50339081632c93470a62322a0cec0e7085a1d243b6888710f611c4084cdc3104a3712083c4e32c6e061c0838109030e178429588291b81041e083810991ea1cb2083c4410cb2086420f872d06da192c45f9645103218d4165841b0e721f0c173816508e2097c43c887d10f64a3c47e891f268e0924123934904ba15d433981070212067423b860d0aa614f4462833f14ce0812173c3251b81097e20d82cb088208640b2847110f221fc43e928f115223f41248247269209742ba8107021206743068553118a20e419f825f11b2081457e803d05cd1db632c93472692357a1b3c8b309c60d9c27196e5094a5b94059876986461d2224dc0290dc50d9e059876909360c8c1b34769917e0c8c46041838146060a3b3c7670eda1da461f47678ece30ba109c17b0425244e45981111226177a488c9110bbd244e0888911adca127a3b3c7671851186629f86188217042c0808b269217109c34382d18eb258041689488920f031c01649059f6e240660f8833188118ce3198635175923fe3c086f10f6523e60a59605029d23b69a3888710f63422475c0af029d16be3f485ae9143228468144e389c633aa46fc0d111cd062e2ed818b288d138e46f84e291cf120474a94e32a61237e46f86e48317062c01444e391ce138c68148e79f6e340c4198d2a8b3b167457948dfadca1c92350c6a12731044608888df285a235a44cc89913220ae4b0e48e58fd234da471ce7d2bf5237e088825384a634ea46ecd531052353246bcd53104a354246ac5db1715234eae087ac919f361c2ec8d7a91971fa45e848c3855e35d2459c8b30b850c063f48b0e8223230c215830108560442461c66f1bce086a460c42b1de607aa45fc42b12123bcc39948bd81e6599c44c48bb9a5a34841578cf8916b02940a742d18f660b4437887808713045c134813d07110c4e068831291673edc2da48b191ae36ea450c82d1a59094e129882d1aa5094e129842b08a60c0244ec0452781226e4168ba686033bcc2da42ff99ca59ec5f642a390662fb2014c5390051090e10c81a10546090c18082ff117522660798759144e264216ec219087a1ffc721888710f6216416e8950912f03c40a540d78c8a035a44ac1b1295503be32680ee8627143c99d848706252216260888490cb0fbc43245bd87de0572260c4c10b7a20fa260c4c1099a133c81441e9a37640240f490f4912301e499a8098911f40fc83284bb20612216813903c9103004caae40a7814e026c016474b8e96371a3ebc8e107511cfe2098cba87f30fe41ff83cf07510bde32387d684ef242413b4295abfe02fc14a82f684ef1cfc7db8cdd0e7e5b9413b486d8b061ad213bc73f04ee21b469288038eaa1f4e32388150f5e1f4c3e780d8868f200c98a4175868e05d4b0942778e7e5b946a58d8b04ee595439f8be91ada36fc207885f8f86022a13bcd4b04ee21b442f86ad1a49217e43696551baa2fa461c8dbf1a4a217c33286392dbe21e418e8ca890db0c846c545798af204f213bc73f2dca09dc654431d888a0c7213bc73f10da59545ce8d4b0eaa1ebc3d98be90ee61dd4390816304ee178c302886f832643c218ed28f12c64ca499580ff033659bc782831c891304f4244486b889e071c128886b029521b66c58d250642337239fc73f1ba1218e4318dd490d7070409e48698bf63a1a39fccdd1f3657fc39f4345803a00441a2474b8bba367a244c50f0a22122427d802c874b192c3a5927b102a11d41d2473f864a349218ec44d0e7d0b3e18e82cf02e5218e3fa8f71000502861668e270d5a114408d81af036a1de405096408307025c016417382e6060c0164861879e507242fcd4b02da36fa312c62516ee040c5a4485d8fd22e1a42dc8231749215e063812a84f309e401648538a0e160c40a485190a22e9232dc65b2cb920d63f98b9e8b2718f42c947d18f922eca214d5a12df9034e3e880d2872b20d4250423b867a0e520bbc6f7063103a62148e3b02ee03a411d4851904e2e9a422c79310c12076a1e822e8faf10bc40e87d7270d20fe9179259099240fa41ecba717360abc5c348359ac6200a3fdc33316b514a6166844d0a511ade3fd86b716f52086a8f87db1c8120465a08b8902da2df2401c6fb26160c623fec4f70dea13ba3fdc7690ece2e4a3f9cb8b10562e9a3f7c7670d6d103620691288fdb068c3c847d587721e463c88bf88f774e2c23847ab85a600b23d0c10521091e460b18fce8f1f0f2c65a442d97da20945f740e3889e10b411082cd01c50a7614e8ae48f170f1c7b447478662332a205c2d30e8d0df621382cd1bee283212dc627195908461ff83f106f9038e07183630ea6036c06c8f2081c70b34227842d043e4adc17988ef01c6096c2058315023e08420f9c5db03e51deeb358d548ef3046c9508e268ee35a1c9da96528edf0eec58746578caa195c6c047638162053a2efc5df1885) (ReplayFast.packedGroup 6 0x24246048ef30eaa022c6a9875d17de0fb41f887c31b76124c0498ba7077a5a240b1887910fa4a3c45c85bf06b60c846bb83e51a5a32d44bc80ff023609246214093acee310c248843717de354c6e2857f081e13f443c8d77251e09249a380ff1a5a218465a405d8cde086c2ae8fb71812022c69d8bd50f8608dc5c5968910fa22e42df809300ba3552049c237171619bc2ae821b0222361c32b8c0917aa024c053c0cb0bca35ea02ec66f0aba086c6048bd51f6e34ec11b8b8b2d1221f447e81630222361c32b8d7f01161f0c32587551b06064caf386a7031601745d9825d1af6153c23a86b50a16143c27d80ed027a029c2b7849d0b9e13c438e82a4846f35fc0888d870cde086c2ae8ef307da59dc60f8c2118122f5431a89090eba1d5411b8d83012619c43e98d0311da46c211bc1111b0e19bc10d855d1de60fb4b3b8c1f184230245ea8fb71a76022c3aa93a109fa062c43c8d7b251e17d49a38d03051e1ecc2ad87b70b92172c26d86b4831714c42e041118cde04440c5874d0ab9089620e87ff0346085c2a881651f165bbc43c928f1206196c1208c5883170444306865305ba062c1b6818711ba176c3c28225105214dc6dd4225822218341b682dd030e062c46e872d044a109416882371ae10b4631a82d085bb0b7441482252bd232d216ec111044a0b747f984250e590b760888d71055e376a168c5db0d590a462e9862a844b04442da41f387de5ad2088c291022257fc08882912c160444148860d044a176c21686350aae235c5fc81630d5a21e443e822d251e21dc2f1849f18b207cc07f83b50e224e8c1f88978844b0a443b3860d05220444224842d01ce1d2411695e91446106c15795f111ae0fc419e8ddd0ef20b7424f4111852204440e2c42105a1044614881112dca02fc1e5871082230a44306876d0df65b9408881c5179a138c60a8441130e221c4ad887b0bb618d40d18baf0c6a330c1128d5108365a8423896bb02be237c6a341c58c66068c2ed81c50e6e2f1c3ea8cf88e6f071410c844118d2261c5e88bed17861cdc44346338bb618cc5d586ad18350446148860d0df65b942ed8111017e0ed4216822d0c6a06943c8476d9446062a37dc2912dca1bea3b3d58d01cd1bee07382912bd21c42187cb73104a2dc2148c5c31f6e170c148882d061e191c5e7875d0eaa124619087d31a590c3e148860d105a2fbc6a985c30b363714b27885f0c550a462e1860d0ca60a4446a8bd50df6024e3238755102a0c3c6bd848124f6024c38b87b28627204435e84908523170c37d82910b861bec3068bd50ca6166c4678d7b061f0c3c3238755102a1f3c31a8bcf0eba19cc48f887b0f5e1eccb5d86f10625167e2cf8d9084a3128c809807d04a11bee2e1860d0b36192c3aa88150f86576c6c18bd50aa22ecc69d46bd82c605a45e946ad834a1f5232ac5510fa118b63158d828c1b59543064625905a32d2306c66f2c6e086a2f3c75f2a45178e08d886a803f1d545108a6b0b1a007a2f0c7210609171e078889700e2053a2dec0f30eb22264a004117822e50cc039814c8a271d9c2898c0c8927195424941538792054a17bc75705ed06be568928681af06bc06b440b8792102a244c645091116be32388528b3f166c3bd42fd99820bf2231c82f08c515d631c8f1289831744260445d88ba178a2aec5b51f3514a621293a28447088c2944039844200e22abc1d90229062e1a6818a820f0d3408342658bf61204b6f83c102be03442ab8e570da209922abc5fb1cae4b942ab87dc8a271d9c35e42138426085227ed3a110f24a3c0cd81bf09fa4cac72244fd8cb25bb49d04175836205d2187c5311afd0a4605785fb09021ff43228755052221a2112cd430a6234fa0d7c225035d099628992fe835f191431684fb01ad05ae97982ee821f17bc2aa866b0372171ca0286ff0442201489984f901264a94b79816b09fa3ea41f68816811b17ec046401982fa00640d7830f021d0066228826504aa05c400c861b0b7914961e7965a86a7232c5f7433f84aa0cfc1a9419d819e067408c813d2c5e00b2120c2410a4a16b21bdc37b024a102a2a9c32d18a5102e1a08f8302e60a8e112840a836b389c0da81af0d5a046c22880a3015a0a8a17fc2ff167114f61978ad48a2f000c89385a9233d11de3fb8d3c822b04547db866f04360d34b1d818a853f113414f854888d72d2c5a8882b16a904561a6818b2c7616d2067c2d3022a13ec07080ce88cb49ec3bb4435a6ea30ca062c6452de65bd4285855701891036a8f88210fb61f343e34407a62652ea1b3c4b924950d4e128825527823b0a19fcec300a21ad205ac0b52b3a3c5a173c85d174d0a3e38280c5051e1192151c7ab227507fe9e181ff06310126985804883ff0c54964895f0df6101a0c5c10709c604440c581ff0b36039c47a8ac916a611049448b97170e16bc5d342058c4a575a042cabf010907fe0c5841f15a6062c0ff8f7f0e2107fe08881070b3607440c589110346176c337840c8317062c44d8b8b031716d408384e3022207fc19f8e4710663edc2ed8901054618d42ae818b040a179c6d182e70642339219fc4351f6e24144c3888710f60cfc41982a31f22370a19fc9050bb6474c0af84591ccd07fe48283530bb611040d18e47130e221c4ad887b0ca60cfc2208fb70b3e2f5420e96ef12a2)) (q (ReplayFast.packedGroup 6 0x176012805d1016010410d96d907ae32a202ec041008e0172080c32b1b190176012805d1812374a02ec0251036061c02380418082017408081eb904e310a080c22300820174116870b0202209c6964101869a202c3ef8101104e07ac6e2422d808201744138b3a84470174405804108a6086a0f5c7c907cd01060f58a4d008230c402e81eb149a01041118acc808307ac2118ff3149a010468e8da91b8a099c6b0404180ba07ac52684231fe60104111c34d10161f7c09387c90b9a4292020c59b0fea0d3440587df046e01045958af91642099c5864041824e1f2402090de83d707ac60f4175acc608e40c0817504d606ec107807510c907ae0f58b1506aa340a0f5c05d123a2c541a6880b0fbe1594681810107cd073e0128103020234420e2c0251a49063e012937880bb01740c78d2a80bb01741938b39031f302402e818f038a20ac69341c59a520ccc58141bf905630f20c7c05d064e2cec4158b3282ff061c085c025103501760bf818f2dca34ac085817f031e5b9402e95e917fd01762118ff30886200410c805d250a35d4133833d1ce255e466b419983561fa4847418f82fe063c32684832a09063e012817f031e206c598418f8c9a54140b892e3149a166c402821f141e58d423d87b90ac1062e0128dbe830f0094597417f822a30246c74115a50a0a72087c0251b15042e0858ddd0c9a54140b8817d020e08d433e8943017d042e94282fd162d04260128dd2820f00946ea4005859a109c002837c814f201411180a6820b167c17540e79056353206dcae1066632c2065c2af18350316166844d06c60364166844d06c64b34150873b01b60bca059d31f0f59007e078801e814f109c1e482a308160d046c98f8304f10176330810a80b315a40828101185900a62e68258804b0094337855d00b23edc012802904a501662e18025804a02cc20f80a70bbe35a408a40258166016445f80a700ba07ac059802900b204540bf836d2cf621e4947802509c64a2c4cd40b380522374053d6e500b30164511811480b3235c014c66f005201642ae408d8dee0eba02cc0290e5a03141b680592a9a177a02cc029014e1cb4212808d0c9620643e189090e6610540c3821901664e8ca1d83b503160cf402c843d110e22dc065880106b22162065c0290e5a2424399805d03d60cc46ed40c580521cb4212808d0c9620643e181872d1221f44cd88b90b7e50ec0c5408d814e0234212964b016700a44cd40a7814e023401486e5005224241918732814f00a402e81ea811b1cb4014c029018a0234484875c8053023460480b3018a023402e946b05ba0bb431a85390052029c416889b1fc614ac08380cb04fd029e5c595e7014e5752059c0c5011a0174073875d01661a1c5fa8757179e1f0cb1a864705ba0c04148882d1b8900a602e946b05ba59ec43d891f00520bb2073c2d900ba0314a35808d039e0d3460487550332022c16e83ef07da18d4b3d887910f64a3c48f82d101ce0bb401485d1021220b438d8c1f031e043c33581b9285e57b42e4855b051d063e2e888cf0bc2576a084c05d018a51ac1968d9081cf0f3c14989eb0756502c0df8d30818b073caff808d8cde086c04681090e220314073818f011a1b04084863100ba129421693a110f6247c24d40c580ba031434382ef039e112497a89f30389031604681090e2257a407380c5031f54bcaa3849f0e6208b2062c08d0212039c0b4866f0b3617fc2e9834d10dd0236337821b039e102404685c32c16073a046c66f0436017404682ef018a10b402e84a501ce1b8c152887d10f622e448f805d094a18d40e7844900521c4c388828f254a1f0c2df822d05260f2c0c740c5885a017417789f3018a073a0e2c42d018b1d2424f86e30c6a0174252967310f24a3c32c810322ce0914116819b1fe60f341d18710811b023421681c50c6a0a9443d891f01ce176c24d408d811a10b44128635038a166c0e7805d05fe21ec48f82650dd217ec18287210e21023621681c50c6a073c02e87492ce621ec441891f12c20994374808d0bf612043828739018a1f0c20c8ddc839f073c484825c8603576c3168bd484bb09742e141cf84ba22840e7825d06461d72176cdbb105a35fa16ecbd5105a2fba168c62519010b2e1a98be484bb5b9412e82cb0e490976942825c85975b943b481ce854b18d4b399689061d0996329853f0bb219ca12ed6e5039e10b4392825d093e5b94a4a876884bb18d402e8025110e21ecb39968927421d2407381090d0e18d41a68025110e21ec13286e90bb2186211bc3011675073e02e81c50cde5b94a6141c580ba1292085c10b1601044603981ce820f176c329878481270f7c05f405d8222017408381c511ba071402e80932bd21cb40c384252c6e192ca1d836d1032062c20b968902c61f0c19e83b925b10716088805d020e08dc02e96e500ba024caf480e72c6e10b4b448879251e09740e2425f889656ea12ec05d012657a4073811105da11242399281093e0164116943b07960a4c1f783f107521d1418a41c584ba017404995e901ce04441769637085a5a2443c928f082e085c0e287250e920b2ca9e822d0392127c9a386e284bb20043ff8ddc84831c7c12f4237adca235a083d63b020d024e049899a831735dc4148d7081270174b72871080bb0444337855d043601744168dcf1f6e) (q (ReplayFast.packedGroup 6 0x134c1b384cd096a40d21b3c4d1099e0d9a269c88f20ca134c25e92408bcb20ac5f745578aae36822f0c4e127d1177e8de900b03c644ba2a4c3e30a91173e2e78c808a9319dc0a3429b8a920a6a2edd3d7000e122a2ecd3fd25650d660c983588bab44b480481db21e9174e89781db21ed173e1dd8c7683db07b489445c98d2a4bea2e1ccb5194a0abc63b45c18c2a47a22dfc1bf0ac916d631f8c971d861874b1045ab8c7e542c075458b984a123c614457f97d615fcb2a8b328b1335340b48be08aff114c0c0457d8c82380a2b4c2770211158613b8561104604222b0c27708c60d6a2aec77b0b3e36222adce2d0475155e4158da48a9f1e7c93540938d26024a2a6c4452dd50dee1a0837b2c49152e0a28212848f19942228f65048d151611a952f05b914fe72f861d0fc507760ee90e5228e079c7fa41dd83ba440c0ed902083bb07840ee8fea88cb4c3423245398346069460c45379d1637bc0ed8eb48a6318a438a4403880604941bc449ba31240240f390f487f3108476343498a621052137c22d093509b608781870baa09b20dbc44d052606dc4ba941d07f20d2408e963904de0362298c10f077a0174180852b81ce061a293c721058d146e36686d30f65146660193ee89fb19b434087950f4a49c227dce992be513a607987590a1d1306274804b09150e3626284c0812b0e343da85890fd600044a988a7012913b60ec8227296905560aa8064804b0094a6e44e3804a1d2a13bc02504ed136e0128ca083bf00940ef44c1804a552a252c025169d127e0128d6e89370094a2e4493804a1d02248c02518bd120e0128c3a88f700947084441804a153221cc0250a9510c60128836885b00945ca4425804a2e0220fc0251a8910660128b42882b00945ce440f804a2d8a1f4c02518d50f9e0128caa87cb00945e543b7804a2f7a1d2c02519310e8e0128bb486fb00942a2436d804a37421b1c0251b610d6e0128dd686b30f8c33b862921d50d564138bee818b1ce43a9800f01890d4e403880901210b3e2c5872884e709cc21392af059e364a13ac27520c10c3e3ac94c4860b01dc2534301804a3af217fc7f91fbd0bce012886285bb00945f44217889a22540ce41bf802e039e01282770435005e00b8dcf063e373416e830e802f38b400b82f305fe0c040df82dd01ce085c1978dda842f0abc400865f086e085c320882b0cf619f46da8d710c3617442fc85fd089a37046d0816d0aa218e49d0862b091e21e443e87c3251e240c32d88fd1032205472782470b56149c28d83a507de1d6c0cd87e523661f0452d83b281cf039c6a941bf98860b740df4301802e0bcc16e83011bb60c94696430185b220ac7d542ff97de0b744158bea85e7005c17982ff2dae1a8c33e83950ba217e41808dc31b72368c0b6848f21da1164104918085ff5b5c38582fe83d707ac62042ff8cfa174417f83018caa088a17fc3211a550bce5f7882717d9028603e856c802f005c0508ddd1062028467388bd1bb509f613e851900050bb631f86a88143005c0508179904e3392050c8bd0301005e17682f3002e354c0738017804a09dc18082ff004a09dc3208dc51b9e2fbc0508c43086e197c2bf95cf10f235dc947824901fe005c2768d2c8143376c6e7817901421a9425181291a5a36946dd88b1091e14cc9224301804a09dc18082ff060a0c3e4158dc8860b20ac32e84391b8230f45f593a1055e21e46b8928f049203fc00b95de8603009413b86410d4a0c04959875f0bce15f43bf4301804a09dc17fc5f91bf10bce1768ce71056337a176c02504ee0b769e4867d0d4617e4168c75501161ad419a8ec2855b190c122c0410cf2119a032c04108ce0194122426b84d61d1c6c642a5804a2b6a150c02518a10a4644284c1052220fc262923885231344916426d804a3b4a12ec02518f9092e357813902823f8211dc0251b3d06ae8da8141201905d60128d6c80830104951822c80830104204810502ea5b5c0ba8c09020a039c0ba8c09035604141998d4e835704145844175820a34ea0b8c66905590416020840904ba01040b881050d4605d400c81ab0496209c620823b1ae9092e59d832d1332339a0d5cd550b3e2c5460f8d911afe35ec0d5865f0206123c29a8e290496182c136417582e23024082c041003204140ba882b1ae208ec61e41759bb60ccc59d41058b3604120b8c25d008205c414882a102ea0a764138cb482eb097402081710d4605d42cd839505390a86020825d02e20604148859b1ca60e540ba87df053a209c1118dbb1b4a1f2424791a8853b35fc6bd848f0fbe15948d442918302166c6c78db91966394c1e783951b46123c22c9180830306041488831104e376a148cd8d104636420c0cdd91bba20ac6c74171889a087c21883e92ca65a1c507963502e21b443f0834906c60b4c016867d28323e0a0bac5f90302190c07581750c364ef213cc7bf0eea1fc2135c333065a337a12ec0250b3609744314265804a32a212ed649048b091412cc80b0435094e0128cdc84770edc11d4245821200940c38c09103508e61499422846b009461c4041808208d49518ceb046a4a8c020823902aa108c60a8d531a863fcc1338d36847308d40208239064e4a8c69d4239846a4a8c0208b08846b010402e822d804a3af4597405d804a352a020c041008e0172111c8271b89) (ReplayFast.packedGroup 6 0x469a11dc7590f65073616893c881ab369406a83e51af503561b280d517b210246858323250a334a06ac23b06e6368406a8cd3292a0fa46d1841d0c760d946cc841901a2073431f87590f6614443d786f10d5503561f48da3083a18ec11d836501aa366471684199b4a309c117938b0e350fa61b996e51b410dce1b283731b4624241988cd286e7208c6d24365963e08ec6d2867d0ab6309c33283e9088e356c1b286670be64f5cb1993c9171e366c3218da306e62f621f4c55b184e369411d80d91a16110c97a92f30d262f646d18d3f0c760fa46ce83652dd656345c743e9931208ea1f2c3e907ca342a1f4c23b0aae18b4b0b832119a50f961f28c270476017c31643e590560fa443c85570c5a0f94604875517b21f4c9d08d9a87d34a3c995862d04760fa48f3866727910fa6332831d19190f962298da11a7e3edc31843c187d20e8c31583a4870f09741de83e8804b009420c842502da10b2012c025083e0f921b8c51d0d2257ea1b2c7f5000622b46d24239889a08e2154c25302130aa4084818685530aa40854109817e0f4c13b810908c616f41b642a98552582c0e242a9a92a0d943c18681020e08d473a9487110e0aa44994365a50a0b7213dc9f305e508963a9827b0fb24152111d3a110960e1a082c0070d7a1452003c19703be1b6408282230f92001c5f684171f1621e49478224800f076411f812d0c8657bc97084091b72049c2e680d1009a377438d93b51116421443381a306ca37340038da28447077c6e1822307822f8c2a68370820b15ac0828b968ad7065c3e4856b17491b662b286d9032e1f242b283271a5610dc371888710f64e841968bed13323392371ce5d1b71153632196328783370c111837107822e5c0cb81df0c762fe443c928f1b8a38b428a84451cba36a2111cdc30a9a088c2b2454d9b861b8c5f1863b1b8a065c0ef81051c5a2e5c2a685148dc71b642b28409250a34741918cd88db3088c6e143c1ac32077a082c1971b86077c71685150db204b40828be30c761b8c443887b0b820f02371ce432b1a35821e0c3c12ce6034466c863f1cd115aeaf4819c844b36e438d8ddc832f5b5c2b281971a862e0c2b58bcd1aa2077c1128e2d0a29089633e85d11a8e18dc331822513120dc22b5cd5103be190cb198d5306e235440ef8e2d0a2a11146a38cb711ca506c32541979a86065c0ef8d510ad61b66b0c83708ad71af428a81df0dc6354a0cbc1df1aa22c242b581970c86010433c83708ad7077c29a86a31a7d065e58486bd0a2a2f3408181df1a8e354484d93752b42065c877856b235a17cc1b88d5303be14546a386d90dc71b8c06c8cea8dc7099cac68d368db32c2438d8103055e221c84d8d3710f6049c4f38df119851af671681de8d5f35346ec87c91b81124612c868083731f940c781b90cd63b9c2e5423d892204b41b681092dca0c0403287550d5e1af4ad0808b12124f04b32823d04a51b0615b83188d7b1d5477983ed07e20c543d9897d1fbd1abe248836d02125b94356c6a7021d073e0e782348d53071419182528d4f0c9c0e2449189220422352c30100b90a86150825c8d0f19ac3e2468186da15a62b496e5021115a62b4826c8c170ffc95641ff880e07fa173c3bf05cd17fe15f872889a7496c93784b724990d9e26985ff06ce182c81946739bb657e46b84671814a308a337c13d116a00b22a7d1c90f12153a336c2c92c4e0b02161c2850585036622480bf08be0fbc06c80ce833b192c65940d9992e067433e861b040608240ae40cf8892117c1f795eb0c6a03640499611019e18fc64b96330b82186c0e8850d02ba04f2330d313262905a60b48cc2819f112422f86350126584406c83ef2bd61984067863f192e00b4b19861b2c45198631a844901260294329c051029d0fae89281db21d909063c9915681b3112497a869303264f5c31e845f07e20fbc05f960b25e618d404987f507d64eb4120867d0cf616142fb83950ca603644af92cf0d69194e18b82b3056a15ec69f43eb88924bd434981930b0e19f2120cc970c6a1124049845f07e202fc120831505660532120c67d08924bd4349819327ae117c1f8865107de18d43fa93ad012602fc1da92f32bd6174412083eb0ca60b2c001465388924bd4349819327ae117c1f884070c6a57ac0e880bf25e6194c42d92f08cb7208c62046538fea000c3d39127233e16a46e686531b9d0fae0c993d702be2fac3fa8c3d000620f41f5921b034638d46b942418cb6036612080d88cb71b6418b46578d325cda2a5c5fd11d602bc2a5814c8c8f15a4231836c8c6b193405f83cb08924bcc6599289017e0f341e586350c8e195c5b346598c8209da32bd3d72bd619f42e88c6d076a2ff431d87ed1949194e31d88231a9a30f42a68dc88c9b02fc1e582648c8f191c944880b017e1f7c31a8227079a064c326865302c643e2329c80b0fbe43e40b28d468c9b02fc94483cb0c9732743e48c6c8c8f02fc1e683cb16cd18d620480bf07962ee205dc76b017518ce6ab91db08811896599862516290c4e18986bd179105a60b1816917c516266a681630b110de61e883788c6335ec316cda3104e3692312c82b1675025637680948c33482c90884b3203918563b78b14883f059420f449184ee061a1adc8010ffe0d6a152c491054918361e3873c8c1717fc25b90488bff))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac24b4495895612521bec4ab06f9035626b80d48993132406a44cb89960352263c4c701a9134629a80d4899f14cc06a44cd8a820352262c4c501a9130e26180d48983133c06a44bf8bba035225ec4bf01a912ee25e80d4897312ec06a44b78972035225ac4b701a912ce25a80d4896312cc06a44af89620352256c4af01a9124625680d4891f134406a4485899a035200bc453002d035e2f780d681f34c4c07c427387aa09ca059c0b31021010e25b804285fb0bf4577447f898618ca1c6c037071911ce058852686f70f241bd415588a606fa08fc12d02a9019609680648187047c0614277a79209da201c3f50805118e36684c0887738b42b041f78afa07da02fc05f04ed090e21d8242863b199418e445d9346106221ecd2d104e34aa216cdbb104e36e21dbc6370c760eda00ec881003a0642212d57708310ca61978329188906ce13f964505dd035e2aa85a1280606cc06b427d84fa243a1fcc7f5046e423a044c08901a906660cc8ba707f24b84078952f0c862a9c204963315562acc133846683334b84078952f08460664af8820483334a14a978199168e10241918b4883332e9c1fc838525c203c4a978643081258cc093846703a21fd40cc43f9a50a4b8407884090e6a2db45ba8323155d0e0e29780d4844f089c2a243798c7e176a041c7030106199c97d437598c62b7c1958cac82db31ec5d8816d18cd02ee03980ba86e71fd4339800286e306fc6c6434b8ba6402a1a4c79323650cfeb0e82771bf217642f34313acfe4c52172c1651b050b863cf879524410af638186f70831008e28981a312450076011801d02550a4633e8276851f0a4427b80d4850f307c4158c4284f73da422142579b8205945f5424189d617fa11fcd4d077a36320fbc2770459047e32c86410459047615e872882371e8c120410d8da64dba07cd3c329760c5207bc48f01a9037e0b1843d034236ccb7740c58216191c0c340b7859a1d4c062811d1c9102ce0ec8312815753a4059405380a6128a048c2371659012667387e91989006602485010a121d4400c80d5044238b4179866b0e0a02dc14740498032035408d804901224f0c055952f00a601f446496a68157118c04880490032035412b805281230124048801901aa1c84335811b08a238b40c3851d04aa02ac2dd8370812338b413240538ada3e5c97d4049823e014c00c80d50236114407b80f903ee012422184630cd218fca40853f27921fd412a811d01be06240bd809101fa0dd43ef819d23190246228825502b6006406a8221021a49fc3ef83f52a2e26aca2b84f908321c5c38e80908093046c228952f258a01220fbc0f9023e014c08d845107c20f7ca9783750093012419f40f981ee047c0b882f281ef047c00c80d50236114424280f701f21ad419f8a31075a06e613d811b04d9047e029801901aa047c28e848509de17c4132411f808a147205bc3532af9014e00c945101a901267328a3101f90096012906f05c641ea012c2e105ca479200cce2d0f061a04405811b030e0064239811f0956114405b8049263e4c2c2968395070606e4a9789f306021a5435083df004a0b143228555050a27d4029859683730124255839508a20064b3b837280930064228804903ee0f740dc800329ee0f720fbc11b045901263c186810236061c00c8301076a09eca97880b0956009432280490fea0d22024c4ab101654bc012823f009217440c38545082a017431d808917f2058c0fb40b78f061a04405801908e6047c255811b08a20a1c1a587f50d6219acad280bd016e52441b9804b2a5e0f4401293bf07f10a1e08f811b08a20e541c186610cd60ffc1f895a52bca02f4a48828706e654bc1bc86a1004a0fe62aa8c8686e7046c0c3830107b90d2e3c186810032046c228849109560d2c9608de8869754bc04383b5095609bc1a4866b2d0a066c16e84151e6601721a4c80b05de063c212426f87ae099200cc11b00320d24716827b04dd0d2600c8e2d06924c8c130c175082a0ee402e40498aaa19ac13085c52afe163a012c45d0c0a1f7c0c981df004a444a00cc4ab0f0638b4340880b009200641ca89f3043500661b9842d08e6047c255811b00323ab48ee804509e10066216897d009200643c18e2d0d02202c239811d023e12ac08d845101520af438f802d06963a9c24584f1113a0b341fc821a86970ffc1a5847e89e310b44be87831c5a1a04405850f0eb213d2024c7831c5a1a04405811b030e10b4239811f095602f405b8f49061e012c287804909e225f427ac9bf13061242278cdeb027e41dc25b907480934c7c02444e3a0f204fc90e44d396722cec4138b14885b11cc08f84ab0f0638b4269842d2b624c7c3d844d389a64b1424844d38236061cafd8fad2a5e1242239c4512902118c2398a5104f511ce34384ab023611cc52896e505de0e540c787f5084b0d8c2558603091e1094926447382361144a40826c88c71e0c24844438b9e2d9a216c6192ce2406425c9208883f185455c436789ea0d9c06a41b58a36122a0d6c0810ad9046e08d814d088657ac20f85e308e61fd40c784511c4e06d40d680b1012506b606a9013035a180c15f842c888702fc20f442d89a610962718414883f57ac07341b7879e06da20cc4f1081b15ec06a43e9881a03521f2c5b30c1216c21b9d181230612dc8c343658a42) (ReplayFast.packedGroup 6 0x50a408340cd801208d202cc3230552009e08786a7021e0994013825900b1009e199836d065a001c94c830b0436094c166867f085e1d5c0a84007825a001c2fe85f500820b7400385fd025a08b402e80070bfa17ec09685f5004e09fc35685d1021e0ccc1b682650316394c32a8058804f001c2fe81090d52009c00385fd0bea04b417784db07ae14a2013c12d000e17d402080090bfa08b42fd8109020217440668e53004e0f9c32583c0819b1e0c0cb8680800f001c06680be832f0edc3ff812d045a0b74129818b00ba08d40ba8223093e0cf40dc40cd819a09bc003410186da0cc412940cd800e02fc2f9800707ae0f341f98a390af501060208466814f40bc248903a813b48dc92484b1208d001e066810100aa17cc2fc8007013a04b413f8fdf03ca01240e687f5000610b42cf409d819a040402a85f30bf2027400380a7072a069a054d1af0996464a053c40d2aee0b14054813b026a15ac053850711a502a680380a92001033602a85f30bf2027400383cf019a087208fd03909224112066c055000e0274080811f00120334096869a819b1c7c1e785f30bf207fc149830b03760b04abb8197050a00b433f80cd018e4bb20cbc12d009e065a08fc719079e04b42f980650012047c0a981ff0c4e0a4c0fe949705820844471897881a7034c0fb4153825a57ec7d28fde823f1c7c38c8353025a28140a9827305320bfa080c09d000e040408f83cf05265a3416786f30de2596208fc0550be6047a10ec2c7059227f421240a9896a400a053d099097a427a04ec0a704ca17cc05480a7025a09942f98065013a001c00495fb1fbe457c9e084270afa0dec09340a9879215f2053c26500ca17cc2fc85d118da029c096827f193a18ac5dc40a7833a320419985532c2e32b204ec265025a17cc13f85f9000e002404e830f159e15f4053834107923e0c0548c03094e01246484197ab4204ba054c34107923e0c096880508560a8c2058fc71cd5029eb3f87df27de3bcc40987b2813b17e404e87df2c2e065c166952c813b0be42f985f9014e300c04e820303fa100c0a9857c814f029c2be409d8be615f40a9874f100e1fc2003c12d040e08041058007013a17e42f9822f080602a410e93fd18064fbc11c842704921a0c1fd823c849318fc0cb8759227a49ec3c0423da55215f211cc12d159e15f4a4b874e843b04b41bf82112c0e5c2c11c83ed084e087211cd6250af908be04e85f9000e002409680a90fbe067411792b1214908be09c91b481530274003812d0152065cb0b8ace8153027403285f3000e002409680a92d8203269589350815304b42178683089a15f204ec00704c90166004810f066608f2003c00700ab04b41364007840201542f980650bf202a404e820b040e002411c81cd000d012626884f6800f4d4402487590a8e16943ef8059283a001a02cc759034e292c2d3936f0d2a1a5c3c0858080930344096827f01fa03240248979158a2ef417e8251088a197c6668639045e21e494782491cea0164413859c8473015408085f304160804a0e811e80ab015400482010be65a6408f8239294a149202ac0090402082c04e85f90be65a64096812327560b4c0ff8054800f1fd4001855d000e11648c641ff8472149413c89ea836f1efc3f840558092585c34e87df00aa001e0038514830b4cc42a64055a6fe46d2004c12d00aa061494e81b703fe17f42f980092706069a128c251065a0c9c65e4251998e0c8c67f41b783fe06dc0c2929d0cd201542f98ee70896069a0ffc797030906de0c280bf036e4a7402a81a6836f17cc96b41a78fea22ec00183270ab904062b881011a05065e09682f109e1061602a818502121ab20c2c6a900ab06dc02a817186da0cc4199855a80ab1144b3b825100aa377c94e81b7023f1fd4001855d066619ca02ac17104a202a42289677253a19a408f81b707860ec496092f307ae592c1f887f503fe000c16583ad00aa17e43ef81ab0d5e065c1988cd90f920b7a02ac7f500060f0c10a80550ce60614a588331034e1e2466c82df0446330a1d8c4512cee4a74024425188a259dc94e82510af90c3e6298331065a31fa02ac4c700aa0ec2128c669075a1144b3b8669036e0944394830f258a015c7738366861f314c1988cac836f114409681b7253a59dc187858f017e57fc51c85a18af60bba2c7c30f036e1144b3b929d0afb04b413f87f50af7000c2bbc70918ed0c3e0db84512cee05c494e95e9061e012216fc8c31bb90126096827f0fea000c2ae832d009106e616f872e836f06e40db82648ad7418c25e90668ac3014420c43c3825a09fcaf483c28ab70aa408745598e422d9a21cc4390929155e333868a8aab1df449384d688734df421c454d93fa0eba2a2c06b0722522a2a0c011091513ee105820109f514fe9f48d63029914d617380028a67462c80581e1225d14be3f78b9e8a4f3ff48c281e3224114762ac85770fbe43e21c9c76b2d4e0e4a28dc1d10ed64ee4679450994262dfca6692ec89f3022420744f781ee467a00bc5f3002d13d65cf8beb1b1a35346e481631ccd131e26391a3237212b48cb44c789ea12e4263919089eb4684257919480af015c13244f198fe2b541958c5689df195c69e44ab86020f6a047c4ab011d135e255870e888312ac2204439895610e223cc4ab08f111f6255847c892f)) (q (ReplayFast.packedGroup 6 0xb4c14842cf8bfa17c45cd85fd059e0b4e3aa85c116fe13943d942cf8b3602dc00c42c180fa1062154c507035d0a960a782a38a0e0a3a150c561029d0a768ed847c85330244001428d8c7e538213cc28d282a1252139c20b29a909be39481ff0e45099e282857884bb0184acf89c884b300d4047425584aa0964927849124b9096626184af2485095691d9227096a48c210dc21b2325062e0c5904284a3132425d9190849302fc0c0423d84021dacaa242398dda1ed42a2422f806a5b3c439418b831648ca111c7892365086e80184b1233d084e1ea815484233ffc25b9190840b131480441cd8f3e07320ffc71f018a1b24366863f282507ee2c486af223507360e68491096e40aa0e6d227098a40da0e3c7a721dd07060e096371b0d0706b2a81b9863e37320d7c7b1014210620d3c0b126cd067603d82c0832f0fc41f68f1d0636537c44a40f58a46147c84c40a981ea02a47ff84c3200d02a624780a8831b43bc879848f1fd1062e25884c5248902a68cb84c50151062632180e882fb12a49e183aa82e305f407885b482a757f4a7f9013257d043e0879247208a12c491a4151a012466425891a4823f4c6c1bf8c030e4d043e0879229096e40b2087c4c5023d03e61e3837e81d703e433480eb089e071c94e82550c02070424441098aee3292080c4bd200503e6334844f290209540e0838881eb02a480140db85ca2f5206bcf5d06aa2f5205cc0b901ae465c24891a281af130c25a9190819f03dc25f83e48173467c8c984af235d02de05b96e5019e02e45d240cf882a38b45a940b9882a06645a28b9b0c762e445d380cf251258ec05c40cf819e02fc5c88ba701ae2ae41ef871b088e221ca43887b2ce62dba06bd41b1079033e5c88ba7082a033c5b3941b01732de41338b86816f105406b9383173e036c07a8ab9016e02e207acb9f017e036433e81290d6e1e9c3d1925f0482053c0798b6e81b710545cf80db01b20c945bc40db85b2036c5cf40e39122053206bcb9f01ae074422392f32b4d036e05c8ab881af10ec716817e81730cc45b740b7921202dcb058018816f049c1028129174e14bc851407387da51ca032c2db0e5d01160a0879f071900e6373851f0f2a10e200cc851171500262a98c80800b32041968c5306660be41108005025a00241a092a900720064657882701b5002603282f901ea0ccc004804500e62edc6a683bd016e32bc3208039085e0cecadc94ce816f202c0c64073ac2e0a74659400985f200240848b5b16d60cb45ab8401104e2da2032c009081e04b411682a1008a158c17c8009000a0e1c12e833306da038c1d183e309d9006622783f5100e0062022cc81065a314c022807300ca585c6594073808a0be415083a504ba0f9c166833305ee0db2022c29d1901006605b88ee800b01cc00c8493000a12ac84a81392305001600c84ab00e600140c48100800b01cc00c8493054204b415280051f6212ac13a4005892604b400980112b4200141ec9506803301cc09680450032035c7a680b881af01cc1f0804500e204b400c827f00e6110c07c40198b2a0062022c0190b2a01cc1f08045025a09fc039844301ad04263fd8b648203110c022918281f31fd42bb90c70272487206bc7f50aee487205cc07308860f84096827f0fea15dc27140ab869e443a039c57d003216540134045abf601147ef8007042501160a084431ff9006603280731fbe035c03e812d01562b3c05c804507c209d406380190245035e02283e100e602e406440ab817201cc02280d707b21d647ef80c900fa02aa06bc0731fbe02e402283e101ae44f4ad880c881af02e4039804507c2236c39386f5019346048c184b71ff902e6022844280e704b402280bc80cb32b41998c8080b3021c7ef404580b20114004812d01910166afd8045825a01cc00495a100e604b40038045042601cc004812d000e01149d5807d024e016403293c1059a0d9c03c872907b61d640d74045808a3ab2039c02700b201940038009025a3f7c02b80452d8202e403980d72c2e03e40818c79192a209c64940f997ee30044138bfe80e701cc03a80f921a242f4862908d09a2040207cc07701f201cc03a812d0212422c86584ad0b46432413f855708c5042625984d1211242ec8608101871631c207cc0f90202434c25990ce8203121425c90ca81f3434486684b521ad035e07c833301ad03e663c810317ed035e647810317f50166af4805901ae009c07c8059001204b405f83d300ae0ab409381532c2e04049eb85a082031f7c082868481f301640138009025a03e405f83d300ae0ab409381532c2e1fd435893d7277e067434240f980b2035e0968374819b257c2454059817e582c013844925e64b040038059019a03e430b86a1287e040433380d682034bcc96086a1287e000c1eb812d0aee0bba07cc63d29e6164a066c05907ae015c22492f325821f7c0668007001204b4806868502763bbc9d5906a80b30f5c02b805908924bcc960812d03f6040407c87df201a1a1409d93f920d503e60fd8027000e04b407c4101804e1124003812d019a03e622492f32be24f5c1f882ef0fea03e413e40cd87ae4bcc960819c80b3009c09682ac804f05c413280270212094c0138059038a11241eb95a905ba1e0c0808681019a38f443c928f093e39741b1410180b2033401381c504ca) (q (ReplayFast.packedGroup 6 0x61c328828b0a7e02ec6e68dc9067e336c19088031a4102ee41380b908a6063c0e280f7233e11648c89181098a400415f80bb07c6449447a81a318810a2e0e285d1085a30ac47a8d1b086e2e446d68d4317ba068c0b183bd1c09091e0e880bf01b20f2c44880bb0299071e0e3901303b207343b581d1048e467c07b8db506921e8ca5891ae848f063c2e883850336076409687a7048e0a2c8d1848f20024fc4a0d8d8c851709bc37b94b10dba45d48d3830328ea0a2a123c4b701ee30a46db8d7d2b8e091a0e3c18f0676114c0cf81870ca2404c0ec81cd0ed6066c2e8818111ea346c9e6833d038e179441581631aa50cf62298beb1a9a08fc0b18e070b1643b219dc453080907360ca818f030e067c300418ba38246c425a91a482a307340c5878902a10ce629f8418865314fc05c431fa492498c257923686371abc2c4910e862b1dac9b141e5961607940a6430f87ae015a055c351015500fe01f9336861711048ed932686031b3415642ff899e1344599422d826a08b2146c32918920c9462b4021851a0082075c0eb00410bf6975802085e7396c010417182e200820c4c18900410b3e167802085230a440104017802e0082176c5090041020e041802085cb262401042dd96fe008216cc54b0041036606c8020859b58cc01042c58b560082156c37900410aae2e0802085531a8c010427d85da0082023c047004109962ca802084c31f8c010425f9c6200820b0c1610041094e716802084a3325c010424594a20082121c981004108d6b588020845b19e401042279422008210fd617004107be9eb802083db4ebc01041dfa79200820ead2ed0041073e3338020839717ac01041c58bf200820e1c5f7004106f62f98020835717c4010419f8c7a00820ccc5fd004106563348020831f19f401041878cf600820bfc675004105d6321802082af190401041358c7e0082099cb9f021f008408780d90fe504a63cc91ae8243178408dc0a10299045e99388d104b1044e010863f0de21192087c6b70f0604a43d391b28217042c08790470986413a087c4cb098a498a085d23d205e123c91b4107896a12f482340e79bba1fa46ba40e595e2008203bc0770ad9037e27983e881bb0b34b0792b6818b0ce4010409fa786106202ec14f01e63a02010c0210189009eb6e814c8043009c0108f7f04c90156a668e810f6500860738055046a05d401387830d02017401082dd01be027c20a40c196ba0b1204fd5e904c9008601380212c6e061a03fc8ff0f5d01963d9814d0552053a02cd6830097012c32940558042061c0738027022e0994179825f121a070c089866e804f14ac010c05500b2525401082dd02161e0c07386810c761ffc1808027082a1a94130810702ea094c1ab843f067a019202cc02704ca105402a941b00421a9416e810b0f061a04083823505ca05d2010c30100aa54bc03f81cf025a049c0208021038a120c04f80591b6603743ef8563149a192420a82612a0a3d14060815f0b0e163484a8461057e0acc0f7909d212e424484f9093033e18ba06ec07f004e1054085878300aa00840e2809f0d0254bc0e7812d024e0d6c852805d101e090c0ba40c183b209841ef9094813f1cd402a407f8812015202cc22700a9010609a82652a8e04d4a97812d00b201040a081d1094a1fd40c7915280b304b409a822d00b204d403f8a4d0bda0b6203fc07f026a021c01081df0fbe1a1203fc135004e108c46681350602421c096952f00fe4dd40ca407fa10e016409a8087004217b409985870b0a01f40de810e80b304d4043812d084654bc03f8059018207640729441079604840ea817f0396027c18080dd2ac5039609a8264818301fc09a8087025a046caa3840e80ff04d40438021025a108ca979285210e23340cc80c10ace4c1403f808101ca055c0f68c0507be06acb32858d058a042c390825083db04b421180c1250a0664843952f01ca055c982808100fe233409a808703da0aac27c41ed810e597a072c1350601030609a812d045a066484392e3026a008407281ab0fbe03040f6849d05b107b6abf85ca8357021c0d581bd83be4a9416c4199804e04d60968643026a09140cc4135811216540de808903b24b84af7804d010e0084096952f05de02fc3fa81350bee000c2bb83d1032a4dd47ef413583b2074409687f500060b9c09a80c7024601f413e4135826a42120dece63078a02240ec80872bde4b84096952f01ca3f7c091846f00fa0ce20bfc0870a4e07840f6411b80820f34a2a4021901604b4010856902fd008696896350a0254bc096842308be11240938447086602fc16b864f1032594c36882ad033219f43aa8129076a057c096821f0ba2161c8ec8369285e4d64328866708ce3f7c12080210046381428940218236008429c915a823719cc173811a82af4b8c84388cd01ca055c9da802d037a0102033c067283d0be61878aed0a7a2cca17bc729079e07fc17b408d8e4e34f404642f785e2023439142f18e5207fc96542e58cca183a16dc78d0dbe1104a8a84d685331fd414c42d981121052121c33d0772090a169c4bf1ccd09b633181a11eca4d22115c2cd0a5a0c52073c64d04da193407341f18bae18e40b285510cba068c222846d2dd632dc642888711121f9c43d88fb10ee211c115857303e216b4361803d096211f442087ca8523) (ReplayFast.packedGroup 6 0x1e640f69165236a088c8d780352daa0284030806322e9083e0a6814f0332081409981610356070c0968171041e08543cf9165044600d40508063233d085635796530b11083e10986af067e083a109c14d025a1e7c8b28223006a02840319108841f29d466f4035806a21cc449825883eb0aac16e41ed83ce460a0f4d61d13e9017609684df00b905860f6806b03d2053c0b0820503ea06020b0c20503d206ac0e1819902c2175406c80e2840b0aac3d984e505b907ee07989f483eb01ac0f682270332594c0e1833f052202cc87a41ed8332070c0f481dc80d7066403540b381661624197816883d3066409680b109d6139c0f48227067e0f8c33b938f242e483490f91d70f4a0c2a0f4c1c309d6139c0f684e10fbe07a40fd925d0f4e07d20fdc7df03d21e8c0fac7b30d5d07b60a2850e83d3499c929927308f6436a0eec14f02e303c40c94161844e1f7c0b0952f087607ea098c063007101ae167813280bb46940af803b026207a402e81dd00d605c20eec199041d01768d281e902be017401d87210576077416c813283d3057c0f481ed09360aec02e41ed807601740b882bb033208520f4c131109a4da43be815f00d604d401d814f029a09940708171033208540f6816f268202643fa82fb2392514c57d91fe82e31564099406b909e4b9c01d806b09ca4664993916a8263018c019808f007501ae0af81e8807700ec80484b7236100ee01d91a4804b0bd40128aec807700ec10291b0807700ec0988213233207d498592011e0608640dc8cf7157e45548e4839100d6227c451932510e205c42cd81cf0b6e072ca2f94572aee445483e91ed12fe00c4359869504e24c541a6846e82e3086455f91c92616480467b915500d6229442a925d02e2358c2c290d9222a04dc6234219a4da130492e41f583ea4662098cfbd1eea1b340984213807640ac82681f5826a1b34b71931f039e004424581cb02fd00ee0fa902b0076412c24290408077084c0e5957720221aec2dd8ff50b7247242db81cf0b36383c78194571fb64c2c01d901700d6227c9928271069a08e482994210625084e4fe90172082358c7f28cf7157e53fc7fa91c920a20e4418385231abe054c68a41f5891e46c20b8c4a302e212820dcc1bd038a08d425181718d2a1502083d10d096a4442053c1072076123c924409d831e05c40e381bd0a7e06e40fa826f05e21ca434a80ad0cda053c0278181067e4ccc1428fbf06ee08340b78673013a029c26284b7245506e603f804b037107d60c781c7039b06f419441c780fe071c0c7417180fe063c0b881c785ca18020b8c17100fe063c0de820b0a7e071c20c82a10373587c0dc848a838f063c0de8729042636320b8c07f031e05d416681710c0106e615582dd0dae067e179818081ab1a54137807f12be063c27e84190dae04d417982cd0302180420c86d700fe067c34a8699031e03541fe958d0d5e19cc92b810724ed067eabb86cf0831052e0dc8d8681af10b46bf407580ea126206ac1bd0fe1033e985822a81771bd4137407f831e07140e181ef0176033c97984470fea23d419f81cd048e02dc06c853f01aa0efc03f912501ee42046dd40d5873e348461b8dcf19b635246b3888704321caa067c0bb017e0ed40f7818f038a02dc06c81c3039a174406781c1186e0e7c6d68dcd17ca221c43d895106be03446a4814f2512021c1368d66819f07bc0c781c5038607340678c2b019e07bc0c781c5017602dc0cf81870ca2068c6dd8db9088a03543fa8d5f0fd201fa06ad289088e350c97a854317b901fe0f7818f038a070c0e680bb048e14fc8a781ef031e07140e181cd0176091c8a984b7092212d40f7818f038a070c0e680bb048e036405f9159229a3fdc03f8240819f07bc0c781c50386073405d82470a7e03dc06780b703464492067c18f038603dc0f781c5039a02ec12380b70a7e310c06787f5077e306c3f4914e819f02ec0c781c303de07140e680bf07962ff205dc1ef031e070c05d80cf03e902ee0f7818f038602ec0e281cd033e061c181813301aa071c6c68c1f1afe133c67d40d583de063c0e180bb1b0d033e0f7818f038602ec6c38273031e035c2c1847503de070c05d8d8f038a073429f85d1025a068c6bf818101ee46a48928783101a4694283814f0296021c07f889118b20bec19b888b111222bc47488471256035437080ce84e7063c0f781c3017607145c540d7831e07bc0e180bb1b1e07145c5818f03de070c05d8d8703de063c0e180bb1afe063c0e181ef0a7e03dc8cf818f038603dc0d182ab03aa034416e8739033e0ba40c3861b03de07140e6853f224a464406b84c50f864004565859683eb02ec0c781c5039a307a03fc04b031e0afc139946d00361a7c47c850700fd02ee0cf8187031e07140fa8827017604cc1818ba4817707d4413882b08a6067c0c38651031e07140e6853f05560a2c05d85850b060cec19e8dcd05be03dc1748459230243b45f681631aa20f1c36a433d831e160c0e2819f0ba223d468d88150eaa08fc27a433b987a022c62041f5833e061c328818f038a073415581f486071d54436808a83eb07145d3819f0ba236ec6e78c4301ee068cb598459110e222422b887b10ee211c0fa85ad05d2021c303881d17dd02ee0c781c50556209c05d81331a662e9205dc8271056063c0e281cd033e)))) (q (q (ReplayFast.packedGroup 6 0x82c10082072302048c876838f007d012e0c780b9026a08b40e280510916195c001877f0a0e012c0d985a90246080c10081fd00ca041c0c691af236a074c801404b831e071402581b4823f035c26884d28203041c08040e1800e0a6201dc03b0435028e3fa86f90fe21efc1d44097840e2a8c0cc81bd0a7e028c05680970402082c00b81c5028a038409e8171153e57cc27d86230abe0fb4176819711c23da41bf811f0fea0cd4084831e82e302b40de81bf190105be168827682db06640de81b92dc602a20b0c0d305f905760ba82cc820f041c25b848f234505462f080a88203467c08091ae825314e46b281a1186902ce3d380b2815702ac88040b38f3a02ca091d125225612d4893411d88960742087c0f701124002032c065021e48442479212821f12f425b9214804356849d581232c3e0082077c0950c01029e0539263209e12dc92840c98886032206ac051091603bc06a410b89fe073c0a680e500f2099a06ac50700a206d406a40ef8b765aa434a808c814b119c5f3409580fe07140e18095038a070c03f80bd014a3ffc0e581c3200600ec26196e3200d025604a8b66814b02940e181cb038a01fc07780bd090e043c39386f102161eba087c0a50386072c0e2807f01de02f43d9810b8a0e57ec56f4107a00e12d480040ef816e02f456f808920061344066c4cd1b6902962c181c5038601fc05e86d511ea16bc04583e30cee09d4312409581122b7a032d01d203612d480f40598e5202e201dc0cd0421005e0cc81bd038a029403280170076016405f8095015a11dc00188ab0ab902560cc81bd01de00ee00b8065038a06f40cc803b040e02b405180952aee1dfc131936f15460dfc3fb8155154602fc0b6855d020e446204ac199039900ee0cc81bd067206640de81c500ca005c01d821d0096587c04a8cac807708740a681d9025a1fd402795770096587c3d6803b2b62570408480a723e24054117904e809f1fd4084810a802f01940e28199002e013c05682c92aee043a027c01700ca07140de8199009e04a4046c04b0915013e00b804f00ca06f40cc808d029e053432b83390da605bcb1587ac811b1a5c34a8017009e01940cc81bd060a02e436987ad0f02195c10b401780ca02fc05281c5037a066402c811d040e0804056808d0d964c6c367815102ba005c8e884ef03e505762b2910723be483c1a78c6682a3055c520411d833206f4077c1e5038a01640528210809f01940cc80ef0e520bdc0ff80ad037606c4336814f029a013c48340ef80ca04747f984470c6a0fbc0a880ef012e080405687d682a33fcc0e281bd0332012c245865703e608040b7814e823b01940e2819902a255dc025877f2c3e01d40a7814d012a03c4070816f023a0834b4f95d902e501d60e281990096587c3bf9577037a081c551837f02aa01d46c6415180ca06f40cc812981de08040c280b881df06f40cc814f029a10644fe807d094e1bfc0b783ae81db21947df40658416053c0e2819901da01941eb83d301de141c03a81b51959019603281990416053c28380a5037a04a40f282108253082c087c199037a0ce2032c20b029e03b41048aa3038a06f40cc80ef2d0602540878065023b06f41b8410f837a0f541e485c281df082c0cc80a5037a14fc10840a5837a066424884c50a7e02941059000814b11d4052850f01c2169cb808199037a14fc2628491200206f41038201015a060c0ae95f307de0fdc0aa845b190102960cc81bd0a7e02940cc80cd898a124480040a5833206f4056853f014a130c2488729234502961038aa3033206f429f80a3015a080410584c309221d543a88759017e58fc8d181c5037a066404685191a7a047c0df85bf0aba495a04ac79b007501d60508075012a13f40a695b10832028404a84fd0f06012c0664095814201d43c194b104de1bd402c815080eb1e0c0508075014a03bc08785ff05e209bc394811d056e485c8e4967f015a45948fd92670c02166c04a40ef814a01d405080ef021f0954a7584fc81df01d43c180a10bfe0bc4a58826f0e52047415b91c92cfe02b4300859b0f2a0b8493c91f3012a4812059c7a324b9029623184fd014201d4a75818a80eb1e643cf807508c646ba03ac79f014201d43ef81290f0617fc17894b10e52047415b854f015a1e7c30091650b361e2490c9269012a47f203ac7830142089c19f8161037a043c07780a502e217fc03a82f1296209bcb3f881714d60fbc1f68193075607e43c480b3220905c63cc879f235d03be3c1872901dd05863c180a10c02025c056872909fa544405c40ef87c619dc3cc879f2429028603084e703e901860308205195a05843cf8061040a058411190af025101860a781c3033205c40b0820500c202840cc813303862a8c2c48fe881431e7c80140618332081409981610386018433881dd0142139415d965700560cfc077879f03d902860cc81c300c219c40ee814d040a2a8c05081e9083102860cc813302c206ac0e184d900fa028427e81ed067e172414241ed8b121f7c18d86af008a441a030c20f029e01840cc81c302e101860a780d10332081409981610356070c03082131a9a2a8c0f68227067e2fac6e0823f0c72105c66f823105c60d720f6c19902662a8c0e1812d0fbe0c6c8b7838d006a441c03184d9221501860308aa30b1101860a6812d0f3e) (q (ReplayFast.packedGroup 6 0x459434482710d8e1b1493084e52469026e4138d7480d302340e3800d816201a400687a319590036034818f035603a40a280b109d61ecca66800b0d761ec43c184e7013604b414886d501b2505c00686dd09ae24a4493892b25ce1df4463932708824324a5e91f481d303a40c74069831e01a4074c4e7012d01a60c784eb00d21e9c8d74069828a063c275909f031e13ac8d78145031e01ac07481ab09d602c409680f701b2091407e80690a42007c21c8dab18521b7437786eb03460a9c9019467228903f60c784e10556139c27580b1244a03f4a6682dc81fb04b418591e281ef063c270806b01d2070c275809b016217440468057010e0f8c0c480f70a42468a07bc01f1b4e2f6c39f8d7c81d3063c275808d00ae461a05bd4c7034a125a03ac2e5011a042a038c04f016d019602696bf01f9017e03882c080af01fc1da80bf05ca015c07180e902a21ec402f81a7016211cc03a80650dfa058407b405f876a02fc07181510f62017c10f84430cee0d04b2a816108561be437e83450a360eba074c05705ca038c1da80bf0daa02c43908473013e01d6a2885070ec5015e1da824902660b941da880b02ae0cfc0b180e3016205b40fb87c301d2090c1da80bf025a0524202805700ea11540b7857f1bb607c46e0416f905617940ad8dc481d3474c0748b1b033a05320b6c2e5076a055c4058133017e05b46c18d871b22090c0a481f12caa2f520b6c3b5017e08fc1de882b1aa5058e1da80bf02bb016465640759b222f546c18ccb02ba106c7c580ff2789015e02b8075077606846c88bd51b061eec995407580ea35c20aecd9117aa360c6c68ccb08e221e4947932b033650741928d0282b70a5c2ba408181024ee20aac583292e34c437f80b882a31c8438b81610ced048e21e8d02800f001c0a58fb700310336003860100fe048c31282ff0199048e003860100fe09fc0a581490c4a068c0448123047a400a0a5c007106905261438c3c823b1fd429a410d862253d2085c07f01c5041e6e08beb1a0e363207cc53b1abd03be12b8b9e81c302540c740af873604741f040ad800e03ba04ed5fd157e03e2046c18f000f02740cc80170e5207fc0468203000e071405780ac817704bc59282ff03ad02beabb866c815b005c0cc80070175029e67b8100811b005c0e28199000e027439481ff011a0bdc070408d811a02ea04ec199014e001e100800680eb35dc4158d5480b332044158cb4800f001c02c81950e1901660c781c5009e08b403a8007002e01649fe810d033d016609a818f0bc2066415580170a1a4b4c02c80b902261b0202cc18f0bc2066400b805880eb08b40278017031e02bc056820b0e5201d41944007800e005c027818f041602b40578075055609f4146809c81c308b40704007831e013c00b80070c49032e61b80cb188502ee01d80bb0151029e0b68100809f063c0cc822d002e02fc1eb83cd061e1ca451c8109009e06e405340478382119a00fc0171722007c6bf810717ba421c0ae8047017e108c0c7845f02be36b461583b50ba210ccae14107802e2e44083807f164a042c0a4888702be058c43d8d4311ea36e471e895119aa034411294890eb208ec12f8eff1609052600f8d7f0216221c43d8f772dca36e2085c10703de36b41298c2b002e2e442368dba820f042c0838da88217007c6bf841d083636e414a8cd4820f007c6bf80bf076a063c2e882531856005c5c895990342357c1e58c90803f36ec00b8b91104e36e410f8cd50822041c02f8c2b0cca042c6d481ef11ea007c6d68d4317ba068cb5983bd02c6381c44382d30ba221ec11482608217209c6dc810700be30ac10f8cd5002e2e44b2a8bdd1f2221e494787431abe324418e83211a29041e4138db9043e33541968b2481f3073c0bf40e38c02063a06ac0e30332071406a40e381c606ac0e59691020d038e283810b01c60744a1884e50c0202542c180f8820f06ac0e5810681c7042c0e880e3247e0252071c0e30c01042e0288221032a0534063807902f609a454f810b0295038e0e180e30291052e0ad945682931ecc0598cac82170fd4085412580fe053c0ec876b024a106407180f3050104960ec81d10ed603cc14093c301d70f1c16340e3820e06ac0508051026a03c427f934d01d607441e382c70526038a075c19501d60d0c0a6824d13560fd4092810b928a0e02083c6010b76042c20c40f78a0602840fd828e8157068c5664065835e052202bc4d51995012e04192fb01020eca01fc3610325005e1548017031d00968098366802f00fc11681c5004a005cb33814f00ae081c05f8843009655dc9fe916506fe02ac0aa8d3a8097012c05c8025038a05bc01f80252cce005c116814f00ae019469e8201017e012c28b814a80cb1b242874025845a019414c8065045a56340e28b2d009600fc04b9577164a03dc012875509a5025e15581d480cb094c02581c5007e0aac0ea8065021a04d42884065825a04bc08095a12d05012e11696e3009500fe0c78107041602fc03281c5007e5a44274816f012d041e0c781c5007e5a440834065831e071401f969100ca00ec0c7820b017e0714032822d04fe04d40c382d101ae012426941078076019601f822d2dc500fe01f818f009708b40dc8150807f063c0e2822d03b202e4028877f091655dc32b8003009646a48cf9163020e) (ReplayFast.packedGroup 6 0xa92015c00f00ea04b4013900b1ffe1ae416d4027803a00bc9e1831900ea13840a282c4803b01d4006801c8047007c647401d801e000403a812d029a053c801801d00fa016c800803920162784283805e803b094c0a68857029d003e03a8265005a00ac043814d0002094c03a808d1ca2009c01a811913c2003c00f818f00fe01ac02985c70039003e0168087029a00d408c800f005639448a18023005a021c0a68e51000200d408c89e1029e00f4283805d006e01d40e1808d0266003c0158253234e0d2c897917b003a00c40d2804680470234099802704a601d40968022807b02340998001005a021c0a6803502322784007802b1ca2450c013825300ea04b42ef8023804600e48924035805a021c0a68e510002003c015814f00ea00d401f803d029a094c0a780c70256016403a81c3089a1b24046831707fe0ecc37994790fe203c409e878b0d1d00fe043814f0002003c016802700ea04b43c187210f525334283805d006e0c2c8b6825d22b900d60008087029a00b4129814f018e04ac06c8e51004e00ac03a808d025a00fc0358507006a011439087a9088601742999181006e184a022c02d010e053472880270056044c1b987950a6500d6043814d04a6053c063812b01b201d4000802d007e01ac0e185d1010e05341298e51004e02341ee83e103121c843d38034807f021c022814e805b021c0a780010546003c0158087029e0534063800104a601d40d5850700be106409592fd005a11341d983ff080d00b6043814d029e00042838075035610640908845035e0dca007c087029e000403a800f005a06ac283809e805b053c03a8367051e1a449e186d30559003e0c7808d001e04cc00086c9010e053c0a680c704a604340158075025a141c26f8b13004e017429980370c2644940f09180801f1bdc00086c906a6021c0a7883b029a031c12994f5061a0c24086807b00561ce40078075011a04b43c1801f031e01fc035850709be009c02e8053009a00b40ac8233007e14cc185851f22c5014e043834b0a3e0faa015c087029e0534063800104a601d4046812d00a606ac0e88055021a0e749e1802b00ae4604098918a80ab0234043814d04a601d400080530356053c063809903a218d403581c30ba203c402c8061108a1ec402a8cac80c300040438053029e02340a6825300ea06ac063809903a218d403087550e421b52030c00100a601d426f80270d92053c280808d029a094c0d580c7013207442268059062e0b541f880f10a0e09f431a806b038617440cd87611f7e34c4a7d83b50f4e041a02cc14f0a0e01d40d5812108321ea4089405380ea09940a6814f00f2011603a803d8a0e59f2000c18f008a018400080b300ea04b40298059200e139c270919723461afc22088f325ce11f401e9067028a427c290801f1b69018603a802709c2400a02cc001016601d4096844111ee24bcb644053800202cc0228075025a46c480491c109ce13848cc91a508fe11ec83481452141011603a8087008a136401387a700ea021c0d5805306e600043d94053800205340a780c704a60164086807501421ecc0294059829e01d4035800104a6011403084d9029a031c05081ab09fa1eb402c94f500c60a4c656406380ea06ac1b94059804e094c03a812d1fe2014c0949125007244ba029c0eb195901160a6814f018e000403a80a10356094c20c805f0242014c97e812b09fa000c12d8672800301d409684eb09be139401380590002017402291c70262469202ec02700ea04b48c88131233500060138075025a40248008fff20161e1c01c86bf0a3e0df4000829c80b301d4275814d029e031c26f802709ca01ac129812d021a016480490011ffe3fec35f879f08820c2c47988f11ff24b9c3be847d08f2059c7f4817b2ad23fbc48a8ffc80b301d4275814d029e031c129810d09be009c272806b035602340968059008a46448b980630f3e1104478877d016e50d49fb912280b301d4275814f029a139426f806b025a46648bc91a500ba00dc03790f5011e05ec42680b7225900d6498803480ab094c16380c1076a0f1c01ac129020d00ce377806f04f100be1328074804f01d40069003031e094c019802b005e467c64f8027006a015402c403180c601d4096803080b302341f1807500b21b54656871702c1015603a84e50356018c046812d05764594b66808f109a1df402a81d1070a50d48bb405580ea04b408b914a806b01d40d58087224e053406c808d1121009e019802b010e0ad401a80d9004d00d6017802b00664d04765808700ea139415e82b5233e018c046812d07c60f841cc805522ca00d402c86d5195a034c8a8405588ba093c02a4033806600bc043841904a6021c0a7912700c301d428380610356035436d8124806701d4035818e805701d4046802b026600cc015808701ee0d9a015c02f224e021c0a6814f02f600aa017c02f01d207848c140e981ee02340998075010e0d9c019c721011a2d9a018d59f286900be04380e9005e5b34018803301fa0d9c15d95692a1203cc82d40fd810e01d40e1808d21de0dac0ee40f780d601d2074c08700ea03a4035808d00ea04cc2ac836681d3078c8d6808701d2053a05bd3690efa1bbc05b40e983b6467c877807500c604b4047884f264a03a405085070a06464c08b916481d301d41a6836f06d6))) (q (ReplayFast.packedGroup 6 0x3fc00a8009000e09fc994888d12ce00645cf85390ce624c48a440198012005422281cf10561dec6bf87650505005e00081cf000e1fd40ca8435024e0064226860b002e0c5a00cc001000e073c3fa8195024e10d400b800b0526057200bc001032a049c0e787f5089a0c4405140159b22000400c8ba7000e002400b81cf04fe5acc00a83bd1aa6221c43d801b19ce00041968b3a8037001410f860d1bba057c7bb80fb17dd00560008b3b002a0c9c6964019800200245d381cf04fe068c003819503a236446788d76802f000459d8d910666376a004c1950012310a00ac001089a073c0ca800500160a4c3ba800f0cae028ca4b876b086a19fc039824b062a2b2c00896250585003e0008005052611340e781952cb60eac21a8a088017000400281cf032a59bc1d384350c1500260ca8c1f001206544158c3d181206540f540098002065460f8b53000e073c13f8bab105630f40008195039e032c6158acd031e00240e1808909a2012480190130309002620981951862056c3e1808b03d5001e00081cf04fe06541da80070012002c0c785d1001e00546188551002e2eac60f82b1082611d465d8149010e00440d78fde802f00540c7800b032a0b3c23540158002063c2e88009000e0ed40e7827f002a2e9c0d18d9117de341c6e240158002003c0c7800b0012001c0e7827f088a0abc2e883b5002a570c06d882b104e0cb40778023000a087c66283c702d10056167814a801f00040c785d10012001c1da81cf04fe003c00081951599003e0008ab90346003a004c0090017073c00380e2801300546048001000e002400a80050e42005c00f8783039e063c2698fdf0566138427382b9001600648c991af213645dc8fb86b90aaa019a00cc1392126427c84c8043212d005e00081950c224dd4ad089650a0e4d8200ac1810002002400381cf032a0b5c50783dd07c61dc4aaf967f26ea4c34a4b942b02290026308861d0a16063cb1a84e50f660602003c18f0002001c0e78195038617849ed8429019a02e43d9850726a20c0c2694007839e18440c781c3000e02740aa80090202022c17840098002073c13f801901ae043c26940078002001c004818f0386073c13f8015002e047c28b4017812a070c080803b056a160c07640158386073c04196e31ac6054c43280151f7e160c05440158002065408f80292135001e0008009031e070c0e7827f032a0f7400388f5023e0efc89340118e420012006c195005100260008195039e07441cd8397074200240068435018a063c05681ff00221c8c1818001003500460e780c5015a1c643788181000203140e78195086a242468d8393017500360e786f5009500260e7800d00121204012400d8386029a004c1cf032a184430d85910102037a002c005002e0024006844901250026002928900120014070800d0812005c2984009800a4a2400e80e12dca1f7c0068409002e064c082800104a6005c88781390282420c43a8fec800b094400b800507c60f841a0800d089a187c31092a70011001612980110062005c0c78095059e0d6400080170022099400f800d000a074421a8033002a1dcc3ba80c30026006e7ef84d2802700049c88110800b000400b818f0022099400f800510ea00ac00d8443230646042909094800b009c00b8011031e0b3c1328005001a170c0a3844d006654cc719801308321c04a4b8020804f000401880170022063c04a80e504ca0014006935f0b32170c01984192e364e5c954937500ca04bc00e40218a6e25b41bf401b8002003400b844d2a6638cc7b48cef0f6e02d2002c011000a137c0c740058022007c0c784e5000a00543d481f4800b00040088005002e063c0138031059e06ac2e184e5012a1c7438b8353001a56849ba84350322152429b92a92782025a00ac1d701ea0d948514005832a077c000800509a5004e1da827b0ced00460c78001002e02f400680ad0022004c016803b02025684a27877502ed004e0008011015a005c05e81c907c20322008c0ad039e00342dd870d000200c400b8011012a02f400680132d4e01f40978ade8027000498f8347004202a2008c011002653a498f913c8027000400880ad002e02f4016803b0026005499680511ded004600080ad002e02f4008801b005b0404180803a80370004008801b001a02b400b80bd019e4c2c2dd807d07ee00bc016824b15bd00ce000800d089a005c9e18033086a06b40d4817c80674f0c006844d002e0a6c9dd86ff036d00c60068999001300040048ade805f02b4006801707c20f8c2b78085053d00b60068017076a58c4221402b8002138405e402780024f62006c2530019008e5f681651b8500760008ade801f000458a8ac11a0e2ca2006c00d2dca000400682e500e2063c05f8127003e005c177800f0846117c22380af053222ec1df87a0801f00040568095002e003c7ef935109d608ec859400f80020a6494481930a3900360008acf043e1b52000c069001a0004013802f001e0534801900b200e1e5472890010a3e008a006c001004e007417d802f001e094c03a808d025a02c40a690032016401c72890010a3e00e4019806d1ff653e47f74001804e003c000807514060034803402780021c1c0138069029e141c20c4027805e003c016802b20060a24013402d80ee046a015c707000201d401584d909ba) (q (ReplayFast.packedGroup 5 0x12005c0050006506c00081cf046e0baa004c00100122ccc00388230006065402781cf0016074422392f31671002e00080091666073c0018071032a02ac3d391268013001c0e7800300e20654004819b0346002c0078013187a14ec006851726aa089c32d4013800e000c0e794a5001a02fc0ca800307962fea007c1951855003629d87bc8017000c02781cf032a0472004c0070006013c0e78195055e00240e8837301f2449a004c0010006013c0e78195001210d47ef80010006013c0e78195086a004c56594ef210e0e4c9a840098012449c7f78001032a04fc09c905d25a64212004c18f0002073c001807101120104043804f032a070c9448193001218a40f394ef0796051c1c984351fb100260008003009e073c0ca90ef21c204dc21a907e800f001c6ed8001000e0024001804f039e0654002941b03a20bac14c82e7224e04e40a0813f210a3fbc969905c8013000400181cf05de5b946e5400780022cec6dd81cf0006001c0058421001e0baa003c1cf000601c4004800b002a511c44588670006073c004800b0842003400a800f00e2511c443887b000e2424073813b12a1005600081cf0919001e000800d00160024081853b039e0cac0a180d1091a000c21081cf00e2511c443887b001e042448480e71eee0d7c0af8015000e1a342248cec802b000c1e88d52801f000c223878f000d003600080030016108400481030a76073c03880a5288e222c433800d25c6010470b400d8006073c1658bbb088e0f2c003400b8662339a004c1951885001e22d8003811a0004004800b003e005c0818ab900020034004800b003e005c0818003002a111400381cf04fe06540d18987111a259c00781d10fea107c11b9148801b000400680178002002c0018009002a111400381cf04fe4ca44468967002e068c00c8b150036003c57f832109a6087c576401b8002073c0ca81d107f1006600081cf04fe002400b81a3002a4ca444689670016007c3c18003088a001c0ca90952136421426881d10022427cb64892b12d2003c00c880b08b210c2007c0050ca259bc782800e8033000c005801d002a006400d401d803e426c26885e90009006e0bc8cca80330c8c09140178016000c0008ab9003e426c26882cf031d002e00086250302242413540038002001c0e78195024e4dd4ad08435002e006c1868311061225bc001801903e654ccb2d80dd05f1000e0008195024e006c18880070016000a00dc001002e001c0e78195086a0ebc001c001001203fc00a93291116212400c8005003e073c13f80030fd2207c048855d01360e0c3aa94508007005c00140198002005c0e78195086a) (ReplayFast.packedGroup 2 0x4d40c380010006001c22381cf000a05aa003c001000e073c0028b2d05de0bac33983311212336a003c001039e11a4002c007039e000c03881950012007c005800505d61fa440f8c1b08da040c443888b10f621241c180112dca08ec6ba8cc5064638f467c840917a1001600480032836)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37149 : (runProg 6 (evenMask 217) (s37149,get4 s37149 0) p37149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h64 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3121 29) 45),(R (R Z6784 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z600,Z4330,Z7618,Z600⟩,⟨(R u93 Z1494 93),(R (R Z5207 u20 20) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2292 u124 124),Z5994,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z3456,Z7039,(R u65 Z129 65)⟩,⟨Z932,(R (R Z4684 u60 60) u124 124),Z932,Z932⟩,⟨(R u102 Z1749 102),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2490 49),Z6158,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z308,Z3715,(R Z7240 u104 104),Z308⟩,⟨(R u24 Z1154 24),Z4824,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z1960 102),Z5538,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2616 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z498,Z4033,(R (R Z7435 u16 16) u80 80),Z498⟩,⟨Z1358,Z4986,Z1358,Z1358⟩,⟨Z2171,(R (R Z5731 u103 103) u127 127),Z2171,Z2171⟩,⟨(R (R Z2839 u103 103) u127 127),Z6564,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3237,Z6834,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4418 u127 127),Z7723,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5267 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6036,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z177,Z3501,(R (R Z7077 u16 16) u80 80),Z177⟩,⟨Z980,(R Z4731 u127 127),Z980,Z980⟩,⟨(R Z1812 u103 103),(R Z5403 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2512 113),(R Z6202 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z347,Z3763,(R (R Z7296 u16 16) u80 80),Z347⟩,⟨(R u24 Z1203 24),(R Z4876 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1984,(R (R Z5574 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2673,Z6386,Z2673,Z2673⟩⟩,⟨⟨Z518,Z4083,(R (R Z7454 u16 16) u80 80),Z518⟩,⟨Z1396,Z5052,Z1396,Z1396⟩,⟨Z2197,(R (R Z5783 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u64 Z2857 64),(R Z6608 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R Z6858 u104 104),(R u1 Z44 1)⟩,⟨Z741,(R Z4510 u127 127),(R Z7770 u104 104),Z741⟩,⟨(R u29 Z1567 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6080,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z194,Z3582,Z7119,Z194⟩,⟨(R Z1036 u88 88),(R (R Z4765 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1829,(R Z5430 u127 127),Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z6252,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3825,Z7318,(R u24 Z372 24)⟩,⟨(R u93 Z1281 93),Z4910,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,(R Z5627 u103 103),Z2049,Z2049⟩,⟨(R Z2758 u38 38),Z6438,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z550,Z4175,(R (R Z7474 u16 16) u80 80),Z550⟩,⟨(R (R Z1437 u20 20) u60 60),Z5092,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2233,(R (R Z5847 u60 60) u124 124),Z2233,Z2233⟩,⟨Z2942,Z6660,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,(R (R Z6935 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4587 u127 127),(R Z7805 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5336 u20 20),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2396 45),Z6118,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3647,(R (R Z7173 u16 16) u80 80),(R u102 Z277 102)⟩,⟨(R u24 Z1107 24),(R (R Z4798 u20 20) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,Z5504,Z1853,Z1853⟩,⟨(R u49 Z2577 49),Z6286,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z465,Z3879,(R (R Z7401 u16 16) u80 80),Z465⟩,⟨Z1336,(R Z4946 u20 20),Z1336,Z1336⟩,⟨Z2133,(R (R Z5690 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2782,Z6524,Z2782,Z2782⟩⟩,⟨⟨Z573,(R Z4254 u20 20),Z7532,Z573⟩,⟨(R Z1464 u124 124),Z5174,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2255,Z5954,Z2255,Z2255⟩,⟨(R Z2996 u124 124),Z6737,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3151 93) 109),(R (R Z6788 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z607,(R (R Z4358 u60 60) u124 124),Z7688,Z607⟩,⟨(R u93 Z1498 93),Z5225,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6004,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z159,Z3463,Z7059,Z159⟩,⟨(R Z957 u20 20),(R (R Z4698 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z1756 102),(R Z5376 u20 20),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2495 49),Z6172,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z317,Z3721,(R Z7257 u104 104),Z317⟩,⟨Z1186,(R (R Z4835 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u102 Z1970 102),Z5547,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2640,(R (R Z6340 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z502,(R (R Z4038 u60 60) u124 124),(R (R Z7439 u16 16) u80 80),Z502⟩,⟨Z1365,Z5005,Z1365,Z1365⟩,⟨Z2179,(R Z5742 u127 127),Z2179,Z2179⟩,⟨(R u24 Z2844 24),Z6576,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3272 64),Z6842,(R u65 Z31 65)⟩,⟨(R Z692 u16 16),(R (R Z4458 u60 60) u124 124),Z7738,(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5288 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),Z6050,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z181,Z3531,Z7082,Z181⟩,⟨Z986,(R Z4735 u20 20),Z986,Z986⟩,⟨(R Z1817 u103 103),(R (R (R Z5409 u20 20) u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3794,(R (R Z7300 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R u24 Z1210 24),(R (R Z4886 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1996,(R Z5583 u127 127),Z1996,Z1996⟩,⟨(R Z2679 u124 124),Z6412,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4112 u60 60) u124 124),(R (R Z7458 u16 16) u80 80),Z525⟩,⟨Z1407,(R Z5056 u127 127),Z1407,Z1407⟩,⟨Z2209,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2209,Z2209⟩,⟨Z2867,(R Z6618 u104 104),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,Z6863,(R u65 Z64 65)⟩,⟨(R Z748 u16 16),(R (R Z4544 u60 60) u124 124),(R Z7774 u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5316 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6092,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,(R Z7129 u104 104),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),Z4773,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z5460,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3848,Z7351,(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1293 93),Z4923,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2054 u38 38),(R (R Z5640 u60 60) u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2764,Z6494,Z2764,Z2764⟩⟩,⟨⟨Z557,Z4182,(R (R Z7481 u16 16) u80 80),Z557⟩,⟨Z1442,Z5116,Z1442,Z1442⟩,⟨Z2238,(R (R Z5857 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3408,(R (R Z6941 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z883,(R Z4635 u103 103),(R Z7812 u104 104),Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5345 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6130,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z284,Z3656,(R (R Z7189 u16 16) u80 80),Z284⟩,⟨Z1127,(R Z4805 u103 103),Z1127,Z1127⟩,⟨Z1860,(R Z5508 u127 127),Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3889,(R (R Z7405 u16 16) u80 80),Z475⟩,⟨Z1345,(R Z4950 u20 20),Z1345,Z1345⟩,⟨Z2151,Z5696,Z2151,Z2151⟩,⟨Z2797,(R Z6538 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z580,(R Z4262 u20 20),Z7536,Z580⟩,⟨(R u29 Z1477 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2268 u60 60),Z5962,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3018,(R (R Z6749 u16 16) u80 80),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,Z6801,(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z4380,(R Z7697 u104 104),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),Z5233,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6014,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3488,(R (R Z7068 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z962,(R (R Z4711 u60 60) u124 124),Z962,Z962⟩,⟨Z1786,(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),Z1786,Z1786⟩,⟨(R u49 Z2499 49),Z6182,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z325,Z3729,(R Z7270 u104 104),Z325⟩,⟨Z1193,(R Z4851 u103 103),Z1193,Z1193⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5561 u103 103),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6344 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z507,(R Z4046 u127 127),(R (R Z7444 u16 16) u80 80),Z507⟩,⟨Z1380,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1380,Z1380⟩,⟨Z2184,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2184,Z2184⟩,⟨(R u64 Z2848 64),Z6586,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3279 64),(R Z6848 u104 104),(R u1 Z36 1)⟩,⟨Z696,(R Z4466 u127 127),(R Z7743 u104 104),Z696⟩,⟨(R u93 Z1536 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2330 45),Z6062,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z186,Z3550,Z7088,Z186⟩,⟨Z1019,Z4741,Z1019,Z1019⟩,⟨Z1821,(R (R Z5414 u20 20) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z6224,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3800,(R (R Z7305 u16 16) u80 80),(R u24 Z356 24)⟩,⟨(R u24 Z1217 24),Z4896,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2035,(R Z5590 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2708 113),(R Z6420 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,(R Z4126 u20 20),(R (R (R Z7463 u16 16) u80 80) u104 104),Z541⟩,⟨Z1411,(R Z5077 u20 20),Z1411,Z1411⟩,⟨Z2213,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2213,Z2213⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6630,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z6874,(R u65 Z68 65)⟩,⟨(R Z771 u80 80),(R Z4560 u103 103),Z7785,(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5322 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,Z6104,Z2382,Z2382⟩⟩,⟨⟨Z247,Z3633,(R Z7145 u104 104),Z247⟩,⟨(R u93 Z1077 93),(R Z4785 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5466,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6268,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3855,(R Z7372 u104 104),Z406⟩,⟨Z1322,Z4933,Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u102 Z2772 102),(R Z6502 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z561,Z4207,Z7495,Z561⟩,⟨Z1450,(R (R Z5135 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2242,(R (R Z5863 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2979,Z6692,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,(R Z6951 u104 104),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),(R Z4643 u103 103),Z7833,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5355 u20 20) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2452 64),(R Z6138 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u102 Z288 102),Z3689,(R (R Z7195 u16 16) u80 80),(R u102 Z288 102)⟩,⟨(R Z1142 u88 88),Z4814,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1867 u104 104),Z5522,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2602 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z486,Z3991,(R (R Z7409 u16 16) u80 80),Z486⟩,⟨Z1350,Z4964,Z1350,Z1350⟩,⟨Z2157,(R (R Z5702 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2812,Z6546,Z2812,Z2812⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4284 u20 20) u103 103),Z7555,(R Z587 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5193 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,(R (R Z5972 u16 16) u80 80),Z2273,Z2273⟩,⟨(R (R Z3046 u124 124) u127 127),Z6766,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3207 u128 128),Z6829,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4392 u103 103),(R Z7708 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5254,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6022,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z173,Z3495,(R (R Z7073 u16 16) u80 80),Z173⟩,⟨Z970,(R (R Z4724 u60 60) u124 124),Z970,Z970⟩,⟨Z1791,(R Z5398 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2508 113),Z6194,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z332,Z3738,Z7281,Z332⟩,⟨(R Z1197 u88 88),(R Z4860 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1980,(R (R Z5565 u103 103) u127 127),Z1980,Z1980⟩,⟨Z2661,Z6366,Z2661,Z2661⟩⟩,⟨⟨Z511,(R Z4058 u20 20),(R (R Z7448 u16 16) u80 80),Z511⟩,⟨Z1391,Z5042,Z1391,Z1391⟩,⟨Z2188,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2188,Z2188⟩,⟨(R u24 Z2853 24),Z6596,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,Z6853,(R u1 Z40 1)⟩,⟨(R Z720 u80 80),Z4500,Z7748,(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),(R Z6070 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z190,Z3566,Z7093,Z190⟩,⟨Z1029,(R (R Z4748 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1825,Z5420,Z1825,Z1825⟩,⟨(R u49 Z2525 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3818,Z7311,(R u24 Z363 24)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R (R Z4901 u60 60) u124 124),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2039,Z5601,Z2039,Z2039⟩,⟨Z2734,Z6428,Z2734,Z2734⟩⟩,⟨⟨Z545,(R Z4159 u103 103),(R (R Z7468 u16 16) u80 80),Z545⟩,⟨Z1416,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1416,Z1416⟩,⟨Z2223,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6640,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z87,Z3366,(R (R Z6902 u16 16) u80 80),Z87⟩,⟨Z776,(R (R Z4579 u60 60) u124 124),(R Z7797 u104 104),Z776⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z5330 u20 20),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u45 Z2386 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z270 u38 38),Z3641,Z7158,(R Z270 u38 38)⟩,⟨Z1095,(R Z4793 u20 20),Z1095,Z1095⟩,⟨Z1846,(R (R Z5491 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z6278,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7386,(R u65 Z440 65)⟩,⟨Z1329,(R Z4939 u20 20),Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z5668,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u102 Z2776 102),Z6512,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z565,Z4239,Z7522,Z565⟩,⟨Z1460,(R (R Z5154 u60 60) u124 124),Z1460,Z1460⟩,⟨Z2247,(R (R Z5869 u60 60) u124 124),Z2247,Z2247⟩,⟨Z2992,(R (R Z6716 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,Z6990,(R u65 Z125 65)⟩,⟨Z926,(R (R Z4664 u60 60) u124 124),Z7843,Z926⟩,⟨(R Z1733 u38 38),(R (R Z5365 u20 20) u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6146,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u102 Z292 102),Z3707,(R (R Z7199 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R Z1147 u88 88),Z4819,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5529 u60 60) u124 124),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2612 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,(R Z4018 u103 103),(R (R Z7418 u16 16) u80 80),Z492⟩,⟨Z1354,(R (R Z4976 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2161,(R Z5709 u103 103),Z2161,Z2161⟩,⟨(R Z2835 u127 127),Z6556,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z593,(R (R (R Z4304 u20 20) u60 60) u124 124),Z7599,Z593⟩,⟨(R u93 Z1490 93),(R Z5198 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2281,Z5986,Z2281,Z2281⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6779 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3125 29) 45),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u1 Z4 1)⟩,⟨Z601,(R Z4338 u103 103),Z7621,Z601⟩,⟨(R u93 Z1495 93),Z5208,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2293 u124 124),Z5996,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z3458,Z7050,(R u65 Z130 65)⟩,⟨Z933,Z4687,Z933,Z933⟩,⟨(R u102 Z1750 102),(R Z5371 u20 20),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2491 49),Z6162,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z309,Z3716,Z7243,Z309⟩,⟨(R u24 Z1155 24),(R Z4825 u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1967 102),(R (R Z5539 u60 60) u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2617 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,Z4034,(R (R (R Z7436 u16 16) u80 80) u104 104),Z499⟩,⟨Z1359,(R (R Z4988 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2176,(R (R Z5735 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2840,(R Z6570 u104 104),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3266 64),Z6839,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4420 u127 127),Z7734,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5269 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z6038,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3503,(R (R Z7078 u16 16) u80 80),Z178⟩,⟨Z983,(R Z4732 u127 127),Z983,Z983⟩,⟨(R Z1813 u103 103),(R Z5404 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),(R Z6204 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3767,(R (R Z7297 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R u24 Z1204 24),(R Z4879 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1987,(R Z5576 u127 127),Z1987,Z1987⟩,⟨(R Z2675 u124 124),Z6394,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z519,Z4106,(R (R Z7455 u16 16) u80 80),Z519⟩,⟨Z1400,(R Z5053 u127 127),Z1400,Z1400⟩,⟨Z2198,(R (R Z5786 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u64 (R u24 Z2858 24) 64),(R Z6612 u104 104),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R Z6859 u104 104),(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R Z4511 u127 127),(R Z7771 u104 104),(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),Z6086,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3585,(R Z7120 u104 104),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),(R Z4768 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1830,(R (R Z5440 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6254,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3830,Z7323,(R Z375 u16 16)⟩,⟨(R u93 Z1286 93),Z4916,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2050,Z2050⟩,⟨(R Z2760 u38 38),Z6440,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z551,(R (R Z4178 u60 60) u124 124),(R (R Z7475 u16 16) u80 80),Z551⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5099 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2235,(R (R Z5850 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2946,Z6662,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,(R (R Z6937 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4588 u127 127),(R Z7806 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z5337 u20 20) u60 60) u124 124),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2397 45),Z6120,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z281,Z3649,Z7174,Z281⟩,⟨(R u24 Z1108 24),Z4799,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,(R Z5505 u127 127),Z1854,Z1854⟩,⟨(R u49 Z2578 49),Z6288,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z471,Z3880,(R (R Z7402 u16 16) u80 80),Z471⟩,⟨Z1341,(R Z4947 u20 20),Z1341,Z1341⟩,⟨Z2136,Z5693,Z2136,Z2136⟩,⟨Z2787,Z6528,Z2787,Z2787⟩⟩,⟨⟨Z574,(R Z4256 u20 20),Z7533,Z574⟩,⟨(R Z1465 u124 124),(R (R Z5175 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2257,Z5956,Z2257,Z2257⟩,⟨(R Z2998 u124 124),Z6741,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3158,(R (R Z6789 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z611,Z4363,(R Z7689 u104 104),Z611⟩,⟨(R u93 Z1499 93),(R Z5227 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z6006,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3464,(R Z7060 u104 104),(R Z162 u20 20)⟩,⟨(R Z958 u20 20),(R (R Z4699 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1762,(R Z5378 u20 20),Z1762,Z1762⟩,⟨(R u49 Z2496 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z320,Z3724,Z7262,Z320⟩,⟨Z1190,(R Z4841 u103 103),Z1190,Z1190⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5548 u60 60) u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2649 u60 60),(R (R Z6341 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z503,(R (R Z4039 u60 60) u124 124),(R (R Z7440 u16 16) u80 80),Z503⟩,⟨Z1368,(R (R Z5009 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2180,(R (R Z5744 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u64 Z2845 64),Z6578,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3273 64),Z6843,(R u65 Z32 65)⟩,⟨(R Z693 u16 16),(R (R Z4459 u60 60) u124 124),Z7739,(R Z693 u16 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),Z6052,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z183,Z3545,Z7084,Z183⟩,⟨Z988,Z4737,Z988,Z988⟩,⟨Z1818,(R Z5410 u20 20),Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6216,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3795,(R (R Z7301 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u24 Z1211 24),(R Z4888 u127 127),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1998,(R (R Z5584 u60 60) u124 124),Z1998,Z1998⟩,⟨(R Z2680 u124 124),Z6414,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z531,Z4114,(R (R Z7459 u16 16) u80 80),Z531⟩,⟨Z1408,(R (R Z5070 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2210,(R Z5824 u103 103),Z2210,Z2210⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6620 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,Z6864,(R u65 Z65 65)⟩,⟨Z750,(R Z4557 u103 103),Z7776,Z750⟩,⟨(R u93 Z1582 93),(R Z5317 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6094,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R Z7137 u104 104),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z4774,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z5461 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2550 113),(R Z6262 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3849,(R Z7354 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),Z4926,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2055,(R (R Z5644 u60 60) u124 124),Z2055,Z2055⟩,⟨(R u102 Z2768 102),Z6496,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z558,Z4183,(R (R Z7484 u16 16) u80 80),Z558⟩,⟨Z1444,Z5122,Z1444,Z1444⟩,⟨Z2239,(R Z5859 u127 127),Z2239,Z2239⟩,⟨(R Z2968 u60 60),Z6676,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,(R (R Z6943 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z904 u20 20),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z7813 u104 104),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5347 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6132,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z285,Z3680,(R (R Z7191 u16 16) u80 80),Z285⟩,⟨Z1128,Z4809,Z1128,Z1128⟩,⟨Z1864,(R (R Z5518 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2589 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z3983,(R (R Z7406 u16 16) u80 80),Z476⟩,⟨Z1347,(R (R Z4951 u20 20) u127 127),Z1347,Z1347⟩,⟨Z2152,(R Z5697 u127 127),Z2152,Z2152⟩,⟨Z2801,(R Z6540 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z581,(R Z4265 u20 20),Z7546,Z581⟩,⟨(R u29 Z1483 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2269,Z5964,Z2269,Z2269⟩,⟨(R Z3023 u60 60),Z6759,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3202,Z6809,(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4382,Z7699,(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5234 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6016,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3489,(R (R Z7069 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z967,(R (R Z4712 u60 60) u124 124),Z967,Z967⟩,⟨Z1787,(R (R Z5395 u20 20) u103 103),Z1787,Z1787⟩,⟨(R u49 Z2505 49),Z6184,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z328,Z3733,Z7275,Z328⟩,⟨Z1194,Z4855,Z1194,Z1194⟩,⟨(R u102 Z1975 102),(R Z5562 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6350,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z508,(R Z4047 u127 127),(R (R (R Z7445 u16 16) u80 80) u104 104),Z508⟩,⟨Z1381,(R (R Z5035 u103 103) u127 127),Z1381,Z1381⟩,⟨Z2185,(R Z5762 u103 103),Z2185,Z2185⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6588,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3280 64),Z6849,(R u1 Z37 1)⟩,⟨Z714,Z4472,(R Z7744 u104 104),Z714⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z6064,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z187,Z3560,Z7089,Z187⟩,⟨Z1023,(R Z4743 u103 103),Z1023,Z1023⟩,⟨Z1822,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1822,Z1822⟩,⟨Z2522,Z6228,Z2522,Z2522⟩⟩,⟨⟨Z357,Z3806,Z7307,Z357⟩,⟨(R u24 Z1221 24),(R (R Z4898 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2036,Z5592,Z2036,Z2036⟩,⟨(R u113 Z2719 113),Z6422,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z542,Z4130,(R (R (R Z7464 u16 16) u80 80) u104 104),Z542⟩,⟨Z1412,(R Z5081 u20 20),Z1412,Z1412⟩,⟨Z2214,(R (R Z5831 u103 103) u127 127),Z2214,Z2214⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6632,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,Z6875,(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z4568,Z7788,(R Z772 u80 80)⟩,⟨Z1606,(R (R (R Z5324 u20 20) u60 60) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6106,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z255,Z3635,(R Z7146 u104 104),Z255⟩,⟨(R u93 Z1082 93),(R Z4787 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R (R Z5470 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6270,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,(R Z7375 u104 104),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z4934 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u45 Z2089 45),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2773,(R Z6504 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z562,Z4215,Z7513,Z562⟩,⟨Z1451,Z5141,Z1451,Z1451⟩,⟨Z2243,(R (R Z5866 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2989,Z6694,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,Z6956,(R u65 Z116 65)⟩,⟨Z920,(R (R Z4647 u103 103) u127 127),Z7834,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5357 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6140 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u102 Z289 102),Z3690,(R (R Z7196 u16 16) u80 80),(R u102 Z289 102)⟩,⟨(R Z1143 u88 88),Z4815,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1868,(R Z5524 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2603 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z3994,(R (R Z7413 u16 16) u80 80),Z488⟩,⟨Z1351,(R Z4965 u127 127),Z1351,Z1351⟩,⟨Z2158,Z5703,Z2158,Z2158⟩,⟨Z2817,Z6548,Z2817,Z2817⟩⟩,⟨⟨(R Z588 u16 16),(R Z4298 u20 20),Z7557,(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5194 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2275,Z5974,Z2275,Z2275⟩,⟨(R (R Z3047 u124 124) u127 127),Z6770,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3208 u128 128),Z6830,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4399,(R Z7709 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6024,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z174,Z3496,(R (R (R Z7074 u16 16) u80 80) u104 104),Z174⟩,⟨Z971,(R (R (R Z4726 u60 60) u124 124) u127 127),Z971,Z971⟩,⟨Z1799,(R Z5399 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z334,Z3756,Z7284,Z334⟩,⟨(R Z1198 u88 88),Z4862,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1981,Z5568,Z1981,Z1981⟩,⟨Z2664,Z6368,Z2664,Z2664⟩⟩,⟨⟨Z512,Z4062,(R (R Z7449 u16 16) u80 80),Z512⟩,⟨Z1392,(R (R Z5044 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2189,(R (R Z5771 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u64 Z2854 64),(R Z6602 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,Z6854,(R u1 Z41 1)⟩,⟨(R Z721 u80 80),(R (R Z4502 u60 60) u124 124),Z7754,(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5306 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z6074,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z191,Z3574,Z7098,Z191⟩,⟨Z1030,Z4755,Z1030,Z1030⟩,⟨Z1826,(R Z5423 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3821,Z7314,(R u24 Z365 24)⟩,⟨Z1254,(R (R (R Z4902 u60 60) u124 124) u127 127),Z1254,Z1254⟩,⟨Z2040,(R (R Z5605 u60 60) u124 124),Z2040,Z2040⟩,⟨Z2749,Z6432,Z2749,Z2749⟩⟩,⟨⟨Z546,Z4164,(R (R Z7469 u16 16) u80 80),Z546⟩,⟨Z1419,(R (R Z5087 u20 20) u127 127),Z1419,Z1419⟩,⟨Z2224,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z6648,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z88,Z3373,(R Z6909 u104 104),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4580 u60 60) u124 124),(R Z7801 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5332 u20 20) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2393 45),Z6113,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z273 u38 38),Z3642,Z7164,(R Z273 u38 38)⟩,⟨(R u24 Z1096 24),(R Z4794 u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1847,(R (R Z5496 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7393,(R u65 Z447 65)⟩,⟨Z1330,(R Z4941 u20 20),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u102 Z2777 102),Z6516,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z567,(R (R Z4242 u60 60) u124 124),Z7524,Z567⟩,⟨(R Z1461 u124 124),(R Z5168 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2249,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2249,Z2249⟩,⟨(R Z2993 u124 124),Z6726,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z7004,(R u65 Z126 65)⟩,⟨Z927,Z4668,Z927,Z927⟩,⟨(R Z1734 u38 38),(R Z5366 u20 20),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6148,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u102 Z293 102),Z3708,(R (R Z7200 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1148,Z4820,Z1148,Z1148⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5531 u127 127),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2613 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,(R Z4019 u103 103),(R (R Z7419 u16 16) u80 80),Z495⟩,⟨Z1355,(R Z4978 u127 127),Z1355,Z1355⟩,⟨Z2162,(R (R Z5714 u60 60) u124 124),Z2162,Z2162⟩,⟨(R Z2836 u103 103),Z6558,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z594,(R (R Z4310 u20 20) u127 127),(R Z7607 u104 104),Z594⟩,⟨(R u93 Z1491 93),(R Z5204 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2283,Z5988,Z2283,Z2283⟩,⟨(R Z3051 u127 127),(R (R Z6780 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 (R u93 Z3141 93) 109),(R (R Z6786 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z605,(R Z4340 u103 103),Z7623,Z605⟩,⟨(R u93 Z1496 93),Z5211,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u124 124),(R Z5998 u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z139,Z3460,(R (R Z7053 u16 16) u80 80),Z139⟩,⟨Z934,Z4688,Z934,Z934⟩,⟨(R u102 Z1751 102),(R (R Z5372 u20 20) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2492 49),Z6164,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z310,Z3718,Z7244,Z310⟩,⟨(R u24 Z1158 24),(R Z4830 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1968 102),(R Z5541 u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2626,(R (R Z6334 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z500,Z4035,(R (R Z7437 u16 16) u80 80),Z500⟩,⟨Z1360,Z4997,Z1360,Z1360⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨Z2841,(R Z6572 u104 104),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3267 64),(R Z6840 u104 104),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4431,Z7735,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),Z5273,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z179,Z3505,(R (R Z7079 u16 16) u80 80),Z179⟩,⟨Z984,Z4733,Z984,Z984⟩,⟨(R Z1814 u103 103),(R (R (R Z5405 u20 20) u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2514 113),Z6206,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3774,(R (R Z7298 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R u24 Z1205 24),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1990,(R (R Z5578 u60 60) u124 124),Z1990,Z1990⟩,⟨(R Z2676 u124 124),Z6408,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z522,(R (R Z4110 u60 60) u124 124),(R (R Z7456 u16 16) u80 80),Z522⟩,⟨Z1403,(R (R Z5054 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2199,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2199,Z2199⟩,⟨(R u24 Z2859 24),(R Z6614 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R Z6860 u104 104),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R (R Z4542 u60 60) u124 124),(R Z7772 u104 104),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5313 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6088,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z218,Z3589,Z7121,Z218⟩,⟨(R Z1038 u88 88),Z4769,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1831,(R (R Z5451 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z3843,Z7326,Z380⟩,⟨(R u93 Z1287 93),(R (R Z4918 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u38 38),Z5633,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2762,Z6442,Z2762,Z2762⟩⟩,⟨⟨Z554,(R (R Z4179 u60 60) u124 124),(R (R Z7477 u16 16) u80 80),Z554⟩,⟨Z1440,Z5104,Z1440,Z1440⟩,⟨Z2236,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2236,Z2236⟩,⟨Z2952,Z6664,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3390,(R (R (R Z6938 u16 16) u80 80) u104 104),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4627 u103 103),(R Z7808 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5339 u20 20) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2398 45),Z6126,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u102 Z282 102),Z3651,Z7183,(R u102 Z282 102)⟩,⟨(R u24 Z1111 24),Z4802,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,(R (R Z5506 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z472,Z3881,(R (R (R Z7403 u16 16) u80 80) u104 104),Z472⟩,⟨Z1342,(R Z4948 u20 20),Z1342,Z1342⟩,⟨Z2146,Z5694,Z2146,Z2146⟩,⟨Z2795,Z6534,Z2795,Z2795⟩⟩,⟨⟨Z575,(R Z4258 u20 20),Z7534,Z575⟩,⟨(R u29 Z1473 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2260,Z5958,Z2260,Z2260⟩,⟨Z2999,Z6743,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3169 64),(R (R Z6790 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z612 u80 80),(R Z4366 u127 127),Z7692,(R Z612 u80 80)⟩,⟨Z1500,Z5231,Z1500,Z1500⟩,⟨(R u45 Z2307 45),Z6008,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z163,Z3465,Z7061,Z163⟩,⟨(R Z959 u20 20),(R (R Z4700 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2497 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z321,Z3725,Z7263,Z321⟩,⟨Z1191,Z4842,Z1191,Z1191⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5550 u127 127),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6342 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z504,(R (R Z4040 u60 60) u124 124),(R (R Z7441 u16 16) u80 80),Z504⟩,⟨Z1369,(R Z5013 u103 103),Z1369,Z1369⟩,⟨Z2182,(R (R Z5747 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2846,Z6580,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3274 64),Z6845,(R u65 Z34 65)⟩,⟨(R Z694 u16 16),(R (R Z4460 u60 60) u124 124),(R Z7741 u104 104),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5290 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),Z6058,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z184,Z3546,Z7085,Z184⟩,⟨Z1017,Z4738,Z1017,Z1017⟩,⟨Z1819,(R (R (R Z5412 u20 20) u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z353,Z3797,(R (R Z7302 u16 16) u80 80),Z353⟩,⟨(R u24 Z1215 24),(R (R Z4891 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1999,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1999,Z1999⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z536,(R Z4118 u127 127),(R (R (R Z7461 u16 16) u80 80) u104 104),Z536⟩,⟨Z1409,Z5071,Z1409,Z1409⟩,⟨Z2211,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2211,Z2211⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6622 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z6869,(R u65 Z66 65)⟩,⟨Z767,(R Z4558 u103 103),Z7780,Z767⟩,⟨(R u93 Z1590 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6096,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,Z7138,(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R (R Z4781 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5462,Z1835,Z1835⟩,⟨(R u113 Z2551 113),(R Z6264 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3850,Z7360,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1307,(R Z4929 u103 103),Z1307,Z1307⟩,⟨(R Z2056 u38 38),(R (R Z5647 u60 60) u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u102 Z2770 102),Z6498,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z559,(R Z4187 u127 127),(R (R Z7486 u16 16) u80 80),Z559⟩,⟨Z1445,(R (R Z5124 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2240,(R (R Z5860 u60 60) u124 124),Z2240,Z2240⟩,⟨(R Z2970 u60 60),Z6680,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,(R (R Z6944 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z905 u20 20),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7818,(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6134,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3682,(R (R Z7193 u16 16) u80 80),(R u102 Z286 102)⟩,⟨Z1139,(R (R Z4810 u60 60) u124 124),Z1139,Z1139⟩,⟨(R Z1865 u104 104),(R Z5520 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2590 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,(R Z3988 u20 20),(R (R Z7407 u16 16) u80 80),Z478⟩,⟨Z1348,Z4954,Z1348,Z1348⟩,⟨Z2154,(R (R Z5699 u60 60) u124 124),Z2154,Z2154⟩,⟨Z2807,Z6542,Z2807,Z2807⟩⟩,⟨⟨Z585,(R Z4276 u20 20),Z7552,Z585⟩,⟨(R u93 Z1484 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,Z5968,Z2270,Z2270⟩,⟨Z3041,Z6761,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3205 u128 128),Z6812,(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4384,(R Z7706 u104 104),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6018,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3491,(R (R Z7071 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z968,(R (R Z4722 u60 60) u124 124),Z968,Z968⟩,⟨Z1788,(R (R (R Z5396 u20 20) u103 103) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z329,Z3735,Z7278,Z329⟩,⟨(R Z1195 u88 88),(R (R Z4856 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z5563 u60 60) u103 103) u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6358,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z509,Z4051,(R (R Z7446 u16 16) u80 80),Z509⟩,⟨Z1383,Z5037,Z1383,Z1383⟩,⟨Z2186,(R Z5763 u103 103),Z2186,Z2186⟩,⟨(R u24 Z2850 24),Z6592,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3284 64),Z6850,(R u1 Z38 1)⟩,⟨(R Z718 u80 80),Z4475,(R Z7745 u104 104),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z5299,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),Z6066,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z188,Z3561,Z7091,Z188⟩,⟨Z1024,Z4744,Z1024,Z1024⟩,⟨Z1823,(R (R (R (R Z5416 u20 20) u60 60) u124 124) u127 127),Z1823,Z1823⟩,⟨(R u49 Z2523 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3811,Z7309,(R u24 Z359 24)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4899,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2037,Z5594,Z2037,Z2037⟩,⟨(R u113 Z2720 113),Z6424,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z543,Z4140,(R (R (R Z7465 u16 16) u80 80) u104 104),Z543⟩,⟨Z1413,(R Z5083 u20 20),Z1413,Z1413⟩,⟨Z2215,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2215,Z2215⟩,⟨(R u49 Z2895 49),Z6636,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R (R Z6886 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z4575,Z7792,(R Z773 u80 80)⟩,⟨(R u64 Z1619 64),(R Z5328 u20 20),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u45 Z2384 45),Z6108,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z261,Z3637,(R Z7150 u104 104),Z261⟩,⟨(R u93 Z1083 93),(R Z4788 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6272,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z429,Z3861,Z7383,Z429⟩,⟨Z1327,(R Z4936 u127 127),Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u102 Z2774 102),Z6506,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z563,(R Z4224 u103 103),Z7516,Z563⟩,⟨Z1453,(R (R Z5145 u60 60) u124 124),Z1453,Z1453⟩,⟨Z2244,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2244,Z2244⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z6983,(R u65 Z117 65)⟩,⟨Z921,(R (R Z4662 u60 60) u124 124),Z7838,Z921⟩,⟨Z1712,(R Z5358 u20 20),Z1712,Z1712⟩,⟨(R (R Z2482 u104 104) u128 128),Z6142,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z290,Z3691,(R (R Z7197 u16 16) u80 80),Z290⟩,⟨(R Z1144 u88 88),Z4816,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u104 104),Z5526,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2604 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z489,Z3996,(R (R Z7414 u16 16) u80 80),Z489⟩,⟨Z1352,Z4967,Z1352,Z1352⟩,⟨Z2159,(R (R Z5705 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2820,Z6552,Z2820,Z2820⟩⟩,⟨⟨(R Z590 u16 16),(R Z4300 u20 20),(R Z7589 u104 104),(R Z590 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5196 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2277,Z5978,Z2277,Z2277⟩,⟨(R (R Z3048 u124 124) u127 127),Z6774,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3209,(R Z6831 u104 104),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4410 u60 60) u124 124),(R Z7710 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5260 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z6030,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z175,Z3498,(R (R Z7075 u16 16) u80 80),Z175⟩,⟨Z972,(R (R (R Z4727 u60 60) u124 124) u127 127),Z972,Z972⟩,⟨Z1800,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3758,(R (R Z7293 u16 16) u80 80),Z340⟩,⟨(R Z1199 u88 88),Z4864,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1982,(R (R Z5569 u60 60) u124 124),Z1982,Z1982⟩,⟨Z2666,Z6374,Z2666,Z2666⟩⟩,⟨⟨Z513,Z4071,(R (R Z7451 u16 16) u80 80),Z513⟩,⟨Z1394,(R (R Z5048 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2191,(R (R Z5776 u60 60) u124 124),Z2191,Z2191⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z6604 u104 104),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R Z6856 u104 104),(R u1 Z42 1)⟩,⟨Z722,(R (R Z4503 u60 60) u124 124),Z7757,Z722⟩,⟨(R u29 Z1565 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6076,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z192,Z3575,Z7100,Z192⟩,⟨Z1031,Z4761,Z1031,Z1031⟩,⟨Z1827,Z5424,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6242,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z366,Z3823,Z7316,Z366⟩,⟨(R u29 Z1255 29),(R Z4903 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,(R Z5609 u103 103),Z2047,Z2047⟩,⟨(R Z2755 u38 38),Z6434,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z547,Z4167,(R (R Z7470 u16 16) u80 80),Z547⟩,⟨Z1425,Z5088,Z1425,Z1425⟩,⟨Z2225,(R (R Z5840 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z6656,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R (R Z6917 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4583,(R Z7803 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5334 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2394 45),Z6114,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z275,Z3644,Z7168,Z275⟩,⟨(R u24 Z1098 24),(R Z4795 u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1848,(R (R Z5500 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2575,Z6282,Z2575,Z2575⟩⟩,⟨⟨Z455,Z3875,(R (R Z7398 u16 16) u80 80),Z455⟩,⟨Z1333,(R Z4942 u20 20),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R Z5681 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u102 Z2779 102),Z6518,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z568,(R (R Z4243 u60 60) u124 124),Z7525,Z568⟩,⟨(R Z1462 u124 124),(R (R (R Z5169 u60 60) u103 103) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2251,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2251,Z2251⟩,⟨(R Z2994 u124 124),Z6729,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,Z7022,(R u65 Z127 65)⟩,⟨Z930,(R (R Z4682 u60 60) u124 124),Z930,Z930⟩,⟨(R Z1735 u38 38),(R Z5368 u20 20),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6154,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z294,Z3710,Z7206,Z294⟩,⟨(R u24 Z1149 24),Z4822,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u102 Z1956 102),(R Z5534 u103 103),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2614 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z496,(R Z4020 u103 103),(R (R Z7421 u16 16) u80 80),Z496⟩,⟨Z1356,Z4980,Z1356,Z1356⟩,⟨Z2164,(R Z5728 u103 103),Z2164,Z2164⟩,⟨(R (R Z2837 u103 103) u127 127),Z6560,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z595,Z4314,(R Z7608 u104 104),Z595⟩,⟨(R u93 Z1492 93),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2286,Z5990,Z2286,Z2286⟩,⟨Z3105,(R (R Z6782 u16 16) u80 80),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3150 93) 109),(R (R Z6787 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z606,Z4354,Z7628,Z606⟩,⟨(R u93 Z1497 93),Z5224,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),(R Z6000 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z141,Z3462,Z7054,Z141⟩,⟨Z936,(R Z4691 u127 127),Z936,Z936⟩,⟨(R u102 Z1755 102),(R (R Z5374 u20 20) u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2494 49),Z6170,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z314,Z3719,Z7254,Z314⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨(R u102 Z1969 102),(R Z5543 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2628,(R (R Z6336 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z501,Z4036,(R (R Z7438 u16 16) u80 80),Z501⟩,⟨Z1362,(R (R Z4999 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2178,(R (R Z5740 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2843,Z6574,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3268 64),Z6841,(R u65 Z30 65)⟩,⟨Z671,Z4454,Z7736,Z671⟩,⟨(R u93 Z1531 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z180,Z3506,(R (R Z7080 u16 16) u80 80),Z180⟩,⟨Z985,Z4734,Z985,Z985⟩,⟨Z1815,(R Z5408 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3793,(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z350 u103 103)⟩,⟨(R u24 Z1209 24),(R Z4881 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1993,(R (R Z5581 u60 60) u124 124),Z1993,Z1993⟩,⟨(R Z2678 u124 124),Z6410,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z524,(R (R Z4111 u60 60) u124 124),(R (R Z7457 u16 16) u80 80),Z524⟩,⟨Z1406,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1406,Z1406⟩,⟨Z2206,(R Z5819 u103 103),Z2206,Z2206⟩,⟨(R u64 (R u24 Z2860 24) 64),(R Z6616 u104 104),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,(R Z6861 u104 104),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R (R Z4543 u60 60) u124 124),(R Z7773 u104 104),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5314 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),Z6090,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,Z7126,(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),Z4770,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,Z5457,Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3847,Z7348,(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),Z4922,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u38 38),(R (R Z5635 u60 60) u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u102 Z2763 102),Z6444,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z555,(R (R Z4180 u60 60) u124 124),(R (R Z7479 u16 16) u80 80),Z555⟩,⟨Z1441,(R (R Z5112 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2237,(R (R Z5854 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2953,Z6666,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R (R Z6940 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4633 u103 103),(R Z7809 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5341 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6128,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u102 Z283 102),Z3652,(R (R Z7188 u16 16) u80 80),(R u102 Z283 102)⟩,⟨Z1120,Z4803,Z1120,Z1120⟩,⟨Z1859,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z474,Z3885,(R (R Z7404 u16 16) u80 80),Z474⟩,⟨Z1344,(R (R (R Z4949 u20 20) u60 60) u124 124),Z1344,Z1344⟩,⟨Z2150,(R (R Z5695 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2796,Z6536,Z2796,Z2796⟩⟩,⟨⟨Z579,(R Z4260 u20 20),Z7535,Z579⟩,⟨(R u29 Z1476 29),(R Z5182 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2266 u60 60),Z5960,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3011,Z6746,Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3171 64),(R (R Z6791 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z613 u80 80),Z4378,Z7694,(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6012,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3467,Z7066,(R Z164 u20 20)⟩,⟨(R Z960 u20 20),(R (R Z4710 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1770,(R (R Z5393 u20 20) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2498 49),Z6178,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z323,Z3726,(R Z7269 u104 104),Z323⟩,⟨Z1192,(R (R Z4846 u60 60) u124 124),Z1192,Z1192⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5560 u103 103),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2651 u20 20),(R (R Z6343 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z506,Z4043,(R (R Z7442 u16 16) u80 80),Z506⟩,⟨Z1370,(R (R Z5018 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2183,(R (R Z5750 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u24 Z2847 24),Z6584,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3278 64),Z6846,Z35⟩,⟨(R Z695 u16 16),Z4462,(R Z7742 u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5291 u103 103) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6060,Z2329,Z2329⟩⟩,⟨⟨Z185,Z3547,Z7086,Z185⟩,⟨Z1018,Z4739,Z1018,Z1018⟩,⟨Z1820,(R Z5413 u20 20),Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6220,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z354,Z3799,(R (R Z7303 u16 16) u80 80),Z354⟩,⟨(R u24 Z1216 24),(R (R Z4895 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2002,(R Z5586 u127 127),Z2002,Z2002⟩,⟨Z2705,(R Z6418 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z539,(R Z4119 u127 127),(R (R (R Z7462 u16 16) u80 80) u104 104),Z539⟩,⟨Z1410,(R Z5075 u20 20),Z1410,Z1410⟩,⟨Z2212,(R (R Z5827 u103 103) u127 127),Z2212,Z2212⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6624 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z6872,(R u65 Z67 65)⟩,⟨Z768,(R Z4559 u103 103),Z7782,Z768⟩,⟨(R u93 Z1591 93),(R Z5321 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),Z6102,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z244,Z3632,Z7139,Z244⟩,⟨(R u93 Z1076 93),(R Z4784 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R Z5463 u127 127),Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z6266,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3854,Z7368,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1321,Z4932,Z1321,Z1321⟩,⟨Z2083,(R Z5649 u127 127),Z2083,Z2083⟩,⟨Z2771,Z6500,Z2771,Z2771⟩⟩,⟨⟨Z560,Z4203,Z7492,Z560⟩,⟨Z1447,Z5132,Z1447,Z1447⟩,⟨Z2241,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2241,Z2241⟩,⟨Z2978,Z6690,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3422,Z6950,(R u1 Z104 1)⟩,⟨(R Z906 u20 20),(R (R (R Z4640 u60 60) u103 103) u124 124),Z7821,(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5353 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6136,Z2435,Z2435⟩⟩,⟨⟨Z287,Z3684,(R (R (R Z7194 u16 16) u80 80) u104 104),Z287⟩,⟨Z1140,(R Z4812 u127 127),Z1140,Z1140⟩,⟨(R Z1866 u104 104),Z5521,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2591 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z483,Z3990,(R (R Z7408 u16 16) u80 80),Z483⟩,⟨Z1349,(R (R Z4963 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2156,(R Z5701 u127 127),Z2156,Z2156⟩,⟨Z2810,Z6544,Z2810,Z2810⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4282 u20 20) u103 103),Z7553,(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2272,(R (R Z5970 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3045,(R (R Z6764 u16 16) u80 80),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3206 u128 128),Z6813,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4390 u103 103),(R Z7707 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5253,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z172,Z3493,(R (R Z7072 u16 16) u80 80),Z172⟩,⟨Z969,(R (R Z4723 u60 60) u124 124),Z969,Z969⟩,⟨Z1789,(R Z5397 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z331,Z3737,Z7280,Z331⟩,⟨(R Z1196 u88 88),(R Z4858 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1978,(R Z5564 u103 103),Z1978,Z1978⟩,⟨Z2660,Z6362,Z2660,Z2660⟩⟩,⟨⟨Z510,Z4055,(R (R Z7447 u16 16) u80 80),Z510⟩,⟨Z1389,(R (R Z5039 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2187,(R Z5764 u103 103),Z2187,Z2187⟩,⟨Z2852,Z6594,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R Z3290 u60 60) 64),Z6851,(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4476,(R Z7746 u104 104),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),Z6068,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z189,Z3564,Z7092,Z189⟩,⟨Z1025,Z4747,Z1025,Z1025⟩,⟨Z1824,(R (R Z5417 u20 20) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2524 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3813,Z7310,Z360⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z4900 u127 127),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2038,(R (R Z5595 u60 60) u124 124),Z2038,Z2038⟩,⟨Z2731,Z6426,Z2731,Z2731⟩⟩,⟨⟨Z544,Z4151,(R (R (R Z7466 u16 16) u80 80) u104 104),Z544⟩,⟨Z1414,(R Z5084 u20 20),Z1414,Z1414⟩,⟨Z2217,(R (R Z5834 u103 103) u127 127),Z2217,Z2217⟩,⟨(R u113 Z2921 113),Z6638,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z6887,(R u65 Z71 65)⟩,⟨(R Z774 u80 80),(R (R Z4578 u60 60) u124 124),Z7794,(R Z774 u80 80)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R Z5329 u20 20),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u45 Z2385 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z269 u38 38),Z3639,Z7152,(R Z269 u38 38)⟩,⟨Z1091,(R Z4789 u20 20),Z1091,Z1091⟩,⟨Z1842,(R Z5486 u103 103),Z1842,Z1842⟩,⟨(R u113 Z2556 113),Z6276,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7384,(R u65 Z434 65)⟩,⟨Z1328,(R Z4937 u20 20),Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R Z5664 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2775,Z6508,Z2775,Z2775⟩⟩,⟨⟨Z564,Z4231,Z7517,Z564⟩,⟨Z1456,Z5146,Z1456,Z1456⟩,⟨Z2246,(R Z5868 u127 127),Z2246,Z2246⟩,⟨Z2991,Z6704,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z6986,(R u65 Z118 65)⟩,⟨Z924,(R (R Z4663 u60 60) u124 124),Z7840,Z924⟩,⟨Z1727,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1727,Z1727⟩,⟨(R (R Z2483 u80 80) u104 104),Z6144,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3694,(R (R Z7198 u16 16) u80 80),(R u102 Z291 102)⟩,⟨(R Z1145 u88 88),(R Z4818 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z5528,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2605 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z4011,(R (R (R Z7415 u16 16) u80 80) u104 104),Z491⟩,⟨Z1353,(R Z4971 u103 103),Z1353,Z1353⟩,⟨Z2160,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2160,Z2160⟩,⟨(R (R Z2834 u103 103) u127 127),Z6554,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z7597 u104 104),(R Z591 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5197 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,Z5980,Z2279,Z2279⟩,⟨(R Z3049 u124 124),Z6777,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3216 64),Z6833,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4415,Z7718,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z6034,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z176,Z3500,(R (R Z7076 u16 16) u80 80),Z176⟩,⟨Z979,(R (R (R Z4728 u60 60) u124 124) u127 127),Z979,Z979⟩,⟨Z1811,(R (R Z5402 u20 20) u127 127),Z1811,Z1811⟩,⟨(R u113 Z2511 113),Z6200,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3759,(R (R Z7294 u16 16) u80 80),Z343⟩,⟨Z1200,(R (R Z4865 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1983,Z5573,Z1983,Z1983⟩,⟨Z2667,Z6378,Z2667,Z2667⟩⟩,⟨⟨Z517,Z4075,(R (R (R Z7453 u16 16) u80 80) u104 104),Z517⟩,⟨Z1395,(R (R Z5051 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2194,(R (R Z5780 u60 60) u124 124),Z2194,Z2194⟩,⟨(R u24 Z2856 24),(R Z6606 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z6857 u104 104),(R u1 Z43 1)⟩,⟨Z724,(R (R Z4504 u60 60) u124 124),(R Z7769 u104 104),Z724⟩,⟨(R u29 Z1566 29),(R Z5309 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6078,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z193,Z3581,Z7105,Z193⟩,⟨Z1035,Z4764,Z1035,Z1035⟩,⟨Z1828,Z5427,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6244,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3824,Z7317,(R u24 Z369 24)⟩,⟨Z1278,(R Z4905 u20 20),Z1278,Z1278⟩,⟨Z2048,(R (R Z5614 u60 60) u124 124),Z2048,Z2048⟩,⟨(R Z2757 u38 38),Z6436,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z548,Z4174,(R (R Z7472 u16 16) u80 80),Z548⟩,⟨(R Z1434 u20 20),Z5091,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2230,(R (R Z5844 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u113 Z2934 113),Z6658,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R (R Z6932 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4584,(R Z7804 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5335 u20 20),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2395 45),Z6115,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z276,Z3645,Z7170,Z276⟩,⟨(R u24 Z1099 24),(R (R (R Z4796 u20 20) u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1852,(R (R Z5503 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6284,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3878,(R (R Z7400 u16 16) u80 80),Z459⟩,⟨Z1335,(R Z4945 u20 20),Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u102 Z2780 102),Z6520,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z569,(R Z4251 u127 127),Z7528,Z569⟩,⟨(R Z1463 u124 124),Z5173,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2253,Z5874,Z2253,Z2253⟩,⟨(R Z2995 u124 124),(R (R Z6733 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,(R (R Z7038 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z931,(R (R Z4683 u60 60) u124 124),Z931,Z931⟩,⟨Z1736,(R Z5369 u20 20),Z1736,Z1736⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6156,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z300,Z3712,Z7224,Z300⟩,⟨(R u24 Z1151 24),(R (R Z4823 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u102 Z1957 102),Z5535,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2615 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z497,Z4030,(R (R Z7434 u16 16) u80 80),Z497⟩,⟨Z1357,(R Z4983 u103 103),Z1357,Z1357⟩,⟨Z2170,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2170,Z2170⟩,⟨(R (R Z2838 u103 103) u127 127),Z6562,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z599,Z4318,Z7613,Z599⟩,⟨(R u93 Z1493 93),(R Z5206 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2291 u124 124),Z5992,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37149 ok37149)
