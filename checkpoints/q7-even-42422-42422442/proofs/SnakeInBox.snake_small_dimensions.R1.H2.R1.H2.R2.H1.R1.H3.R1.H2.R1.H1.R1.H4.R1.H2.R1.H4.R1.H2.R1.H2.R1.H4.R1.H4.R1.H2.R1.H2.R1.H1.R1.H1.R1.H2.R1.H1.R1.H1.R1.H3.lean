import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s23962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 9127198728) (lf 26940786663433) (lf 26940786663433)) (lf 14430134419) (lf 140203907735727)) (node (node (lf 92918464454791) (lf 138548935098396) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688749) (lf 134149948997646) (lf 62125695688749) (lf 62125695688749)) (lf 53332287348809) (lf 9372058511608756486326)) (node (node (lf 783713206245908614) (lf 1572928) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1405158271937314856) (lf 828753594659766310) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 1153045214564942040) (lf 3260681)) (node (node (lf 85837127663780156267462668) (lf 7822230229749414133804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117661167575174) (lf 130855172161606) (lf 117661167575174) (lf 117661167575174)) (lf 62129453998121) (lf 3457357))) (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8560262102494514708488) (lf 128104447402149) (lf 128104447402149)) (lf 121510599237781) (lf 62129722695729)) (node (node (lf 5033271307) (lf 105564391079976) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446929) (lf 90170020102166) (lf 62126769446929) (lf 62126769446929)) (lf 778323) (lf 2089087)) (node (node (lf 9731948680) (lf 131955757547606) (lf 9731948680) (lf 9731948680)) (node (lf 8389107757) (lf 140748629475366) (lf 8389107757) (lf 8389107757)) (lf 1925351) (lf 3178789)) (node (node (lf 6509813777) (lf 109963377180726) (lf 6509813777) (lf 6509813777)) (node (lf 12101532535098123517960) (lf 140753058660456) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1049465172316979368) (lf 3359067))) (node (node (node (lf 13221666949) (lf 6420241635954756255760) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9445624755439914237964) (lf 1417261) (lf 1417261)) (lf 65426915254295) (lf 16577880275)) (node (node (lf 112711552835723) (lf 139649520484396) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 135249997512726) (lf 134702591025317) (lf 134702591025317)) (lf 8389369941) (lf 70927023743041)) (node (node (lf 117110136283283) (lf 105563585773596) (lf 117110136283283) (lf 117110136283283)) (node (lf 70922862534705) (lf 14496235568) (lf 70922862534705) (lf 70922862534705)) (lf 16443580645) (lf 3522863)) (node (node (lf 99517145063557) (lf 139654083887216) (lf 99517145063557) (lf 99517145063557)) (lf 1663051) (lf 110016824881924623630630988) (lf 3211625))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 8560036925811680657422) (lf 26941189349415) (lf 26941189349415)) (lf 119311441649815) (lf 1135041811574325428)) (node (node (lf 25840603766799) (lf 1474612) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 8560118002699601379364) (lf 101717107859607) (lf 101717107859607)) (lf 6510338079) (lf 1157564759124345024)) (node (node (lf 84023517546408279781031942) (lf 7084324435803647606824) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289221) (lf 130854232637496) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3408193)) (node (node (lf 96218610196615) (lf 82472499068936) (lf 96218610196615) (lf 96218610196615)) (lf 1062970472097464516) (lf 9298240007368016167084) (lf 3195253)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 101164197019656) (lf 57727112241161) (lf 57727112241161)) (lf 64327135158341) (lf 9372026984762366017710)) (node (node (lf 110510650499205) (lf 95668115193886) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622097) (lf 9445777878926756741134) (lf 35737416622097) (lf 35737416622097)) (lf 1549291054346960968) (lf 70926889558125)) (node (node (lf 1140973581) (lf 117661166649416) (lf 1140973581) (lf 1140973581)) (node (lf 106115288703145) (lf 1153012772662280230) (lf 106115288703145) (lf 106115288703145)) (lf 140752589668568) (lf 3244301)) (node (node (lf 14765236364) (lf 131952938975276) (lf 14765236364) (lf 14765236364)) (node (lf 1646665) (lf 9445777909713082318918) (lf 1646665) (lf 1646665)) (lf 13282128667113555558440) (lf 3457359))) (node (node (node (lf 4630618117) (lf 139647641436176) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 6789140486433576091660) (lf 101716168319113) (lf 101716168319113)) (lf 121510330671253) (lf 13577380161132323242032)) (node (node (lf 111060205011083) (lf 1376296) (lf 111060205011083) (lf 111060205011083)) (node (lf 91882494649641645491159056) (lf 8560036930209727168534) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1827037) (lf 14093889002893577404510)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (node (lf 1581215) (lf 9445804913718660546598) (lf 1581215) (lf 1581215)) (lf 1876069) (lf 3309861)) (node (node (lf 6510092317) (lf 9371909865326282195008) (lf 6510092317) (lf 6510092317)) (node (lf 128107668906183) (lf 140753327095916) (lf 128107668906183) (lf 128107668906183)) (lf 7449976939) (lf 3318163))) (node (node (node (lf 1543577607) (lf 7084333429808762830864) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350157) (lf 81373390077966) (lf 33538393350157) (lf 33538393350157)) (lf 52232641372183) (lf 68727329169461)) (node (node (lf 95118293082253) (lf 112161863598126) (lf 95118293082253) (lf 95118293082253)) (node (lf 134152566636692) (lf 747687701318516772) (lf 134152566636692) (lf 134152566636692)) (lf 15101305037) (lf 70926889394241)) (node (node (lf 810733704834072708) (lf 6420223629252828135454) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17181450424) (lf 16375513136) (lf 17181450424) (lf 17181450424)) (lf 15906676933) (lf 3309873)) (node (node (lf 1026919682631073957) (lf 76974940848136) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 128656552321162) (lf 139104396091627) (lf 3342697))) (node (node (node (lf 11208417415) (lf 92369446043676) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 1044913185855242254) (lf 25841409253391) (lf 25841409253391)) (lf 135804653068487) (lf 69826975031351)) (node (node (lf 2080497675) (lf 112162400469046) (lf 2080497675) (lf 2080497675)) (node (lf 16577388711) (lf 8707755005684329529380) (lf 16577388711) (lf 16577388711)) (lf 778271) (lf 3187075)) (node (node (lf 118209782210711) (lf 7379517376979811090472) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026937276696404100) (lf 9076770962947600744504) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040927463) (lf 3195205)) (node (node (lf 127004935774343) (lf 738665108900970504) (lf 127004935774343) (lf 127004935774343)) (lf 1062970472097415308) (lf 9298240007367613317292) (lf 3277175)))) (node (node (node (node (lf 1204357) (lf 86871082516496) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 108860778528776) (lf 31338833158153) (lf 31338833158153)) (lf 64327403610133) (lf 1144045712696983726)) (node (node (lf 900799099506311300) (lf 117658348077086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055115281) (lf 9002839851673342902292) (lf 26941055115281) (lf 26941055115281)) (lf 1008925627905638600) (lf 114852565098911132447113276)) (node (node (lf 3288473615) (lf 116561923440716) (lf 3288473615) (lf 3288473615)) (node (lf 105565532881064) (lf 108862791794726) (lf 105565532881064) (lf 105565532881064)) (lf 942181) (lf 3162391)) (node (node (lf 10551960965571011592206) (lf 8855301942174068244526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745223) (lf 130856380121176) (lf 57730333745223) (lf 57730333745223)) (lf 132506789404841) (lf 3424599))) (node (node (node (lf 9463472261) (lf 6198817656675055681552) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 891789696731316236) (lf 828755251310133384) (lf 828755251310133384)) (lf 9003002018649834406036) (lf 141303419347177)) (node (node (lf 81000834017446539126980612) (lf 105564659515436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 1107967979624464406) (lf 64324987412517) (lf 64324987412517)) (lf 1827019) (lf 140204310388959)) (node (node (lf 1220629) (lf 2064508) (lf 1220629) (lf 1220629)) (node (lf 2089143) (lf 1044936275599491120) (lf 2089143) (lf 2089143)) (lf 7047258149) (lf 3227943)) (node (node (lf 1297089473536049168) (lf 139650862661696) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 119310502109321) (lf 140753863966836) (lf 119310502109321) (lf 119310502109321)) (lf 16040943819) (lf 3490145))) (node (node (node (lf 2617368583) (lf 9371729694952907980816) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 9076473702282449567758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 103367511432038939215052822) (lf 139104664576213)) (node (node (lf 112710479093893) (lf 1425454) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508531) (lf 8560036937906308562980) (lf 65424767508531) (lf 65424767508531)) (lf 16980353237) (lf 141304359002353)) (node (node (lf 954862087519248516) (lf 8855220868584682405918) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11953940561512800755716) (lf 1153049056546455600) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15369543845) (lf 3211577)) (node (node (lf 1368103) (lf 639585917098639368) (lf 1368103) (lf 1368103)) (lf 12249052438445024641036) (lf 139104396091621) (lf 3342701))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 108861181181966) (lf 11745419407) (lf 11745419407)) (lf 8191327264458147414166) (lf 113039213249465437307715638)) (node (node (lf 87420906365067) (lf 138550679928886) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515577) (lf 129753378816036) (lf 1515577) (lf 1515577)) (lf 15101321375) (lf 3416479)) (node (node (lf 963870386419851410) (lf 105564391079976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 6912811079) (lf 129755526299716) (lf 6912811079) (lf 6912811079)) (lf 16577847527) (lf 3227975)) (node (node (lf 1035927981128999046) (lf 8560027915313891016712) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1504262754990112782) (lf 8523751535) (lf 3187075)))) (node (node (node (node (lf 80273610948740) (lf 98965710602256) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728186064937) (lf 130851011411976) (lf 57728186064937) (lf 57728186064937)) (lf 102762974726248130400632852) (lf 62129856946225)) (node (node (lf 900812294115631236) (lf 139648580960286) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62125695672337) (lf 127553281785876) (lf 62125695672337) (lf 62125695672337)) (lf 123159866671304) (lf 140754468897004)) (node (node (lf 3288473609) (lf 139651667968076) (lf 3288473609) (lf 3288473609)) (node (lf 4362575901) (lf 129753513033766) (lf 4362575901) (lf 4362575901)) (lf 1594336947366314084) (lf 3359007)) (node (node (lf 2080612369) (lf 105565196386356) (lf 2080612369) (lf 2080612369)) (node (lf 48933166948361) (lf 129757942218856) (lf 48933166948361) (lf 48933166948361)) (lf 128108474212521) (lf 3211609))) (node (node (node (lf 10000375941) (lf 6420223621556246741008) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962452104) (lf 8707691942095406694412) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1761367) (lf 140753663525096)) (node (node (lf 95117487743115) (lf 117659287601196) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 108861718052886) (lf 64325255864341) (lf 64325255864341)) (lf 6510321741) (lf 70927023841393)) (node (node (lf 10182981059645083369476) (lf 7084306414808068325404) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 972886377069330480) (lf 1581121) (lf 1581121)) (lf 7852564549) (lf 3195179)) (node (node (lf 10773348927599370608644) (lf 131956428636256) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 972888033719779464) (lf 9445831971600308535400) (lf 972888033719779464) (lf 972888033719779464)) (lf 68727060930637) (lf 3228003))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (node (lf 129753983254668) (lf 8560027918612425900046) (lf 129753983254668) (lf 129753983254668)) (lf 122610110881991) (lf 1135041812513980596)) (node (node (lf 7526974222789667537028) (lf 109963242962996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 11006246948) (lf 30239992635415) (lf 30239992635415)) (lf 16980353181) (lf 141304224686305)) (node (node (lf 10256777031044682629126) (lf 109961766567966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840344261) (lf 9445624779629170049080) (lf 125907840344261) (lf 125907840344261)) (lf 7047274567) (lf 3473723)) (node (node (lf 10847144907794660253702) (lf 81372987424776) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 130305886871693) (lf 132507057627309) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130853629116558) (lf 118756785979406) (lf 130853629116558) (lf 130853629116558)) (lf 9076798001593970114710) (lf 1144050111280365750)) (node (node (lf 96217938927759) (lf 116561118134336) (lf 96217938927759) (lf 96217938927759)) (node (lf 11511056563710617616424) (lf 140748495257636) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 8657838169) (lf 3383707)) (node (node (lf 237595) (lf 139649252048936) (lf 237595) (lf 237595)) (node (lf 127008023060679) (lf 140750642741316) (lf 127008023060679) (lf 127008023060679)) (lf 16577781927) (lf 3375433)) (node (node (lf 31338833174565) (lf 91268592222216) (lf 31338833174565) (lf 31338833174565)) (lf 14430150867) (lf 8523735087) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 972852292208689160) (lf 57727649128487) (lf 57727649128487)) (lf 16309182611) (lf 140203773485231)) (node (node (lf 110510650499207) (lf 139648446742556) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622121) (lf 135249460641806) (lf 35737416622121) (lf 35737416622121)) (lf 12691792317210438565960) (lf 1024123)) (node (node (lf 783713206178758790) (lf 138551351017536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106115288719541) (lf 11140464678) (lf 106115288719541) (lf 106115288719541)) (lf 123709958095064) (lf 3293449)) (node (node (lf 10537304204) (lf 8855301941074556616748) (lf 10537304204) (lf 10537304204)) (node (lf 126457260597382) (lf 134153707094086) (lf 126457260597382) (lf 126457260597382)) (lf 13282160193960349040712) (lf 3490125))) (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 9076842994153359736840) (lf 101716168335497) (lf 101716168335497)) (lf 134704738771141) (lf 70926084186161)) (node (node (lf 9597722763) (lf 109962437656616) (lf 9597722763) (lf 9597722763)) (node (lf 91880723694654925561987088) (lf 8560027923010472411158) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 778315) (lf 70927023792239)) (node (node (lf 9731932296) (lf 1753174) (lf 9731932296) (lf 9731932296)) (node (lf 8389107741) (lf 8560262118987189125158) (lf 8389107741) (lf 8389107741)) (lf 1990887) (lf 3195173)) (node (node (lf 6510092319) (lf 138550679928886) (lf 6510092319) (lf 6510092319)) (node (lf 119310502125765) (lf 130857722298476) (lf 119310502125765) (lf 119310502125765)) (lf 1080992019110232232) (lf 3391835))) (node (node (node (lf 13221798021) (lf 7084324422609508073488) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 127552744914956) (lf 26941055131661) (lf 26941055131661)) (lf 65426781003847) (lf 135256306770130)) (node (node (lf 86321394720901) (lf 100067235512366) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025301) (lf 140747555733526) (lf 134702591025301) (lf 134702591025301)) (lf 8389369933) (lf 70927023611969)) (node (node (lf 99516339626117) (lf 109961632350236) (lf 99516339626117) (lf 99516339626117)) (node (lf 8657575993) (lf 15570108464) (lf 8657575993) (lf 8657575993)) (lf 15638241477) (lf 3178801)) (node (node (lf 99517413499013) (lf 139654889193596) (lf 99517413499013) (lf 99517413499013)) (lf 630859) (lf 110016824881924623630630956) (lf 3228009))) (node (node (node (lf 10134610055) (lf 138548129792016) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 9445480641351349747726) (lf 26941189316623) (lf 26941189316623)) (lf 135804250415255) (lf 2023543)) (node (node (lf 2080514063) (lf 139650057355316) (lf 2080514063) (lf 2080514063)) (node (lf 135802102669479) (lf 8707691955289546227748) (lf 135802102669479) (lf 135802102669479)) (lf 778327) (lf 1157564759124213952)) (node (node (lf 118208171532435) (lf 94569274638376) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276964864197) (lf 134152767569976) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7986798663) (lf 3522881)) (node (node (lf 127005338443943) (lf 7969669054559328321544) (lf 127005338443943) (lf 127005338443943)) (lf 990904631520952460) (lf 8855504637150434525356) (lf 3342709)))) (node (node (node (node (lf 1161938600137375748) (lf 3539327) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31339370061861) (lf 8560117987306438590472) (lf 31339370061861) (lf 31339370061861)) (lf 46734814781461) (lf 1080995317913796782)) (node (node (lf 110512261111941) (lf 105563719991326) (lf 110512261111941) (lf 110512261111941)) (node (lf 62126769446959) (lf 9445804900524521013262) (lf 62126769446959) (lf 62126769446959)) (lf 123709622509781) (lf 114852675792889672658419804)) (node (node (lf 26939175854093) (lf 1638472) (lf 26939175854093) (lf 26939175854093)) (node (lf 105565532897460) (lf 101166210285606) (lf 105565532897460) (lf 105565532897460)) (lf 140752589652184) (lf 3244303)) (node (node (lf 120956816359564) (lf 100067235512366) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933166964805) (lf 9445831952908610863174) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960348811304) (lf 3539279))) (node (node (node (lf 2483200005) (lf 6198808649475800924176) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 7305649320498383061004) (lf 128105521160357) (lf 128105521160357)) (lf 134705007206549) (lf 132507192107241)) (node (node (lf 1155085) (lf 95669054717996) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645356941328) (lf 891795194289455126) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1810643) (lf 14093884496544902529118)) (node (node (lf 14161191059) (lf 1966192) (lf 14161191059) (lf 14161191059)) (node (lf 2089153) (lf 891813885987192880) (lf 2089153) (lf 2089153)) (lf 7315726437) (lf 3326245)) (node (node (lf 6510092305) (lf 123158187999296) (lf 6510092305) (lf 6510092305)) (node (lf 119310502125705) (lf 134156391448686) (lf 119310502125705) (lf 119310502125705)) (lf 7315742795) (lf 3375457))) (node (node (node (lf 2617319431) (lf 8855220860888101011472) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 7305586271203111387150) (lf 59926672416781) (lf 59926672416781)) (lf 65426780905495) (lf 13724936101522781798484)) (node (node (lf 112710479126669) (lf 116559910174766) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098979476296204436) (lf 6789149506826970382372) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16980386013) (lf 70926084087873)) (node (node (lf 954848892909928580) (lf 7084306415907579953182) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 16509747248) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3424565)) (node (node (lf 1026915284316102788) (lf 8707493781512778776584) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1679437) (lf 132507057873101) (lf 3195245))) (node (node (node (lf 13355901063) (lf 94568469331996) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 1152999578522746894) (lf 61026049777679) (lf 61026049777679)) (lf 122609976533143) (lf 13798732086116386390102)) (node (node (lf 2080497671) (lf 117659958689846) (lf 2080497671) (lf 2080497671)) (node (lf 16577388695) (lf 9445624768634053771300) (lf 16577388695) (lf 16577388695)) (lf 8523603999) (lf 3195139)) (node (node (lf 118209782145159) (lf 100066832859176) (lf 118209782145159) (lf 118209782145159)) (node (lf 1026937276964839556) (lf 108864805060676) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16577798375) (lf 3293509)) (node (node (lf 819750800968704134) (lf 6789140484234552836104) (lf 819750800968704134) (lf 819750800968704134)) (lf 7449665551) (lf 1957999) (lf 3309943)))) (node (node (node (node (lf 1138823) (lf 92368640737296) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 118756383326216) (lf 57728185999397) (lf 57728185999397)) (lf 51132995510293) (lf 1974385)) (node (node (lf 7379454313395251101828) (lf 131951999451166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62125695672361) (lf 107762072190996) (lf 62125695672361) (lf 62125695672361)) (lf 123159866687700) (lf 141304224719085)) (node (node (lf 1140957193) (lf 117661435084876) (lf 1140957193) (lf 1140957193)) (node (lf 11585104750432842235930) (lf 9445624769733565399078) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 876647) (lf 3277079)) (node (node (lf 10671546511) (lf 105564793733166) (lf 10671546511) (lf 10671546511)) (node (lf 48933166964745) (lf 134154915053656) (lf 48933166964745) (lf 48933166964745)) (lf 128108608430249) (lf 3473751))) (node (node (node (lf 10000343173) (lf 9297870661063897497616) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468516) (lf 9395634188) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9002984002601856041108) (lf 132507124990184)) (node (node (lf 81000834017453136398098442) (lf 109962706092076) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538930286613) (lf 101165136543766) (lf 33538930286613) (lf 33538930286613)) (lf 1728715) (lf 17114783983)) (node (node (lf 46732801122323) (lf 2080894) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433759) (lf 1062950674377408560) (lf 1433759) (lf 1433759)) (lf 7852630117) (lf 3260711)) (node (node (lf 10773348927599370633253) (lf 9298113888429124780108) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 128106595131529) (lf 140753998184566) (lf 128106595131529) (lf 128106595131529)) (lf 130857723322570) (lf 3514795))) (node (node (node (lf 4764852231) (lf 98965710602256) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 6125057700878335901710) (lf 130303739076749) (lf 130303739076749)) (lf 119311441748167) (lf 139104664461525)) (node (node (lf 112711552835717) (lf 138550143057966) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 9445480653445977653284) (lf 31339772698647) (lf 31339772698647)) (lf 14832803997) (lf 141304359002337)) (node (node (lf 1237015) (lf 95668115193886) (lf 1237015) (lf 1237015)) (node (lf 11953940565910847266820) (lf 1153052355081388080) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1892455) (lf 3277113)) (node (node (lf 30239724216359) (lf 78074452492296) (lf 30239724216359) (lf 30239724216359)) (lf 12249124504285601153036) (lf 132507057823949) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 105563585773596) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 7969885230639977381902) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061571222) (lf 140204310421719)) (node (node (lf 96216999387275) (lf 139650191573046) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953558581) (lf 130852890460196) (lf 35737953558581) (lf 35737953558581)) (lf 14967038111) (lf 3482023)) (node (node (lf 963870385950048390) (lf 7896107275837910876200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4899528711) (lf 130855037943876) (lf 4899528711) (lf 4899528711)) (lf 16040911047) (lf 3260743)) (node (node (lf 1035927981531652230) (lf 747672308155727880) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1504262754990080014) (lf 69826572574767) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 134149546344456) (lf 57727649128457) (lf 57727649128457)) (lf 119311307530437) (lf 70926084202601)) (node (node (lf 1138699) (lf 94569274638376) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 129752305074196) (lf 35737416572945) (lf 35737416572945)) (lf 778333) (lf 140754468896988)) (node (node (lf 79724190736521) (lf 1736788) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389140541) (lf 130853024677926) (lf 8389140541) (lf 8389140541)) (lf 1892581) (lf 3490079)) (node (node (lf 4362330141) (lf 116560312827956) (lf 4362330141) (lf 4362330141)) (node (lf 57729259970569) (lf 130857453863016) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081) (lf 3277145))) (node (node (node (lf 11074117765) (lf 7084306408210998558736) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 107761535320076) (lf 3154485291) (lf 3154485291)) (lf 48934106587207) (lf 1990771)) (node (node (lf 112709673787531) (lf 131952938975276) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 118757322850326) (lf 64324987297813) (lf 64324987297813)) (lf 8389402717) (lf 70927023841377)) (node (node (lf 10182981059645553156100) (lf 92369446043676) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222010417) (lf 1062958370958917680) (lf 35738222010417) (lf 35738222010417)) (lf 7852564517) (lf 3391789)) (node (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (lf 1044945627757707400) (lf 68727060930605) (lf 3309923))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (node (lf 15839109260) (lf 747675606690611214) (lf 15839109260) (lf 15839109260)) (lf 135804653084887) (lf 1135041812513849524)) (node (node (lf 7527046280383705464964) (lf 112162266251316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 1044925280483147812) (lf 65424633159703) (lf 65424633159703)) (lf 6510338135) (lf 141304224686273)) (node (node (lf 10256777044239291965458) (lf 117658348077086) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 112713432342661) (lf 118759604551736) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3506491)) (node (node (lf 10847144912192706764806) (lf 6124994647185017716744) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 130306960629957) (lf 130307497500845) (lf 3408241))) (node (node (node (lf 9740205152082650513412) (lf 123155772080156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189365801) (lf 127552879132686) (lf 26941189365801) (lf 26941189365801)) (lf 1777753) (lf 1144050111280234678)) (node (node (lf 711647915559436422) (lf 117660629778496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11511056563710617616424) (lf 8560262117887677497380) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 12987084341976450695256) (lf 3178761)) (node (node (lf 253979) (lf 7084333445201925619756) (lf 253979) (lf 253979)) (node (lf 118210990497927) (lf 118760544075846) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959) (lf 3408201)) (node (node (lf 22542605918217) (lf 7969741112153366380552) (lf 22542605918217) (lf 22542605918217)) (lf 16309199059) (lf 110621361578709332567834670) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 1044909887320358920) (lf 31338833174537) (lf 31338833174537)) (lf 1089988771796639890) (lf 140203773452463)) (node (node (lf 110512261111943) (lf 92369580261406) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189333009) (lf 140747018862606) (lf 26941189333009) (lf 26941189333009)) (lf 1549287205854937160) (lf 1040507)) (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (node (lf 101717107974313) (lf 1044926379994775590) (lf 101717107974313) (lf 101717107974313)) (lf 1153045214564942040) (lf 3326217)) (node (node (lf 120956816359564) (lf 105564659515436) (lf 120956816359564) (lf 120956816359564)) (node (lf 1035945575462789254) (lf 135253218738246) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13282160193960349040680) (lf 3359055))) (node (node (node (lf 1409392645) (lf 131951059927056) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 78074720927756) (lf 128105521160359) (lf 128105521160359)) (lf 119311307415701) (lf 70926084153393)) (node (node (lf 13624254603) (lf 116559507521576) (lf 13624254603) (lf 13624254603)) (node (lf 91882494582086001678942224) (lf 7305658333195195957270) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 680011) (lf 14093889002893577470062)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (node (lf 1581239) (lf 9076843010646034153510) (lf 1581239) (lf 1581239)) (lf 1990891) (lf 3227941)) (node (node (lf 4362313745) (lf 116561118134336) (lf 4362313745) (lf 4362313745)) (node (lf 128106595147973) (lf 134156257230956) (lf 128106595147973) (lf 128106595147973)) (lf 1080992018976014504) (lf 3440987))) (node (node (node (lf 1105927) (lf 8855211853688846254096) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 129751768203276) (lf 26941055082509) (lf 26941055082509)) (lf 65426781003799) (lf 2007157)) (node (node (lf 95117487743109) (lf 105564793733166) (lf 95117487743109) (lf 95117487743109)) (node (lf 101167217803412) (lf 9076770944255903072278) (lf 101167217803412) (lf 101167217803412)) (lf 8389369885) (lf 70926889525345)) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 8657575985) (lf 15838576688) (lf 8657575985) (lf 8657575985)) (lf 15638241445) (lf 3211569)) (node (node (lf 125906229502117) (lf 11006148635) (lf 125906229502117) (lf 125906229502117)) (lf 15772262603) (lf 110016382146554406048989228) (lf 3260777))) (node (node (node (lf 11208351879) (lf 139647641436176) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 9529851918) (lf 61026184060967) (lf 61026184060967)) (lf 135804116164807) (lf 69826975260727)) (node (node (lf 3154255887) (lf 105565330604086) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669463) (lf 107763145932836) (lf 135802102669463) (lf 135802102669463)) (lf 8523604055) (lf 1157564758318907584)) (node (node (lf 118209782145171) (lf 7084333443002902364200) (lf 118209782145171) (lf 118209782145171)) (node (lf 954875284611965060) (lf 135252279214136) (lf 954875284611965060) (lf 954875284611965060)) (lf 7986798631) (lf 3547567)) (node (node (lf 100616656707719) (lf 8559964864919107715080) (lf 100616656707719) (lf 100616656707719)) (lf 1062962225558880396) (lf 9298240007368015970476) (lf 3162487)))) (node (node (node (node (lf 1106053) (lf 3342721) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 107761266884616) (lf 26940786647049) (lf 26940786647049)) (lf 64327403610181) (lf 1144046262788374702)) (node (node (lf 110512261177481) (lf 109961766567966) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688721) (lf 90169885884436) (lf 62125695688721) (lf 62125695688721)) (lf 123709622509769) (lf 114852675792889672658419772)) (node (node (lf 1140973577) (lf 138551887888456) (lf 1140973577) (lf 1140973577)) (node (lf 101717040857256) (lf 8560118003799113007142) (lf 101717040857256) (lf 101717040857256)) (lf 843877) (lf 3195157)) (node (node (lf 1302559) (lf 7527136368864564609070) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 127557845188696) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960214593576) (lf 3391829))) (node (node (node (lf 4630683653) (lf 7379400270195359711248) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 90169349013516) (lf 128104447385737) (lf 128104447385737)) (lf 134704470204565) (lf 141303419363565)) (node (node (lf 42333143965709) (lf 98967589650476) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 10066722838) (lf 3691421747) (lf 3691421747)) (lf 1810635) (lf 141304358953199)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (node (lf 1499311) (lf 12348489776) (lf 1499311) (lf 1499311)) (lf 7852597349) (lf 3162407)) (node (node (lf 1297071879068286992) (lf 131954281152576) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 128106595147913) (lf 135255903092846) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 3408225))) (node (node (node (lf 4764803079) (lf 95667175669776) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 82472901722126) (lf 59926403915789) (lf 59926403915789)) (lf 103367511432038939215151126) (lf 13724936101522781798452)) (node (node (lf 112711552868493) (lf 117659421818926) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 91270471270436) (lf 1499191) (lf 1499191)) (lf 15101304989) (lf 14167680482238421401664)) (node (node (lf 954862087519248530) (lf 92369580261406) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 46734412161093) (lf 17180917808) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3506485)) (node (node (lf 1026919682362613892) (lf 6051171642093026263048) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 59928551661581) (lf 139104127639757) (lf 3244397))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842871013457958) (lf 101164599672846) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 135804116066455) (lf 13798732086116386390070)) (node (node (lf 3154370575) (lf 131953610063926) (lf 3154370575) (lf 3154370575)) (node (lf 135801968320663) (lf 118758262374436) (lf 135801968320663) (lf 135801968320663)) (lf 15101321431) (lf 3285391)) (node (node (lf 819742003734659206) (lf 7379562412976084877352) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630279) (lf 118760409858116) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 3162439)) (node (node (lf 1035927981531660455) (lf 90169080578056) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1504262754990112838) (lf 69826572574827) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 94567664025616) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 127552476479496) (lf 57727112224777) (lf 57727112224777)) (lf 64327135043605) (lf 62129856946281)) (node (node (lf 900812293645844612) (lf 1294366) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605713) (lf 108861583835156) (lf 35737416605713) (lf 35737416605713)) (lf 119311374647496) (lf 141304224653533)) (node (node (lf 26939175837705) (lf 1671244) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362575925) (lf 118758396592166) (lf 4362575925) (lf 4362575925)) (lf 942183) (lf 3326231)) (node (node (lf 122606218043535) (lf 117659421818926) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 135254426697816) (lf 57729259986953) (lf 57729259986953)) (lf 132506789388489) (lf 3490135))) (node (node (node (lf 11074084997) (lf 9371657637358869921808) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 7305739392490930634764) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9003002017000365523092) (lf 140753663541484)) (node (node (lf 81000834017453136398098436) (lf 112161729380396) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638464533) (lf 9445561710542689075222) (lf 31339638464533) (lf 31339638464533)) (lf 122060556353738) (lf 1153061708850118878)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (node (lf 2089135) (lf 13153894448) (lf 2089135) (lf 2089135)) (lf 7315693637) (lf 3309863)) (node (node (lf 10773348923201055662084) (lf 138552693194836) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 128107668906121) (lf 9076897081329353392216) (lf 128107668906121) (lf 128107668906121)) (lf 1941613) (lf 3162467))) (node (node (node (lf 2617434119) (lf 8855301925681393827856) (lf 2617434119) (lf 2617434119)) (node (lf 11611177100) (lf 738668407435853838) (lf 11611177100) (lf 11611177100)) (lf 135804250415315) (lf 139104664330421)) (node (node (lf 112711552966797) (lf 139649654702126) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 828752495148138532) (lf 65424767508519) (lf 65424767508519)) (lf 16980353229) (lf 141304358904033)) (node (node (lf 47832447049751) (lf 9297942726354516951070) (lf 47832447049751) (lf 47832447049751)) (node (lf 11953940565911115702276) (lf 107764488110136) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7449944167) (lf 3309881)) (node (node (lf 10846928735012546469894) (lf 8559928836122088685576) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 130305886871749) (lf 139104396091597) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 109961632350236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 9076689875064563744782) (lf 131403384938639) (lf 131403384938639)) (lf 9076770979996205891734) (lf 135805995245751)) (node (node (lf 87420906365063) (lf 109964048269376) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953558569) (lf 134151425392676) (lf 35737953558569) (lf 35737953558569)) (lf 1144037465621446814) (lf 3514795)) (node (node (lf 963870386419851398) (lf 109962437656616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5839052807) (lf 134153572876356) (lf 5839052807) (lf 5839052807)) (lf 16040911015) (lf 3293511)) (node (node (lf 1384489) (lf 6789149491433807593480) (lf 1384489) (lf 1384489)) (lf 12322920488879004368910) (lf 7584210991) (lf 3375485)))) (node (node (node (node (lf 872488965) (lf 105562780467216) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 135249057988616) (lf 57728185999369) (lf 57728185999369)) (lf 117112149942421) (lf 62129856913457)) (node (node (lf 1006739467) (lf 95668786282536) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 140747421515796) (lf 62126769446953) (lf 62126769446953)) (lf 761931) (lf 140754468831452)) (node (node (lf 79724123619464) (lf 138552693194836) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094074925) (lf 134151559610406) (lf 4094074925) (lf 4094074925)) (lf 1925349) (lf 3178785)) (node (node (lf 6509813789) (lf 131953475846196) (lf 6509813789) (lf 6509813789)) (node (lf 57730333745161) (lf 134155988795496) (lf 57730333745161) (lf 57730333745161)) (lf 1080992019110461640) (lf 3293529))) (node (node (node (lf 13221601413) (lf 7379454313390888255504) (lf 13221601413) (lf 13221601413)) (node (lf 7181000715) (lf 108861046964236) (lf 7181000715) (lf 7181000715)) (lf 65426915254343) (lf 7986913395)) (node (node (lf 95118293049483) (lf 1409068) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 127553416003606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321693) (lf 70927023841345)) (node (node (lf 99516339626131) (lf 9297933718055750565916) (lf 99516339626131) (lf 99516339626131)) (node (lf 70922862567473) (lf 1107994367903711280) (lf 70922862567473) (lf 70922862567473)) (lf 6778560549) (lf 3457325)) (node (node (lf 95119098552453) (lf 139653010145376) (lf 95119098552453) (lf 95119098552453)) (lf 1044953874296258696) (lf 62129722466349) (lf 3342691))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (node (lf 129753983254668) (lf 7305658328797149446158) (lf 129753983254668) (lf 129753983254668)) (lf 122610110881943) (lf 1103514964915290292)) (node (node (lf 7527046286980775231620) (lf 116560312827956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639143) (lf 1153011673150652452) (lf 12416639143) (lf 12416639143)) (lf 794719) (lf 141304224555201)) (node (node (lf 10256777044238822162438) (lf 131951999451166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377215173) (lf 127555697705016) (lf 125908377215173) (lf 125908377215173)) (lf 7986864231) (lf 3522875)) (node (node (lf 10847144912193109417990) (lf 7231799291609604079624) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 121509793800333) (lf 139104127393965) (lf 3457393))) (node (node (node (lf 9740205152083120300038) (lf 131951865233436) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 35737416622125) (lf 129751902421006) (lf 35737416622125) (lf 35737416622125)) (lf 53332287348821) (lf 1112522164304265398)) (node (node (lf 783705509597364358) (lf 123158187999296) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1405154423445291048) (lf 9076843009546522525732) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 141302345490649) (lf 3211529)) (node (node (lf 1286173) (lf 8855220876281263800364) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 127556637229126) (lf 127007083520135) (lf 127007083520135)) (lf 1908841) (lf 3375437)) (node (node (lf 57727112241189) (lf 8560036922513145774088) (lf 57727112241189) (lf 57727112241189)) (lf 14295916691) (lf 132507192090799) (lf 3473789))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 1071931485487235080) (lf 57728185999399) (lf 57728185999399)) (lf 1744981) (lf 1144046262788374758)) (node (node (lf 92918464454789) (lf 94568603549726) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688745) (lf 9076770939857856561166) (lf 62125695688745) (lf 62125695688745)) (lf 1549291054346977352) (lf 2072701)) (node (node (lf 9346855575561) (lf 116561655005256) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719529) (lf 1071947978161651750) (lf 106115288719529) (lf 106115288719529)) (lf 140752589668572) (lf 3195149)) (node (node (lf 14765236372) (lf 112161729380396) (lf 14765236372) (lf 14765236372)) (node (lf 126458200121478) (lf 140750776959046) (lf 126458200121478) (lf 126458200121478)) (lf 108807456308923179341512744) (lf 3408207))) (node (node (node (lf 2483134469) (lf 1179664) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 8707502790911056789516) (lf 128104447402121) (lf 128104447402121)) (lf 134704738771093) (lf 13577380161132323242088)) (node (node (lf 13624270987) (lf 117659019165736) (lf 13624270987) (lf 13624270987)) (node (lf 91882494649641645491191824) (lf 91269531746326) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 104576584825608356753915930) (lf 14093889002893577470046)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (node (lf 1581231) (lf 9445777892120896274470) (lf 1581231) (lf 1581231)) (lf 133056612319460) (lf 3260709)) (node (node (lf 6509797393) (lf 117660629778496) (lf 6509797393) (lf 6509797393)) (node (lf 110514274869385) (lf 135255768875116) (lf 110514274869385) (lf 110514274869385)) (lf 1925227) (lf 3490139))) (node (node (node (lf 1006706695) (lf 94567664025616) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 140746884644876) (lf 59926672416805) (lf 59926672416805)) (lf 65427317907527) (lf 68727329300533)) (node (node (lf 112709673787525) (lf 109962840309806) (lf 112709673787525) (lf 112709673787525)) (node (lf 134152768102564) (lf 9445840933719586553878) (lf 134152768102564) (lf 134152768102564)) (lf 15101305045) (lf 70926889525313)) (node (node (lf 117110136348821) (lf 139648446742556) (lf 117110136348821) (lf 117110136348821)) (node (lf 11806492703664571351088) (lf 15972810800) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16443613413) (lf 3244337)) (node (node (lf 810742502202318980) (lf 11006861348) (lf 810742502202318980) (lf 810742502202318980)) (lf 13758980235) (lf 110016824881924623227781164) (lf 3309929))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 972855590743572494) (lf 61026184060943) (lf 61026184060943)) (lf 118211661586583) (lf 65428660084791)) (node (node (lf 25840603750411) (lf 109963377180726) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282290327) (lf 108862657576996) (lf 12282290327) (lf 12282290327)) (lf 1040479) (lf 3162371)) (node (node (lf 118208171532423) (lf 8855220874082240544808) (lf 118208171532423) (lf 118208171532423)) (node (lf 1026932878649892996) (lf 140749837434936) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 6912794663) (lf 3178821)) (node (node (lf 127005875314855) (lf 6125057697579801018376) (lf 127005875314855) (lf 127005875314855)) (lf 1062970472097464460) (lf 9298226494919463764140) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 85771570872336) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 9076680864566774104072) (lf 57727649128485) (lf 57727649128485)) (lf 48933972254741) (lf 1144046262788341934)) (node (node (lf 756683911430455428) (lf 116558836432926) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416605737) (lf 101165002326036) (lf 35737416605737) (lf 35737416605737)) (lf 123709622493385) (lf 114852675792889672121417788)) (node (node (lf 26939175854089) (lf 139651399532616) (lf 26939175854089) (lf 26939175854089)) (node (lf 105565532897448) (lf 107763280150566) (lf 105565532897448) (lf 105565532897448)) (lf 876645) (lf 3277077)) (node (node (lf 2080563215) (lf 7822284274044454305838) (lf 2080563215) (lf 2080563215)) (node (lf 40136939708425) (lf 129756868477016) (lf 40136939708425) (lf 40136939708425)) (lf 132506789404873) (lf 3424597))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 828739301008605196) (lf 128105521160329) (lf 128105521160329)) (lf 8117540287063797563540) (lf 141303419363561)) (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 972859988790083606) (lf 1482805) (lf 1482805)) (lf 1827027) (lf 17249067247)) (node (node (lf 115458788458643) (lf 139654083887216) (lf 115458788458643) (lf 115458788458643)) (node (lf 1499295) (lf 972878680487821360) (lf 1499295) (lf 1499295)) (lf 7047258181) (lf 3211559)) (node (node (lf 1297089471254331408) (lf 138551351017536) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 128107668906181) (lf 140753461313646) (lf 128107668906181) (lf 128107668906181)) (lf 15906726091) (lf 3473761))) (node (node (node (lf 1543626759) (lf 9297942718657935556624) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 7969669057857863204878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 103367511405016791359471638) (lf 13724904574675183108148)) (node (node (lf 95118293049477) (lf 131953073193006) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796967) (lf 7969741127546529169444) (lf 31339772796967) (lf 31339772796967)) (lf 14832804045) (lf 14167680482237615964224)) (node (node (lf 954862087049461892) (lf 7084333437505344225310) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11953868503918762827780) (lf 1108004263508508720) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16443547813) (lf 3178809)) (node (node (lf 1026919682631049348) (lf 6124958618387998687240) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12249124504285601153092) (lf 130307900154029) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 98966515908636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328842871013457934) (lf 107761669537806) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 9076798002144061571270) (lf 13798700558169410289718)) (node (node (lf 81604190059559036492267526) (lf 1490998) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1107986675685179542) (lf 127554355527716) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 17114603743) (lf 3350935)) (node (node (lf 963857191810515078) (lf 8855301938875533361192) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5839069255) (lf 127556503011396) (lf 5839069255) (lf 5839069255)) (lf 15638257831) (lf 3211591)) (node (node (lf 1035923583082487942) (lf 7969732104954111623176) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1504262753647902734) (lf 7584211051) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 95667175669776) (lf 1204363) (lf 1204363)) (node (lf 31339370061833) (lf 129751499767816) (lf 31339370061833) (lf 31339370061833)) (lf 102762089264516544363790356) (lf 70926084202605)) (node (node (lf 900812294115631238) (lf 138549069316126) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62126769446957) (lf 9445624759837960749076) (lf 62126769446957) (lf 62126769446957)) (lf 123159866687688) (lf 1153060609204256988)) (node (node (lf 3288473613) (lf 138552156323916) (lf 3288473613) (lf 3288473613)) (node (lf 4362575917) (lf 127554489745446) (lf 4362575917) (lf 4362575917)) (lf 942187) (lf 3490077)) (node (node (lf 122056462221454) (lf 131953073193006) (lf 122056462221454) (lf 122056462221454)) (node (lf 57730333745221) (lf 140751984918616) (lf 57730333745221) (lf 57730333745221)) (lf 132506789388457) (lf 3178841))) (node (node (node (lf 13221568645) (lf 6346436645261274316816) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 101164465455116) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9003002018649834291348) (lf 140753663541480)) (node (node (lf 86321394720907) (lf 116559775957036) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 107762206408726) (lf 64325255864357) (lf 64325255864357)) (lf 6510321749) (lf 2105473)) (node (node (lf 10182981046450943836164) (lf 6198817663272125448220) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2089119) (lf 13288128560) (lf 2089119) (lf 2089119)) (lf 7315693605) (lf 3326247)) (node (node (lf 10773348927599102173188) (lf 139652339056726) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1044953874296258756) (lf 9445840970003470270552) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 62129722712109) (lf 3195235))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (node (lf 15839109284) (lf 90169483231246) (lf 15839109284) (lf 15839109284)) (lf 119311441748119) (lf 1135041812513980628)) (node (node (lf 6346382602072256233604) (lf 105565196386356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508503) (lf 891802890870849572) (lf 65424767508503) (lf 65424767508503)) (lf 14832738461) (lf 141304358772929)) (node (node (lf 10256632915856606773254) (lf 9371729702649489375262) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747322053) (lf 108863999754296) (lf 117111747322053) (lf 117111747322053)) (lf 7986815079) (lf 3391803)) (node (node (lf 10847144912193109426215) (lf 8707502788712033533960) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 112713566560397) (lf 139104396091565) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 112160655638556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 9445624756539425865742) (lf 16040452239) (lf 16040452239)) (lf 9076798002144061472918) (lf 1144050111280365782)) (node (node (lf 96216999387271) (lf 112163071557696) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953542185) (lf 135250937036836) (lf 35737953542185) (lf 35737953542185)) (lf 1843297) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12027736550504451858438) (lf 135253084520516) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577781959) (lf 3342663)) (node (node (lf 26940786663461) (lf 7305658325498614562824) (lf 26940786663461) (lf 26940786663461)) (lf 5839167571) (lf 7449960495) (lf 3391869)))) (node (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 140746616209416) (lf 92919941079177) (lf 92919941079177)) (lf 121510599237829) (lf 70926084202545)) (node (node (lf 2885787659) (lf 98967321215016) (lf 2885787659) (lf 2885787659)) (node (lf 62125695639569) (lf 9445777882225291624468) (lf 62125695639569) (lf 62125695639569)) (lf 761883) (lf 139104597410012)) (node (node (lf 9731948684) (lf 139652204838996) (lf 9731948684) (lf 9731948684)) (node (lf 8389107765) (lf 135251071254566) (lf 8389107765) (lf 8389107765)) (lf 1990885) (lf 3244321)) (node (node (lf 4362330129) (lf 105565330604086) (lf 4362330129) (lf 4362330129)) (node (lf 12101532526851584983048) (lf 135255500439656) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1080992019110461608) (lf 3342681))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783114616842) (lf 8707754992490189996044) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 48934106488855) (lf 16577896691)) (node (node (lf 112710479093899) (lf 138550008840236) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 129752439291926) (lf 101716973625493) (lf 101716973625493)) (lf 6241820749) (lf 70927023743073)) (node (node (lf 117108525670547) (lf 95667980976156) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543153) (lf 1153030364848504880) (lf 4362543153) (lf 4362543153)) (lf 15906709733) (lf 3457327)) (node (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (lf 1044953874296242312) (lf 68726792233005) (lf 3178857))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 91268994875406) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 9298262528114529304756)) (node (node (lf 1171471) (lf 131953475846196) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 101166076067876) (lf 12416639127) (lf 12416639127)) (lf 8523620447) (lf 141303419248833)) (node (node (lf 10256777044239291965446) (lf 6420241649148895789096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377247941) (lf 129754720993336) (lf 125908377247941) (lf 125908377247941)) (lf 7449927751) (lf 3350935)) (node (node (lf 100617059377319) (lf 7305586267904576503816) (lf 100617059377319) (lf 100617059377319)) (lf 130305886822541) (lf 9298240007368016167116) (lf 3482023))) (node (node (node (lf 9740205152083120300036) (lf 1277980) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 26941189365777) (lf 130851414065166) (lf 26941189365777) (lf 26941189365777)) (lf 48934106603593) (lf 1144050110474928310)) (node (node (lf 783713206245908618) (lf 131954281152576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1405158271937331240) (lf 9445777891021384646692) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 141302345474265) (lf 3227913)) (node (node (lf 1946329101) (lf 7527082324569524437036) (lf 1946329101) (lf 1946329101)) (node (lf 126458200129735) (lf 129755660517446) (lf 126458200129735) (lf 126458200129735)) (lf 62129454227497) (lf 3391821)) (node (node (lf 31339370061863) (lf 828737101985349640) (lf 31339370061863) (lf 31339370061863)) (lf 16309215443) (lf 132507192058031) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p23962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31e6094816e98eb15241ef85e8978f09bc3428bc698e31d7c3e44c478252053a60acc71144a045c53247658eca0974088861914f9304e63a83290fed036e05180da97f3028c00c4a838c7e197233dc67b0a4619fa12ecb45168e18545a140bd817a0ca412e413f827e31a212ec25d0fed1b962bc81f284bb02f412e83b1010a022c04686e491fb21f40cc88928dcb142c36f86e510f610c45fd8c6d0eca0c9c60a4765968e044453f443190fe066444a40bd811602141d88c750eca12a454181890862095c2a480bc8ecb140c372c4c70c96303462346098356240212ec3b1010a022c12e851d0eca02f4372871706d6134c3048188817b192c541871717f602f40c38bf906d51d9612e85ad010a022c12b825b04520d24193832908621d9447e464b898e13241b54431817a304a12ec43104ba0ec4285864b18eb24040d589288c970ec4285808501160d24114832904ae09542a483df06d623f4304c187017a2fe212ec3b10862142c042808b18ea1b94304864b18f230341b580bd0aa2097263ac3b10a16022c1a4822904ae30342698c7498f31b943048c13181a095a285c50b095214223b2c6d70dbe04023aec80b06261d943ae4c778ae21ab433c4c759252069c43f443188621abc193832902021b7c3fb4c138aa21c5c1b58c1318d3134c0c3443188620ec4042808b18d22a0c38b8187031202f412b8c138aa2304c09f836a98e70f2425a4c698862022c304864b06d6311e2a882568fef22540d089288cbf21fc0d289008c971c5c26486e48c13134c26386e4886318b42a483b1074e0ecc042808b011a0e2432584310d26177c1ab871707b62a0c30487f70a46197a304c6af064e1822218c08b086230342a4836b17a618b46234a838d2a1b9443dc4f10a051a5634a819f034a219a34ac8730332222a218c389011a022c04283b3074e0ec4325862d0a920d5c2ef8c690aea15c412a86950c5a0ec41d3808b045206ec21846e590f606ac0d3894088631abc0c48a83029210c425785030dca0ca447ec8fd12512a0e35783fd086204a41778475150609dc0804a83950631c60888109146531a634a862d18d20624357860906660c9c47e887a8c9718b42a481f507be094c1b585df0d0e1a4c34a86af0c9631a4304827718e1192e203864b0146036400c813f030d31c60fa836b080e192c3578609064e1b92541ca5f150629e45388a4d087a0b6c475464b8aa615c4325811114ae29ec5418c711501192e5328b4b16822b645a48b3700a618f421e853b06ee192c637876e98e314ec31e85890c961f04637c7f30fc131b605180fa98d71ab43034c698da6181a633cc4b00f9319616a81da98c71b5c0804c618082052a62fc5750a4d317616d807503b6316e30686fa98b304b422b840498af15d402f81ee98ab1fcc37e47c38f861d1e3f3874698a7161c628c1d9189f18343df4c4d8fe21d0a625c76d18931fc437d4c47978a311635781008f1f1fbc3c74c438762310601b83689063066c418402582fe009405a4c3f875e167261ec5690b3d30ee18d868c8d1712ec345468d8d061a3261cc05d012130de08981191465208e408819b10391a2e341868a9037208c40d8155102130d62b4859c986714bc1cb858898630bf439687f10e9d195632a869a8ca704a40a546518ca619442934c2f864216fc3474bc1898616e45e048fd834e0684433487b90f6069447e415189aa1a720a6c14d0022054204cc099001a025a616c05d012d30ae02083649853005c00a84f301f52fd60358bf4984f2ef43d54be180022f825fac46d17e930962a1836298470b8411281f0984318742aa858a8ddb15bc0f846e98e9e1d4c37486ed0fca1f1460fc66f0a221622602c00118093076020814e98370104216814e98331c8c3a84c17825205ca60ac8d10bea24aa609c043003130462038484981f0e943954c0d8a920f6c1b54c0b8aa2010c1b34c098f521daa391c7f30e45301e31f867c8e5715b41c146ef8dde1caa602c52f0b121f641a94be1890a2f841a9499b8572266a5e5cbcb0f11300e2d68606980315ec1c14bff8af207c25fec12902d92fee2668188828b05145fcc13f00312fde5f2886897eb15dc1c34bf38af60e1a5f8c57b03e51c263f387088f0b200c3c24bef8faa1c3a3e6c7e70f992fb626483e297d7132c34e4be98fe61da25f3c57b03e11bce37987888e771fe439d47958f661e525f2c4d703112f8e3b587a90e512f863b487f30f311c5e26b871697bf13640c447d98ed21fcc3e046298fb218a25eec56b0b39169628d86788b47168c28d85a497b7148c29286069003146c28e86068fb3200440187d88fbb1bcc3ee4bd9977a1fd25ebc72d0fe21d9a5eac3c709692f4e2ee869e97a3018c07d449d893a0d1a3fbc1bb04a91be61fb844c8387034c0e1825c8de301ac1c1449d977e1d8224dc683064216ec31487d90fb61be437887850fee1a3c24d849c979f15042ce4bcd8a9a0da2307c7210c1b1fc439641018c1a148430740ff81fe004c080476390160d1c37bc6f70ec51d0637b87408f6b1ba43da8518978f2f1c3544bcb8fbe201a5e4c26f178f201c39fc7df0e7d2f1619a83270dc12f0e0948018978318a434787db177f1fe43fb471990061c6238dc8090f661c6a5dec8031001127624e83f08e2f03540c446f58dea1c5a5ddc3c507c1) (q (ReplayFast.packedGroup 6 0x16f42ce850906a22b92224c04d0cfe01e4382875f0eee1124566878915ee32b45508cf70ade308c56f804d0cfe01e438187a90eaa33ea67ec407084a0d4c5724cfb859a33e667682fe99ef1124566856f009a19fc03c87050ebe1ddc3c48af7195a2a846118adf03e6097c56c804d0cfe01e438187a90e921c143af87770ac60ddc3aa86fd0fe61edc19f82ff05520a8c33385b70a311e26026867f00f21c0c3d487550e0a1d7c3eb874908922b343bb878905c62b7c16682ff05c62b7c676c33f15b133a60ab800b031a026c074810314ad1e262b781f103e6089412f8ad915be1d6457c8ced0f12157c57986ad0c5e2f6a3c4c377087219ec35086ad15e616a430c85fa8eb3188c1a082a88893013433f80790e061ea439a87050ebe1ddc2b3844915ee32b40ed8aa1059a1d6233fc01b0046007c33f475995ee159c37e87050e061fcc3af87a90f6e1ddc39a837703b6076421c866704be05c428c85a70b522bcc2b483370c2111262b3804d19ee2a8403e870308921ea4166873503b519fe5468ae5084a150c2d5c3af06d111262b58567138e271437e87050e0633a43f9875f0f52184c56c87b70fc21ddc406873506ee21640ed81d90872112431d863f05b2098c13082650cfe146457a8af30d4216ac31783f115f21e2434487df0c9a1b343ac8315062533561698cd499ef15ac2b3804d08c633dc1728173180e19fc33e812915ea1a8431d8a8d003e01e437e870519d21fcc3af861315b21edc40685190b522bcc3178af90d120d143664cd583b633543964cf783a233d60388231115133ce3178af899e3098c0ec4ced8cfa31dc21c8af30abe0dda42cc56703b60ddc16684390cf91b3e5768ae7009a2bc442c8acd0ace1b3c6768aa1087e319e633837699db2b9c42c8acd19d622a41728ced121533be3178af299db15ac026859b199a33a62b386fd0e0a1c0c3f9875f0f521edc3bb873506ee076421c825f19d133ae5738aed009a2bdc6338ce499ab1fc437d807c8d9f2b9c5788859159a159c576804d15be01f438287030ebe1ea43bb880d0e6a33941bb81db03b22bdc21c82cd04be2b641328af319aa1ab43508af90c460d0427c86ce99d319f4292863b0c1614642d48af290b32bb4573856f10b2089461181f115420b8c21f847512ed21662b78aed15ce01340388adf00fa1c14381875f0f521ddc3cf874919ca2bdc6738aa105da07cc12f8ad9067e216415481210c3209d45794ce795ce2bb46728af7087e0ddc243855f09f22bcc57c86ad0c5e242c45481e3020133962b1843d06ed21662b782ed03e207cc0f1885899c732dc57a805f159a0174550800d002a0b4c6188c93151a1cb421287f1029e1d3c15782fc98630b4c15c8c31192532ee0068cba99c32fa43b74cdf8ebe1dda66ec2c3029d336e3d4873499b312c41f0452b8a56162266bc069159a01ac573856700ba27b41c9806314ae059c0228333066e043403e87050ebe1ddc1bb83eb087a2bcc57b8cd58ae21a04669c5250c21117622e8457096933460348acd00d62b9c2b3806314ae000c0008263193607640c687370ebe1ddc1bb8439087a05c4667c2e515ed33360fa838900fa332e08c8ad8999309940ec4cc78ab61462662c2a90546186430f824115e22be434985e10bca14941e58657080e0d3a661c539081a0d4a42ec40d15e91f0e0fa822715de2b6430e8c21067e1f0c15441e383c6077c0fa83b9077a150c2cd850987120e941d78ae70a122bcc1f5827114ad19ce15c81388a1327b40268ad904ea295c087807d0e0a1d7c3bb89ed15b2295c087804d024214241bb856315ee330c5ed867310b914265768439087a2bdc33d86ad0d62142457c84f910bd330e33c86030a4d11de1d38c4088eb11d42578476998301b46004cbf8c7e15342934cbd881e0d4a657c057071a112c6568caf02b932de2a68423188532a63f28cb715ea32a41c4839d07362bb45728cbb88462f32654c7e50e22155c654866f0a2216243e387a90e0632e6024815d000a01ea654c0490aae10e4225844115ce2bb4036857b070a0e8c6598ae50f8e008c6544cb78aae18f43378439089611045738aed00da15ec1c28389074632cc1d58ae50f8e27b43d4804900461c0c03d4cb585b6324a659c389074616242978ae4803b008400e8a2c99630ddc0ac8caf991e1dca484c43f121132b62b1844b06ed32ae63f804d0f8e32a603d8ca78f521c0a652c05d0129328e2bb806107093286027818f02b1327e2a085a0813b013c04e800a8aff184c3f587350a2215fc33581d90d42097c0804c9d85aa081c0ed8c4f0b15326e13181d901de1cc43f3870a993311841c24c97802200340b64c95840a076462d807a9927156c02a81da992305743998c8f8faa1c4a646c22f076a0262645c067070532262638c8789da140a5f3c06d17cd05d622f837e82e305d400a8170990b0bdc47041c78076071a330c4c7091e140a32dc6610a3e196a2f4c0bf031117962f4851d0bc9320e26586d90a0d1cf63ef873c9903140c27786e10a1531fe2ac858898f71cb407281d898eb15440e74c6385da0b94119441d883a12d224dc5f10532126a609c0a301ad1d963088632817b02f41d883b3011a304c2858c7b0dba1b7c193832901fe305463a8c630eca24aa63ec32f066607ca63dc65f099a21ec44a819f1201) (ReplayFast.packedGroup 6 0x14a456c82f915ea14e45728c3f0c2618ac3188d151a422bcc57c825f0bf207cc36682cd0c8e0bea17cc5290c7e19f416681df05da2a846748127151a109c4d0865d15f20abc1a082f889232bc429a8ae5181e2bc429a8ae50a662bd42948ae70922148c2b58ceb075e108c2d58369184a195c546803d09aa28b40c5817f128512460268af10a6a2b942998af50a5214342488aed00021c143af877719ca2bdc284c63f0a1a1c14381875f0f521ddc39a837710b210e421f85091599124602680710cfe0ebc21185ab00f20da46128a8d0e0a00f43af8a2d0eee0ddc21c8491099206140bf81231059027e5778bc5013d34060248d009a3f158c2244d1d88720e1a68cc75f0fd9344e3f987b70a31343e2fa89c08fcb1fc43f24bc598ce2f140fa856d1a1b07c419681ee9a0b07d468281f09a1315b41d28d078a861682682c2e302ee2b7a680c0231986315403b4bc595ce07d40bb8adf178a319e5668c6584022b62224c04d087e11241bb4bc5809a15bc61181f115420b341718af7195a112c224c76d0ee61fc43ea86fb0e2601dc002815c82ef085c56c409f95de11240bb809e8d9f16b457941778ada05dc57b86cf15be090c566804b0aca2a0e03e87030f521cd40ec855f04be15b456c826506762bca367c17715ee000438187a90e6a1b3c56687db80961ce62b28c648d9f1b3c57680010e061ea43a486fd0fe61da42b6853f0e720b345f8825f15b20e0c69083a515ca008c1a88cc307962bd403f8af906820a8c662824115e616b42f1407f8d262f12000c07d000201fa39cc6fd0e061fcc3d487690eaa0bf417f82af1a2a15b429f859d074a2b9456c802319860d4c1a08af5080e2be4349865a82ef1b3c576856d02ee2b34025807d0dfa1c0c3f987a90ed21cd43aa873915be340c68447399a1a012c2b6853f05fa076c157856115062bcc572862b0c9b0e942ce41778ada05dc2fbcadf044a177e17181f082ef1b3c57681770002012403f8aa10dfa11b417687f30ed234120bbc6cf15da15b429f807d0dfa1c1438187f30ebe1ea43b4879f0eaa1d240bb8bf11a0a097c21c8ad9090a3484203859d074a2b940118cc315062bd415789a11a3e0c020bbcaed00fa1c0c3d487550dfa1fcc3b482cd05fa0abc680409f88922bbc04f81771599157e3158d1115e50cee2d6860a82ef2b9c2b3804d0a7e05dc56f833b0036008c00f801d0cfe2b945468aed19d60f7c1b584070abe319c2d3c439087e305c550455f809a0b341728cf715421cdc21f875f1a0d0cee2b3804d00f21bf438287030fe61d7c3d487b70eee1cd41bb8cf703b2097c19d8af70cce14642d385f715e6110e31585690c150cee2b381d904be343a0bbcae70ace013466a8aa10676007c33f8a8d19d604a403e87050e061d7c3d487770e6a0ddc67b8439059a19ec19b81768677159c02680790dfa1c1438187f30ebe1ea43db87770e6a33dc0ec82d504be344a124c62b1805027e577856f013e2b7c121c225047f0b740f8409f95de15bc573804d089214fc038809f15da078e03e87050e061d7c3d487770e9208fc0f881f303c6097c56c8d210b3908fe6728af70ade14fc1768aa1087e0ddc2af8af30c5616b461e81df0c15027e577856f08922b9c026853f0b6a271c4e2867f00f21bf438287030fe61d7c3d487690e721f843bb87491a3a0b340f9825f15b2348461f8ae506a60d441e584bf0bbe2bdc2b182d106ee0f0c2718443094e1e8c3d387a10ff21ecc40187db0eb61df41e9824305460a941a0833b0c4e0c4c2f7809f047d090e12482430625177e12f82cd1a322bd468b85250c76178c2ef82410d0e0a8c179864c9a43184c31882a91a3f0d0457c4d1d95ce013433f80790e061ea43aa8cf89a370cfc17f4d198c7e345e19a86789a2b18c457c834115b1344e57b8d0f8ad62164292863b0a3217dc579862b0c15268631f86930cad142633e82ed154111265778af108921b3c5768509159a012c4d08adf00fa1bf43f987691a1e1cac1d28ae500460d4c1a88cc3081e340c20383cd15ea2a3457b8a2d05860b6c01c8c47154134461328ad89a1f012c37e87030fe61ea43b4873503b6159457b872b074a2b94681c02306a6330c2078a8315ea0b0c54649a19a1e1b3c576804b00fa1bf43f987690e061ea439a87551a062a844d082d515ee11b468249a18096076c17e89a10aca0abc1d28af715062b92681c6cf009601f437e87f30ed21c0c3d486fb0fe21c443aa87050ebe1e7c1698d029a1f1b3c576804b00fa1bf43f987690e061ea439a8755059a076c17e8565055e2bdc680c90b15063402686c2cd05a63414685c46d154114262848adf044a22a2284c50915e1341e3cf84848a13341c5f38ad90ada01c41c183a50b322b94011807f0dfa1c0c3f987a90e921da42844d058ada0e1433e83a50c7e2b946828af49a0f341c1738aa09a132b941d2838298ab31543b44d07859a1b3c024807d0dfa1c1438186fb0fe61d7c3d487f10ed21e7c3aa87111a070bfc17e82af1a0534160118cc29a0701245768d0315ca2a0c57b8441090e068c0af4d03874a242a541c02306a6330c2038af50a822a0a680c3a515c933fe2b282db03b51b3e2b683a9070511265788aef15ce112436745ab808216aa67bc56703b51e262b78c228a130cfc2b78ad903e6097c15482a30c26))) (q (ReplayFast.packedGroup 6 0x1bb60188a2d022e2b6209dc09f13da2bbc09d86b38ada0eb41c144838e7218f421bc66f1a321cda219c6ed159910ae21984ab086d0cee02c8942854f049c207815d090a1c543af879e847f2a3456f8af505960ae446c413b8276209a0a4c439087a333c0b9413b95de027c4f68ae7054e25b41d98ae5076a2bb4117823f02922b643c48acd0ace01645168029023e0cec18682af02760b0c2d38af506ee3384661413b8ace01645168029151a060c207817f027621a4438870f03a61f54436877301f20ddc21c817086770164172876715ee0994672843d15e61dbc3b687f30fe21da43cb8cc306762bd457c85410c5e30f20a4caef013e27b457382a712da0ecc572823f145a00a404483b515da08bc5508057087e120c2b383770ede1dcc3f987d50ed21c343898cc315ea1acc54682c3061a0b340ae8125029e052421581888d6700a4093840f02fe04da241cae715da2a8421f8aef013e27b41178acd0ade07c41718475124508fe57382a712da0ecc57283b515da08bc08d8ad914ae014c11f8acd0ace098c6758aa10d661d9c186830f055e120c546832917f9120e029802d081e330c57a8cdf06ee1dbc3b687710fe61fc43f3870d0f2e1c2c09c813b090600240ce80ee99bf10e421e8af70ad6301a3b3c567059a0b940ee8af70e6e337c67246b38ace295c029876b0ece1ea43f887350eda07741bb8ce5059a0fac21c8af715e61acc33d4ceb80a610fc0c7837719621dc400487e70e1603ba11fc56f047d33361258af092db08bc6748095006e00cc5728a8d145a25b40bf8aed10ea103c0c284d3120d25b65468a2d02fe21d40c284d3099a12624b4c62b15e11426284837683c733dc39c82cd03c62bda153cadf054e14a44b6896907662b9429a8af119ea2b7c2b7859f0c6234541a4890092d32b7c2d0856f19d50a9e56f8ccd12d22a844b682a688df134c0c242a7854e11bc67acacd19ea2b62682c51d0c1533ee2b5859e99eb07fc454446f876a2bb4573856f03e207bc1768af7087a209c044892302ca006407980a9096612c423742a7854e33ae5668d0512e90a9e1538a2c92db33ac485482d830620b24b4cadf15ce015c67a8cfb159a159c1698969076a2bb421f83770eea1ea439a8d0519ed25a65668adf15b207fc19f8969064a25b267dcae719ea33ea153cc9915ca00a42b781ef04be168c2d086130a7e2bc41e683510ed61ea43a48ad904960cfc1534cf580ae2b7c0fa8227159a159c16981db0e6e1d7c3bb8377087e2bb41da8ad915be239c192833f11e9333656f8ccd19ea2b34682c1ff15b133ee2b78d0c99eb33342b781f51a1933a60188094999b333467488a899e707641548c4d989a1cb2674cce919d702344134ce995be2b6419f8acd103e23d408d8a5704c60c9c4634ccd844e22a2662ccf315e532662b7822718cf0ecc6834c4b805a103c093835302ba1d9c611c7f10e21027e665809e981f14345e2c2d303b52a0e1ef836a892300f424842e9884a109c1748ae49287339428487388fa718f4336464d85aa0b4c6858af68c8f16a42e245f7824e05722afc56d07523262287c25f01f9142666d877489230f7c1b3448787ba0f5c25a44658a861932224c4650969078e231817282ef105457a409f95de027c0f1817718cd0cee27c848682ef078c0fa85290a1a143c2b781ef03e2167c2d0825f059a184c19d8af702ee2b7c6118aa100921124572853500462bc4315863115e62be435185fb0fa601dc3f386fe88930ebc1d28aed1a3e2b9a19dc56f1a0a078a174c53915e9090e625800083c7143424881e30a1212440f1856d04862b7c56c80010e061ea43aa8749067614a424881e30ada0ba41218adf00021c0c3d487490eaa1c143af87ed0dfa1fcc3b48af715b216741d28ae5004614e457a855f059a2fc412f807f15f20d04224455f8a22143433682ff0d420ce41a08af90d261b82174c50d0922078c1748509959a012c54142e983c615b456c85f70922078c00087030f521d243aa856d05d20cee68a8d2105f3097c0f982cd05fd0ba629481e30ada16741d28ae50a722bd431f82e91a2e2fc20f1c50d15ce01340f1856f0ad215ac5668af319d619fc03c87030f521cd468881d883c72b9c0f18ceb009a124433f807905f22b3419d8ad885f32bdc026867f00f21c143af8777195a2a846118adf0e061ea43a487ed0a1a1244294851115b20be45728c3f0c563484579825f0bf207cc166866c85f32b6457b804d0cfe01e4382875f0eee32b45508c2315be1c0c3d487490dfa1fcc3b484910a5214e457a82f903e6097c690833f0893331417dc27315e50be657b804d0cfe01e4382875f0eee32b455087030f521d546118cfb15bd078e573804d092214a428682f915da078c56682fb15be11242848ae50abe167c309862b15e62b6413281d9061e1cb419c87f10e860aa22afc04d0a522b6419d8079003600741ef8ccd06cd0cee28687030f521cd40ec825f04ca2bcc315833a8a130134011853900f2142457a4449859a0b942248aa085f70bc467a41e38bee2bb4573804d00e2078a17cc04d092214a4286867f00f21bf438287030df61fcc3af87a90fe21bac3bb880d0e6a1d543a4871106ee10e417c8acd03b2216431f8af50a722b942af8c3e85f317dc29482f90b3e07bc3098d1504be0aa456c42f98cfe) (q (ReplayFast.packedGroup 6 0x28b40bf886e82c301bc5668adf15b207fc02c8aa105a604dc04f400980120dbc0b042f9822202b6309833f0551027630981ff020a046c516833f05520aac132824b12d22bca03ecacd15be2b640ff805900020e245778071071e19fc1188ae50b46150c30985a10ad215ac5798af704ca1ce439687f10e8601f41b4833f007a0aa408a8a2c80df000404e8aed06e601ba04ec00115de0e4c1c589ed19322b92037cadf00020e245778ad900de0be42a185410a7e2b9457a8af1071e27b41138ca5006600c454682cb145a039c15c83cd11ba02b446d401b94ae2b645778adf00020e241c7867f042e043c57280750a861bf43f986eb0e1a006c1b485ab007a2a34516812701390be6577856f00020e242d0822713da0e3c17c8ae4869f10942d542f995de00041c4856f0b42089c4f6867f0b3a184c0fa8adf00fa0da401e8a2d022a01d438187a90eaa1d2419f82f9055101f656f842508462a3457a82b9067e0464180807500fa1d4a09dc71300fb1f54380406f95b22bbc2b78adf00020e2403782271932168464f8ae50a7e2bd4578807d006600c454682cb145a096407382b9079a092c4bf8981015b133c1f4407d80020e2404a406f95422bbc2b78adf00020e244f6838f0cfe085c5728543187e184c08c80750dfa1c0c37d87f30f521fc438687490e22006c1b485ab007a28b403782cd03e6097c6908ccd054901be5508a8d024e00041c4815d0872125200dc407084a108c5468af5024e19ca000caef003601bc1a7806714ae01844f6806b154201b45668045001a2b6403e8aed0402043c13180ad0276000416d86fd0e0a1c0c57b87f30ebe1ea43e587690f3e1cd43a4833b0a2614342b08d0315e62b941d2836701c20da41e586130c5e18ac20382a915f22bc42e086c9091101f656c83a90ada0804087807d0e061ea439a833b0aca05d457b434f80d6018403689ed008a019c52b8acd15be081455082d3015a2b62070c56d08c902b608782630002316c0ea406f80362bbc573806f00be2b3402d8a5715b2098c2b3805d154204440568ceb15d902b656c8a571542063c13183b5111a0ccc463407985d2310c572406f95de006c05689ed01c22b34573856700de2b640318a57008a0804087833b0e5a1fc437d80790cfe3344576433b840233c2037c0e115422b9c5668567008a01bc576843f06ee1db43f886fb15b227b410082eb823200020f0c0d5029501de0c680fe80df27b466581e113da19fc070806f15422b9c5668567008a01dc38287030ebe1ea43bb873506ee319417541e193da19fc02281f500f62b64382870302321d7c3d487770e6a0782175c04519ee204c0aa80f5110907860228aa115ce32b457b856b01c22b342b3837700de07d467b81d910b22b640aa825f0a4a0994579860b0b36207c07a888c82ef13e424440e78a8615040bb8ae481c327b40348aa101ce2bb40328a57015a08942b78ae7021a078407041ed87d62bca0f0c2cd05c6347c57b40e7815a19fc0328a5700d22a84112856f15ce011408680770e0a1d7c3bb8cad15ee0b8c070c30f064e07b2056cae7015a017c566856715be017455082d300b6295c02281e115da10fc073837701061dd43b987a90faa1cd438981dd02be038441341e180be016c02e83b501cf2b3456f8aa105a6295c4738ad904c60cb446340ad95be2b9c02289ed01ce2bb40f08acd040a02b4550806314ae0434573856715da27b402280010e0a1c0c3af87a90eee1cd41bb8cf708720b340f2ccd702e102b621f80ac83c327b40328a57021a2b9c4f680e715da01a4550843f00ca295c56f81e5000a328438987d50e0207840fa800083cb2b9c4f680e700d22a8456f804500ee1c143af87770f3e07840fa8ce683c327b456c82171151039e56f804501ce01a40318acd14ae19fc2b3834e81cf19fc56f804515420bac5668adf154219fc022800d002a019452b810d031e01dc37e86ff01ce1fcc3f387690e3e07840a5817d19da06b20f0c2e919f9039e546812700ca295c2b78adf008a1bf438286fb0fe61d7c3f887690dd61c343bb8711195a2bdc07383af15ca0cec203835302720ae4294853515ea2bc431f83eb0d9e149a073ca8d024e019452b856f008a08fc0058c9f0c7e07940f0867d118e10e40738158869f32541318ad886772a3419d8af50a7210541a9433b8a8218fc162865c815b081405642eb840a01ec62d809e8277150c2a08ae51a022bd2056c5670a12027e1698cf680372bbc04f89ed0d66006a04bc0330121006e09d8105013e27b4577801b045e025a00dcae7020a006c04bc6ed011d006e56f801b154204140fa8227159a2b6402c8567012e02441da83b30b2602b417583770eea1ea439a8cf703b20b341318bfd0326295a175c129159a016456c843902e60b3467b81378e5a1fc43a78d1a815b2b340fa8aed15ca159c02c8a8d081e1d9c5768adf159a0cec57b8439085618fc175867c812f00c408b8a2c8037041402b801b012e023c21983b5076600cc5768ae5151a10fc153401b80ae04140fa8227159a159c1698cf70e5e1cdc3f9875f0ed21c343bb8377087210fc57683b5092a0244203801b006e00cc0188ae5151a28b41a78127015a04da3b3c3770eda1fc43cb848488572bb45728a8d081e2b7c57a82cb0856266a387c85d090910ce16682d30865) (ReplayFast.packedGroup 6 0x2a84022826307d62bcc3178af90d12002434c80ef05b62bda077c2cd0cf21804469400984c604142b381dd0e621ccc3f387d50e161c4c0c7800901dd0986573806f003627b402d8a5715de07b456c806f003627b402f8acd00ba2a8456f82d315ce159c02d8a57008a2bbc0ff8263013e1cdc396875f0fe21fb43a182d904c22bdc177844b07d62bcc17c85410b2e200457a86a10fa50be6000838915de1674337898b0c7617f429342d980020e2457785a30b4214fc57883eb15e6026431781050eb22be2130c06f008a2b9c00d89ed00ba2a8402f8acd03fe027c39b875f101a016c52b8aef04c2150429f859715ea2bc41f58af310021a843568af90682188c34486cc84c301bc00d89ed008a2b9c02e8aa100be2b340ff809f0e5a1fc43a1805b14ae098c000838915de16741f58af30c5e18ac57c8af102221d6200dc06f008a2b9c0008aef07260e3c5768ae50cfe02b4546801b0aa615bc2b4856b159a2bcc57b8ad9040209940ca81d915421cb403187f114ae1bec03ec10f00e9006e5738001071e2b941c98aed00de2bbc2a18389015a2a3433f80450b4207d400d822515b22b342b3807d15ee0654550806314ae043c19d80a18e5a1fc437d8074813b3334516407d80de01140008ae707262bb41c78ae515de0e242a185a10b3a006c56c8225159a159c0fa800d06d2106c1b384cf19762bd403e8af90ace184c1e5867f014233dc0ec82cd04ca2bcc3158af10a661a241308a2d07ae12d422d809c84c3045412580750b8e1bf43f987ca814319fc130407d8c260f2c2a1862f0c622bcc57882650b5214cc0ec872f0fe61f2c3db85c50a32092c31d8a2d0a4e0f5c2d9401b80022b9c1c98aed00de011403e806900ca006c550406f95ce00041c48aef00de02845768393071627b4572822f01cf00dc04a40a180020e245778ad9014208bc64685a3016202543098a8d002200dc0188ae5145a039c2a9856f0ad215ac5668af315ee099416c80591542047c0bf82f903ba1cbc39b87f30ebe1f2c3eb87ed06722bc43188af90d4617ec28b836f0ce10ce61258535079a191a17cc2cd02da03e40c1893e85b3015c09382db089632440ee40e780020e2457785a30c26168464f85290a7e2bd4578824b079a039c3b587a90f9e17142e385a90d123312050cad915de27b4026867f0142154c2b78569159a2bcc100826503b2098639687f10df606b608c8074832b01340938136814327b456c811915b227b40508aef00020e241c78ae50a8616841128acd0ace167430981f50cfe013403a87030f521cd43a4833b03b2295c1328af30c5e18ac57c8af1068a0aac1258a2d007a0d9c1b484cf07ae106c0d681950969078e62682a4835b159c67b81d9059a097c0b680170205028608c8aef00020e3c57283890a8616841128acd0ace07d433f804d00ea02843818cdb067504de16d844b192233da050c04d00020e3c5728aef0712150c2d0859d044a2b342b38aa1015a2a34093861303ea19fc4e389c500ea1bf438186fb0fe61ea43f886eb0e1a1cd43a48711001633dc0ec809b059a0b64130826515e618bc3158af915e204dc01e8a2d0142092c1558339067a0c2c18982af0eae04e43fc84070f0e125421c815909d20fc209bc369083604bc00c409d8d6219ea037cae7013a2bbc0008aed07162b942a18389072627b401b836900de2b342b3805915be2b640ff8137085a2bd40d6859d0ad62bdc21e82d5090506b6000838901220414577861315be2b640ff833f19e624041328cef069104de56f806f159a2bbc56c81ff00b206b42b58136835b2b7c0378acd15da00041c58ae515de150c1c48ad903fe159c02c859d035a295c13181d90e5a1fc43a182f8835b00041c48aef15da0e2c5728543151a0e4c4f6803706d20d9c2678091023628b40c2816182fe21fa04ec09d15cd02c60198094815b150c1a7409d80de2b342b3805915be00041c48aef15b207fc03e89ed02c2027429f8af10162295c131841f03b21cbc39687f30fe21da43a180ad035a039c54681290066006404d8c9b031a0fac5fe8af306622002073c54315ca14a4073802d06a906b619f82a30b7a0aa2058caef013a14fc578854315ca01bc03e89ed02c22b3456f8ad903fe00041c481ad025200cc04b81e30032041408d872f013628b43f9802904960f3438380b0835b2bbc04e854115ea150c28d851f0a520584037807d13da2b3456f8ad903fe01640008389151a039c15c81ad15ee1ce431e87370c9e1d7c3f141ad951a07fc02c8463092a125c33e84f7098e0b3421a8cf707fa1cb40b787f1031a1c740d6833f020a06c204ec06f00fa27b45668adf15b207fc2b3805900020e24577809d14ae098c0ec872d0fe21d0c20f80ad0b3a07b62b481ec883f04140858091006228b204ec06f00fa27b40b08acd15be2b640ff800107122bbc20f81290066025c082833f03c61cb43f88743013a16742b4801915e6029c078826518f20aa422e861f08422be427f849883c701640f1441f80de01f44f68161159a2b7c56c81ff00b200041c48aef083e119409bcaf705aa04dc39c41ad8122003c0188a2d01f6063419f817f022e06b2232c56b08c6167424a8497098e119431f86410869119633b84338daa10ae2778506883f2a3456f8037196e310c0488af50596107c08d82b9030a)))) (q (q (ReplayFast.packedGroup 6 0xe7410d87050ebe1f240d78bf104722bdc2ab85890b1614ac29686130c4a06c45784239887201ec573800104360e74382875f0f9215ec00e850d01de16320d7c7ed0f92000416682e315ee155c60f40e193da0014037843900f62b9c000839d043615f456f823901c22a842368af7035e2f9c566864d060d06be000843900f62b9c56f80e1154211b457b8557073a086c16681ae860f155c0d7c6e91a350386000839d0436012407085091599038621c807b15ce00041ce821b17ce0bac166800104361c0c3d487551a3501ee000839d0ab20134183406f800227b4002839d043603840d7845b084201bc550841f159a156c19d87370e5a1d7c3f887c90df601ec546812918661624572852d15ea0b0c60d406f884200041ce821b09062b3419d806f0e590cee000855b04360cec27c838689072f9c1718af7088225da22dc0e1000215f411a81e580da2fca03dc01f00f506c657a807f15f106be070800113da00141ce847b0afa2b7c11c81b1077e07940d78aa100d6120c035800117ea2bdc2ab8bf3159a327430e8488835f0104000839d0436145c5668be708b60b3457b81af189232a228bc04900020e7410d85098ab6046466a445b8aee116a0d7c1af00010796000857d000a27b456f823901c20e7410d8a8d03ca01ac284804b008e2b3452b8be70af607bc13a82cd15e630843e287d50ea6346a284c06b003e000410d807b0e0a1d7c3e48c2109132bcc121c573070d07964f68a8d003e00042be8005047203841ce821b15420124453807b08821c0c57b87a90aee1cd419d8386836300144f68adf000215f411c80e1073a086c4b981b1154201ac2848385151a15ec00f8acd009612220d8c001073a086c220804915ee15dc1c2806d00ce2b3452b855b021e3352070c00113da00141ce847b043615f457383bd0ab2013428b80e1159a08d44b9843f087a2a8457b82e503ca2a3400f807b0e0a1c0c3af87a90f921cd40ec826515e615c40d841e58002086c1ce8973087a2bdc21f8aa105ca07942d340e1809a00042ac839d043614cc546801f00f603843828ce50ebe2bdc3e482428a6700041ce8909154201a41708c168a2f27b4000800508f615f41de839d043608e44ba45138c4a162a284c9ed0002086c002839d0252046441e81210246018c01c8bf889f315ec2b98acd19922bca244c001043601ec38287030ebe1ea43e4873518420cec57985730709120e0258bf3159911a60358380867700040368067159a0cec52b4465884a125222dc06d070d11263c887ef0f4910860258049159a2a8420fc2e117cd0cee2ad833a869f019c1c34005800a2bb21a2c52d18fd0cf630e80ef0ae22bca183c0e106ed0ba62bc85de800b27b40028001043622a216cc0ef0b15090e2bc82e3036303bc60385870a5a2bd200ec0ef003906be10d82ea81df000430986210c4a18745788af915e616b4635401d8b160002002c0010afa08d40028aa100d200742bd8461070d0076000857d04720014550823513da2b9c00e83bb009a00041ca855905c201a410d80e106ee10e40b98171002e00440928129025a0634546801f00f61bf437f87f30fce1c3438f811901de124c27b84f1035e06c40bf8345145a2be427f84b507ae0f2428e836a81df101c09c82af06520c2a00ec00100370e5448540098d1226fa002c9ed009200042be8235043600141c4800900da15ec1d18ae5004601ec382875f0f92006c57b845f070d006e000855719650026002838913da0124000857d047208d410d8ae7077615640708cad06ee2bdc21c857905c619f4603867b0a3e190457a852d048600042ac80e106ee10e410d801b0082124c1b584ef0c9612d41eb83d5003a2bc403d86210e0a31c42c3400593da00042be8239046a001416680090092000410d8559072a0384656837715ee10e42bc8c0715ea14b40778243951a007c65540ef80361252070c001072a086c3b6806f8fe21bec175401b80020e54203842505d22b94011835318aa01ea002c0050013330457340058092000410d839511ce0b8c18381df15ee23d44638cad0512090a000caef001215b40008389000a07b44f640058036319457780090ada00041c482d9000a006c0258aef001215b4000838905b62bdc0778aed07322b942a180e10c262b64037800d00ce0da41b38a57099e043c131833d06fe11a4224433d87ae0f54516801d15e201d41258703054a1ea43a442f98e6e14643af87bc84c30e241c141ad80d6157a002cad915de00242b680010712098457b81ad15da001416cc6f11541001600d804b0aca076c39987d50e261cb43f886fb001211040af815d031a001403a8105021e045452b8a2d00ce31b20d6c01b0096098457b856503b62bbc33f872d0fe21bec00d804b03590986000838915de00242b6801b00960b64550806f00ce295c13181d50e5a1ccc3f887d50df61c4c13042d980d611b41c242618002006c0258aef001215b41c4806f00ce295c0878075000a057421c837e81df2bbc004856d01de000200dcaef001215b4000838900362b320f6c061070503be1c4817480df002400083890e562bba00dc06d070500260378ae715de006c4f6805b14ae07b456c801b13da0984577800115ce08bc6338ae507162bb464683890b4214fc5788c9f15ea147c2d1806f00b6295c02f8acd00ba) (q (ReplayFast.packedGroup 6 0x209a09bc0010722156409b87c50faa1e6c0bb41378406144a099c1d904be099457985710d5a334c63b409b800206bc566823d000200145768ae701360e345728cb715ea14b41c481af159a2a342ac81f515b20d445508127026e2bdc0998a5704c6076439b875f0f920cf42c24133800a00dc02d813301210d460028ad903ea000465b8af50a5a00dc02e80910266295c13181d90e6e1d7c3e485850c422bc42a48491023d04ce0028037151a046c516817f026621fa16cc57105b10ae6132861d18a5026e57681af159a2a345738001013608f211fc0370762329211ec8a90473080c56c409b800a00042ac81f504722a84093890b010a0ec40468ae5104e14bc0168c7f0f821efc3f987f10dd61cb463d800b03b2295c04d850e8473001456c81f50002156402e823915ea14b463f87bf0fe21cb43b681db03b20ddc166825f04c610e452b8173002e03f4046890a8473001402e81f50002156465b890b15ca0234297882718fe1efc3f8872d0eda31ec0ed81d906ee295c166825f087205cc00b80fc835f0074546800115ce1564002805f04460ba457b81af15da0e4421e8ce50eea1db43b987a90fe21f543e387eb0f2e1c4c24284070822103c57a8ae50a9a08e416682e10bee2a8211cc0050446017c1748af7000207c4291857515e608e457c8657061e1b6c349823d125508e630d86a30b06144433541af800a0074111805f15ce00040d78389071a025401b8ae4835f00745468ae7000a088c02f82e915ee00042ac80771542049c2258cad0ede1dd43b987f30f521f543db87c70fd61c4c0ae82cd03d607c42ba8af304722bcc57b8335035d01de002822300be0ba457b80010ab20b840f581f10aea2bcc03b843906ee0cd43b787750fe61ea43db87c70fd606bc11ccaf50a5a18f42c1866b0bda14620d7c0050002156465b88ef12662b94332852f0a3217b42c14077800a05c40b98011011e03e41f58a56803b2b9c03b801c817b086456c401d80022bb456f801d159a081c4548001003a15f4119401d80022b7c1c88a8d0ab2001402f81af15ee15e405e8aa1087e0ddc3ba87730f521f543e387130bee0b340f881f5003a2b6205eca8d15be06bc57b8579000a017c00083910ab2055c11c82ed03ea097c56c830115ca00dc00e87c10f7e1fcc3f887e10eda0ddc21c817101de08fc57983eb14ae03e404880bd0f8508fe0008adf151a0d4457a82cb0a5a0ae420888df11ba193c2fe863b0a4e0d7411f43518c7e32fc3018680860300b461987d9084106be0008391000a10f467287750eda1ea43f887c70eaa1e5c24284070822103c57a8ae50a9a00dc1b4836b080e0d4456c84070002086419f81af060204d45fb4351800a00dc000855903ea023405e81af0a5628b4578817f181a06244074077836201da168c207186106c65468adf000a0004573838d15ca32dc57a82b905962382099c46f030a135c1b2407788f62b7c546800115ce15644e389c500ee06c4572852f02662b3410382d118fe00b43e087bf0fe61fc43b4876d06a20d4c1bb84130816138c1e184a708921132168c2070e72079e627858882672a3403b8aa103622b9456f8ae70266079a159c08f001e03f211ec61515e1079e56f800115b20864454415785da2ffa099c02d000214bc2ac89c7138a07d456c815715ee16243e087bf0f8a1fcc3f887d50f6e1da4375876d0ea60d441a98377097e0f0c2058447094e1e9c3d9875b067e0bfc18082d10cce0acc0998313001608f428c415783ea00042be846318c615e40ab41b1800a32dc1d8823e80ef2b7c5468ae7000a06c4566805f00ee079a0d8c001040e06c20f3ca8d15be000456c821903622b34002833f0a1a2bdc2bc81e703e20ec41668ae50a5e13e43ea875305fd14362ac82d70896142637482fe83cf000456f8ad9043225d203bca8d024e2b7c0008ae70ab200140fa81b1159a2b6403b8a570222063c658844b15ee15e463e888d011a204203bc005151a2b7c0fa81b1159a2b6409380010ab2242c1d8808d00ed06c6000800505d630c439b8af50ebe32dc3e48ae50a5e31fa0abc02d000214bc2ac85890f821fcc3b48353082a06c203bcae50a5e00b403b815715ee15e4372827515e618742c387c10f7e1fcc3f887690eda0d4c1bb8415087206c20abc2d7195d01de000852f03ea0b340f381df195e2bdc27c87d50e2601dc0ab44f9800215643e2848981de161a241cc230f7d11b65468a2d02fe045c416445b89ae17a20bac57702e910a63fc878c884314bc65e407b85b601ea20ec42908390cee02080010b1214ac294852d15e22bd431f842d197e0dac2e68656800b001456c406f8aae01ba183c26b03b10bae2ad8bc4835f00f40d742d98d5a19da11cc06905da1b920d8c67d0c7e2bd20d7c0010ab231fc295852915062bc2070c547134101ee2ad81db0e6e1d7c037c7c90fda307a002c9ed000a01bc07081b104722a84000821b073a10e403d8ae7084206bc566846d15ee0bac000855b04361c14381875f0f521f242c4858b184215fc57942398002086c21c807b15ce06bc5668421073a0bac000855b073a086c38287030ebe1ea43e4873509f232d416c8af6835f00041ce8be7083e0b340d78aa10ebe1c1438a8cb8836303844f6800500de00042be823500020e7410d82eb087201ec573806d0002) (ReplayFast.packedGroup 6 0x1fc0278a5700ae2b9c2bd8ad90432001c02f838907560e9c5768ae50a5e026c1c3843917c2101c2078a8d006622a404680ef15ee155c374806f05fa1d7c1578715029e056c00b82e481df00a4550805715ce01e40ef409b954201fc02b8ae7000a01e456f83ab15da0e2401482d701362bda03fc079000a00a402f801d02ee15ec130407981de001403c8aed0052017c550805700fe2b9a077c00500f22bb4014805f003a01fe2bd83ab070501e6550807900520014111805715ce0b745f3407995420014014807915ee1104111801d17ce0b3402f857b03de00040a48389074e2b941538a8d0066023c2ab852f00fe295c0c78c7d112901fe002802900be2a84000827501e62b6457980190c3a04942c1848302b901ee1d3838280532a8456682730052295c0008055003a001411e83a715ca14bc1c4855b15b2080c13181e703b100a6002800100aa007411e83a715ca14bc1c480610ab62b6410182b915e600a42b9838715ee10e403d402980aa00740008005047a0e9c572852f0712156c03082e9151a00cc56c820300fe2bb42bb80ef070e161c21c87c10f7e1fcc3f887690e221cb40ec825f0052040c0c6835102b100a60028033000214bc00b80a3145a00a41a98cc3080e0bae66e8af485d3015400e8005047a0e9c572800100fe2bb41c480e10ed61ea439a82e90472324a174c055003a001411e83a715ca01fc5768001071203843b587a90f8e14bc2ad82db15ee15dc56c820309110b960c680fa847b001402a801d00c208f416d8af70aee0e0a11ec055003a01fc57682e5000a0184000855b029207d46498ad90e6e1d7c3e487ed070600042bb857315ee2bcc30e866f0a2216120a4c01d05ca0014030800101620254546803715ca14bc1cb8c4a80ff001402a801d0002156c0a48af705b62b641018c930e6e1d7c3e4800500fe00042c2861d047a2bca172c2e5000909ce5508acd15be0b4c000820719261cb43f8874f19f105de0bb8aed15420074002800115be09cc566855b040e0b4c64987370ebe1e7c3e48c330b122b9429483a708ee101c24282e5887211046518af684e7000456f8ad9043205dc5768aa1000a09cc2ab844105ae1ba403782fd0ebe0abc38a85f702ba2a340928033029e101c242879b0f3a1f543d487c50fd6307a139caf7003a05dc57681df81362b7a0d7cd1d0909038601684208137000456c82190af60014030890b115202341d3882715ca14bc13980e10aaa2bcc04d82e50f361f5407781ae8137086445481df013623443a9828d0faa06be3e2858c81c300040028ad9043222a4485808d104e15f461987c50faa1d4c3cd809b05ca2bcc30e892b035e18cc2428407081a038457a42e58d5a31dc33d863f08721c3a04dc09b115109ce000800512160e9c572852f15b20864030857d15f20d04312892b0b1a18dc3e287d50ea60bfc166827317e105de002801d000201fc0a48af70aae08f45798177159a2b6415cc203057108f61d5806103a315cc1c141778756018460041498756117c65141338a92124203fc005000214b42978af5196e2b9203cc05f04460ba203bc75f0e6d00760008ae700ee2bb41c88005003a156403c82e500fe00041c880050ab20174094814902ed01fe00081d10afa2b7c1038233115101e6573807715da001400e8acd00be01e456f822305d22bdc21e8923026611d203cc077000215f45738aed0722242c1db8acd003a156403c8aa1087e0ddc491877508ea1ea42bc87c7017a0cea03cc07715ce2bb4566801d15b204a403c87750f521f1c000839112161564002821911520d14295858b011a2bd457886130c4a209c57c828d00fe2342099c2e117fa0ccc0f54079800a017c00083910ab20ddc672843915ee0bb40b94077800a0074019800115ce156403c807707120e3457284251856310c2a482fb1542126448d833d159a0bac11e8af1000a32dc57a80010afa07d456c86211256161431c86d90f7e24c43f886490e5a238465a830502662bda175c005003a00cc5738077071200041c68ae5084a310c2a48499067a2b3424a84ed087230ac26482fb15422b7c10382d305d623bc39982ef0faa11543898ce3096a05741e38351824a006219ecaf1000a00042be805f012a088c56f8ad90c4224ac31c86df067e240217dc03300ba024409bc1290ca6006406584d7010b0f1c1f3407780f201dc5668ad9121600042ac8005040622a42c48085011a1efc41387f118f61cb452b81d904be09fc07e88bd0146095203bc079000a00042ac805f026e2b7c11182e900ee2bdc5508cad0eea1ea43e3858315b2001411188a900020a1c30e82fb11a104de56c81371542001402f890b00f200042ac82191152162404687bf0f8a209c3f887d50eda1d4c1bb8cad15ee026c0d7c4390dca0cd433d4137800a01e4000812915b2017c4858559043222a42c4808d0f7e1f1441387f10faa1db43a98377087205cc04dc2cd03be0bfc14488d080f3001400085290a5e01e200ec00115ce026c1c881af159a00745468559000a04dc172caa1087e05de19e8376826f0d4457b8ad905ca00041c88559000a05dc3d4877506ee10e433d835d15e615c43568c0715f22bd4208813686bb080c610826518a10d46002800107221564672833d8eea1ea456c81778f8e1cd448582031152162c0ec808d051a))) (q (ReplayFast.packedGroup 6 0x3b440845fb8a8a17be01a81ca8bd3082c0134345875a0d121f4c579056e0fa203ec04700f9018e0318bc28bbf159c0ec45cd851623422e3c06703a1171601d812284eb019413a45c1925624c435c89328b1715442c545ab821a01d22d3c5451879164e01e83648b1b1544021836a8a4b149428e865c8b17010c1b4445988b2114c25a4139827206da2c4c42518550d4e02083528b0f15846644583857e07322bcc2b70af115fe035872a8af314ec0db455f878a16ca2adc56d19150fa660c82fc82730fa409c455983ea168a2aac57b03dd06e615781b88a8f01443078cf0804f009c12281b4856b00b415a81b68a670ed401a822d194914be02a8bc481f31e3c07c452b8a9e073228cc0350129145e2b986328a27146c0e54511819a0f92287c05b012914362a281ca8a130e4448544f9895e140a26ac22f0129129e02c8567199112460188090881f15a420742398eba08e2244c5510395121603086b287d32fbc39343e587ca12b41f443018d5a0c0213ac27505d9120e0948c1c88ef00c40474475900230f2236c53f0b3d113626485008893132c34b444789920f82216c2270129108601b841f8a860d9a209c4b10a0d10462b585a0881f18bc2ce42ef85de2b84565820315a9102e26b8184871312cc1f1437789920f8c1bac4b10a050d76278819686a710b45e6435180c20e021a2c06105d10cf61e380a886770144131855b03b10ce631785a2862702dc00c4305900230d2180cbdb05b10bfe36f834885f713340c242ef85de2b6c0ff8ad085df081c10c8ac885db15d40f742eb8af60e12174c56d07090b9e0248c5c85cb1a0c5e042b98c320ce2153c055181d027e02c809e84e71a0c61742618a8630fa11ec6830d2106060bc8180832305ec0c842398d0a1a92111c6850d55079e34286a683bf1a0c34741b18d0a1aa2077c7b301dd06be3d987b083271ecc3c141778fbe1e020b6c7ef0e9503863fc80e0817b1fe405e41598ff21dfa078c80301e1055e3ea87e880171fc400541498f7a146209bc7b90a3103e63d284a681e31e8425340ef8f4e129a070c7a3094d02f63ab831280171b9c005407f8ae60dfa037c48b1911013e02c8cf6805301a43c4401d80da2fc2002c4d517a500060008005005201740278ae7003a014c02c8a57159a01bc0fa8ad9043201fa045c11700f305fc417406f809e2b9c00e8059159a014c52b800500520174037807900ff2b7c170827103d501e603f806f009e2b9c00e8059159a014c52b80050052017405e812900f20b340f580f902d901e60148005009e2b9c00e8ad9067e0164566808b087201e41c4805d00de055c57b80010ab2142205ec005009e2b9c00e805314ae01fc08d8a2d00de2a340bf818310d1022e0278ae7003a01bc1ba88a680ff0014014805d00de023c0188a2d15b2045c41f407980de013c5738005005201740008095006e2b941c688a280df01fc0378005011a022c0278ae7003a00a456c805314ae01744138117145a028c6368163003101be002804f15ce007402c8acd0446014c52b802900ba02f4043811b00de01e4070812901362ff2070ca2d151a05fc0c1887480df013c5738005005201740008391071a2bb4572806f084a0d946218549026d02f6002804f15ce2b64014805d0002024401b803300622b941c6846c80ff013c573801d00a6295c0148079032605c203cc04f15ce007402c8acd05ce00a2037c1b1009f013c002802900ba30040278005005201740008acd07020e0c230846708d6146c2b98aed15e601bc03c8a5700fe2b9404ec3971215026e078801880ff00140148af3009e0174000857d006e11dc1b38091099e2b6408d84b50c3a28b41ea8af10c66096412588ba80f3001401480010ab60174028826b03b21cdc396875f0fe21f243a18c3315ca00dc23b83670122133c08284b515b20f5c1ea861d013a0a92037c0050052017400081f5012a02c401b8031151a2b94516840f072e05fc483846f10e9013e002802907562bb40278acd01362b7c03c8129006615ec0378001074e2b94297838900ba2fd41c38af70872155c03f85890dd21f1417e87d5055e1e6c608814e80ff00140278acd0052026c03f8ade8137088c20f407f817a000203cc00507562bb40278acd0af600041d38ae5071200a402e8a8d081e03843b487f30f3206ba027c0010ab601bc00283a715ca14bc1d58aed071200a45fa8af7009e00cc094807900a2295c03f843917c2101c206814f15ea0abc1618adf040e1ba417e407f805204a4002803300de00041d38ae50a5e0e2402e8c7902e60064078808f03ea162460287c5080e1f540a78753055e0c1417e8ade80f30004297823900f1013e000855b000a0e9c57283ab15da0e240278a8c80f3156c0f381da80df000400283a715ca0eac576838900520174166806f159a15ec5f381f517ea2bdc2ab8301151a31f45fe406f871200141d58aed074e2b94000802917ea2bdc16a8adf0ab60b34297805d00de2a340198129182e10e403c85890f8a1f543cd8485080e1034175407984720002037c02917ea2bdc1c4800507562bb41d38ae50002156c297805d081e03843b587690f521fcc3dd87c70f32160c24284390cce0e1c66385730bde2bca027c239060100a6002802900be2a8403f805715ce15ec1c1800100f22b7c00280291542) (q (ReplayFast.packedGroup 6 0x20b6416882f03fa08544fd482f93de0824567482d95f628840fd8b229047248c23e891a8fe71fcc5808b05043a27ca3f9c7f3140a081c4ff47f38412081459843cd94660f3459a46ff8fe61bfa40cc06102411fee0878a128dff1fec37f881912c11fee4bd8965052221223f9c7fb0fe5207e291851b0cad206613d827f107512de25d84b9096e26ca401c4f70fee200a406c28f04fa2272401c811034620723ffc9230902242a3f9c7f310820a3c41c47fb852a0a2414d895e8ff30a2414a88aa8fe709f414188368dff0a1413d884289a7134c02b41c789121bfc0e383e48dcf1b9c5ec87028fe32f640ef47ef8a96073a168ca9d17622c841688ba08fdb30dc4e4811714011fae51b8113141103f600780fc81f7003c00680fa8fd300d404744f589ce039427a47638ec618fa3f3c1fd14291f8e1358b088fc30c6c0ef47df8cea11e239dc51b0fb113d62fc8690856313d425a424f8cf21d040a740bd8e7602f4158824e82bf055c336415b8806190a003c15f000e056a3ecc51d0c2106f60de80d304b11f5e2b281d8839b152c0e647d5842a2cc20e6c035039901962b780648c0b004400a808e8c07180c30247cf801a052a3e5c5450a820b2a3e4cb3315aa093451745e18a4217823e3c03900760b2a07ec00d01f90b0e16187988f8b1f144dd4107940229940838a328f8b26f435e89aa8f87100425a422389ce088a3e0c03302951efe02d808e8f731ee44d547bd84262c123ddc9f513ce084c4fe47b98d0226f2161c2c30cf11aae3dc8adb0d5628123dcc7b904120854564466589ce19923dcc9e903fa27ca3dbc2170436080458647b3871a2842067c143019e060a167c08f08ee00cc0c14239859e08e2134c405096908e616a826904710ace02d82b282e701740b941f180be07c23d8c0330595051e26981468f53059c0cb46818d8226e22b8c5710d011e9e2ec825882a317540a8467389ce19ca3d2c3cd16a9102e25486ce83df0354205406980d207ba3d1c13d028600623d0c51b1a09078601c81e08f2b017c3ca450d807614323cfc03b1825019603281f08cfb147c28d867c86d700f41b541eb80be07aa0a3c1470315181630285268f3b035412d478b89660f82381c5b90e0517f62fe85ff0a4d028610080a08dcb132c37246f989b61be23acc06d0f150aee29d82ba8ea70a243ac470d81ee1c3238ec4e70e39007e00f87528f37014467845df89d6079a2a7c0590bbd07262a781c88c9b134c326433b84060cea129c54b04a5122602184888f33136434d45fb845a17ea210c3b308410bae03682ea8f2f010c63a463f89ca18fa3cac05b04f11e4e27887918dbe141a37cc47d0df11e3e21e8a4e883b010420e86cc8f1b17740a842538076094c0e743db87aa0f6c25a478b8af631f23c4c05d182d1e0e3c187890436082452d478994d208045304783939e274410189d48f0315cc30342bb857606da3bfccbb07051dde017853d03691dd60d481a310cd0ad629e82b48ee7206409a880e8ee300ec2a5825303951dbe34a8823101d04e629d82bb02710b9e2b282e68edb183c0da476b801a040a262c4c50646077a2aac06d0aa91da60cd883a8e8b1d1415241e384ca078c2c3476781ee182a3afc53f0b41110e2d684428eb715bc2cf40a1809602842c346678cce1d64421828110a91d6613e828b1089199e420884b052e21222f1c53f0cce178a3abc2210b3d1d562d68c5e8bcf14842f34753809201d23a2c7230e891d361708c968bef01242fb465583ee0002268c4d10ca91d2e2bd806d1a19072616081c88e93172c2e985268e832f7c01c86788e6f058c0b380188e63137c3428179097a0382396c4b90de11c7611d80e50e391c9e26d84df13511976291851b0cb91c7e37987928e3b09fc38dc5f9178d1c5625984b108e51c4e5b78a15071e2df2388c51b0a42179c319470f884a0f8a386c08102411c2e26c869c8cf313640c34251862e09f41284273897219e4139425184760942077c3c301dd1c1e14b85bd0dd51c160658bde8da7132c27786d30a0d0f4e05583d2830b032c0c2470189961c12111c5f91792088a312c4eb0cd21c021f8c06503d506c627581b084df03b4137862507e11c1636e869c8e07130c0ef470182aa088c38d819088571b5c21546ff8a96072237ec4c9086518ae263862a8df7032c5f246f5898609ca378c3c307a51bae36086ea8ddb13b428346eb8be2139c31442f785ee0d1a352c4e70d49031626485028173031405c46e989d21a92373c5f3036102e605c80188dcb03342ee868e8d9f12c41f346cd8a920da2359c4b307cd1ac60668122879f0f0c1e746a989961aa2355c1fb16091aa636c85d68d4f1b6428546a58be206c2349c4cd00ad06ee0dd86a30d26095a351c1bb058d1a661fc84708d2f03245ef469187860fc2347c37507cd19fe02d81028baf175c34e46798ffe06bc27d46298c5206c215ec57706fd08f65e583ec8303139c1e1866482db0c7c3248135057a1d340b686f50ff6060411e80ab0b6a096a339c5f90361199e290859c8ccb06c45e583f08c9b051c0c3419383262022077c0ef1011190626681868c7f19a40f3462b89da122c28246258e821e2a30dc7951011015e0648188809b013430d805900ae276a30dc04d13ee01544ef404d8092012c0268aa48c2b14f40134601902e) (ReplayFast.packedGroup 6 0xe545b548f391e60bcc4714aef895a02a2576c017080231ca304c8270c1213dc3fb4ae781da0602304c3290c112b96324891a8c13182441342b187920ac20a7c015001a053a571c5fd0c692b861ab848f07712b7e29d8526826f04dc3234007991e001a3f0c099040d130626087e0826f1f3409b400b80161c8224dc6b909351df62dc84c30d721bc43be8bbd0d49127e2c98c2b05f502f65df86830fc230ec24f80bc89eb13d45e58672830317e40c045d789b2175a56dc2c306911e4e264879281a3165431c40bf817e034400c4ad989e6026c0cb8189016e1cda56bc4dd04e5127637a827d09392b562008163027a04ba1facbcb07e914ae295809b81ea026a237c14508dd2b4e26686ec8f2313b43c84ad189da0312387c18501961c3a38fc71f07e928e62768a38959f00dc0308090959b0a2c18d86c70bea0b92565c4f1099a141a564c5f10cc92a962dc84c492a30394071895080430b6c01047c58f8a2a94557c6c90d86270a552c7c5135e1aec4d84aa1990a22a24f7c8e105e62402174c06705d1227644e89ee9087210c25a49c993921ff2546c26300a20752541c05519fd29ae02182c094cf13342194a038056280a531c4c70929295e2788c82949f316425a4a3987f2122c23941bf837e095a2d6c6370b5a18e2519c48d190d28c62a881dc8e8b1d3c12387449407049c09c452b832e12a40c442c1858214aa4dec9bd000127be4f78a32882f1b6420b495d805a2572362c04b1405157e36086a4832313ac0c843c987b20f2229dc5cf0abd0c76362853a817b0c7405e423984d608e2368c6d102a11e9e06687a6920f241c5458263165128be0fb820f164d28b620d8c58944b132443d426784d6099c581418b89b2062a4ebc5f90c4b03b431249078bd60bbc133826514c51b3e20d84868d1f2b8c599824514711296264868e821304244eb4417899611342ea86ce822b15b41a74107820e241c4e9811514490366009800d01b10f461e884a5082d289e27885ae8edb09f41a345ab869a2dc20edc173002230e2010c02103f6012c3b681da808f011c2d5466f8af218f439087e50cdd28862778100940708042c34063814600e4031438180ce0e024fec6b90d4916be264850683af15740ff81d6879316bc05283c880f7018403d44098db210243534483884a120a4fdc425183927de01b836493eb1fd45de867283e315bc11381f093e70244019818a93db091c45e439b8736242a442c0331871210e09581868fc702ec421431381860c4a3dec8851142066c43446b589de1ad2177ca6b0fc62d4a0fcc2ef03f2082c10781f7161907e64f681f90f7927c6105800093df09341228b44921303341f148db8002236c48449ed960207f459849c595fe080c56947f186421fc40d844098f32109c33c40e1881203821cac395141926f64e289bc93d7175438545d78db6175a26bc3090691061626b81848a2b137c28a49e9984e13ea4e5cb1b07d6297a084c109021a272a4ebc9d70226289a43ec87d1671279e276847093bf2cec56b824d14611d3e29b874e93b7091c3bb49d1848e26ca297c5610a5d057e0af87328f670e6c3d949c98fba189a4aec41506a921f65a7844b155d1fee0ce887c83af0b5413281d68b771fec533810d140514ee19085bb0976077a013c53b048a1d14013494d92ba25324e2c20f1389271e60580cd091125762c0895c938b26f41098b2c937b2d741058b428d37132c34d49798cd225e23edc3bd1215160e025820103c514662b78526840b046c23b41dd807e160a0a4c2050fb501de31e82db029201dc0ee441980c2146207cc4bf07ee10641e184e301f1094e1298122932b19a44ca41e38c32078a4ddc46108d119de28d86769367159c0fb879b0c1e1dda3a8c23301311d3e12381b48127017c01a821f0125145636181e68713133c1c4843485fb017405842a785a60bf43a785150c1a0a9a28ac7510e9e31bc306851493570b3402749a981960f924d0c3c507cd266e02d80908c9f08b43b845158c9e1454297498b805e14124c0c2b716e925de0fc89f892eb00045d882b716cd1f3e00a87ce92e7033412c450597c60d52257c4af0a091a6e36e869a92db1b6c0a849698ada0dfa340c6c30d010aee01582ba92c30084000416d898205b24afc7a30591250e10781f7162d24fe2308384927b086410b820b13e11d7611d875c923b004c00680dc921328040fd8b029147150c4514907820e043c08589c8870b01ac1c248df8026003406b4367807a0d9a1b5c3df06d5237610a81fb162d1d863b083468ff71fec53c48db83ee08344fc469f89b21a7a46cca9902fe290a453c39b16d91fce3d181868f6f1edc3f9485d84ca2172451c03d06d11f1e2c583e481b71f1c06d43cd879a2d1244ec247048a29122a6cc0b06c630ac2a682ca911b28041028b0290df15042a282c690bb158467948598a860da2425c669134d211648e847d12491ede3db8845040608644fa48458f6e27f40ff8a0a9087031c00c48418a9617ba2f3c51b0bcd1e963d28b5e907b0234090483996f62e341ca8a128eeb1dd444548378a920d8a1b5c54906d520be18c8317063624f23ddc061006a024a103c82f040e20dc0fe82150f75081e417821d040e1eea41bc9eb04122b2a417c82f106e07e410887ba906f2c340fd8a0a905f2b84568820513e1))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec3fa87fd02ee03c40378a33121622f448d85bf029d03c65de87190d7a130c34288bd112a248c2df817b09d6177c1e180f1088a064406f83d3023d03e63af89310d0a1b6464184090d4e19e43cc84ed08f604c432288951246246c0bd80f883771bd445e4167847609f4275889882c724540dd890081730d740b38163017106ee4948707132606ec495897f0cce0c66413893306661eba0ddc92b0e0e24a4349897f0666264c333893310fe173446b855f06321bac498880b0b6a132c37b869d068e0cbc178871311de0bd40dd88a8932724a4383833712ff240444a819f104e23e4480492f9112066c43648f98d26210e421889491af2b3446848c39202228644a819f104d1c1e48a892b0e0e2402378c88710ce02bc3784843833621fa383c7070d0e179445288bd052e2d12383c915125624a448088bd0e0e24c4369893285030a0442188fe85030a2c14088b089d30f0c27448998bf203b45e34853833621aa274c0ed0cc909be274826e8fb3265446147018b6a1c023afca671265179e0f485e70c6a15a43ec85a08bcf179c3af484b85ea23ba41bc6a9126120a607d899a90270a3c4094819906e309431c45c9866a24ca09ec187027a172236ac6d515951fee35e893280af030c02b42a1852e0a8440a47f789ca248a3d7c4f511a11e26480878790fe0694413472d96de2e341cc8a148b9b173448046cb8706322c40c46bf865a0c3a348c5f111a904d643988f9026a235a345c573198209e2340caa11201199e48086c11265197614589008c230a2c14388a089530cac49940c992622404363892a807f1b6c01f405781920cbc02b418b8316199a181c2991309047618182c4819f03844d34057819e015c0c184a9027a026c0cb8789023917fe425899e8baf19a456245c9862606222decbbd132619cc4d845b9862e0c544bf452592021b2c49541ab8356209a070c5c901c11386046812281c3038444a43cf83462402070c1a301c20c761938900832717fc4d240f781e603dc00c414f869a0f3a0a1c4f710a61a0436589c081c3149419589150286235430485250652053c0a188cf1112067443680e117be1a5c05588ab0b7a064a186c7c30031064e35f86e903261cb2070c1431112053c46786bf11a60384455831d0fea2ef437440e18286234c444819d10da053c46784d3119616e40bd86bf09be1a1425c83c313fa20140ac8bbf01c1050e2928329029e241c0a785d7125e22642708829061a050c34b88c104df0a0411d83c30bea09ba0a1c14f0bae24bc49a8611118217d40a146118bae24d40a7892f113220a418684d3123e16e427084b901da1a443c386f302b22efc3d783cf0d16103427d45d7829e241c5738894861b053c18685c986521492186c9e9061a1afc3fd889283e7067444a414f91a21494194814e834f069c413414f89ee053c3fb8826829f149452a86db06920c942eb870b0f3219e45ef82c30b9202dc01f865d03e6053c308810304cd295629283291266225435d8ae6855b23bc15688e093df023444d48299052068444c49e99106067444c46518652175e44a85d1833a21fa186c895033a2b9c44141e993d218e201fc70b0ba2175c01f87990b921944192834917be04fc18683130b2207a4040823493d3179c2d64835810e048a133c83504ce29941328a5e914b16e42de88be913f21a44528135113d26962c786368d231a44446c5f10bea235241acb471636098c53f46e78d721b9a3a9c88d106901de02a807683171d4c082818a92bb0e9c567420580b6081229cc53912b908e6342823880ef159403b4139805604e24ccc6f5116103861e780e10d15265e5428b2104c62d32421c27d11751db643688d3154a233a371c3170ed9149648081a3112a24040d581a30a56265c27b832f0a4a209c06183370e260c2c3718b668a4b13dc41383370a4a210a4cbc6c3126625f619b88948a57240424ec1a910fd0b9618d849c82870c8414082e4818713cc56a8143018602dc04d81cf8e6e065a0a1cad5028614ac39b809b039d02e605c825a90a327a433941438286060a421c4f30e1613645ef87410792210c56c452589e61b8c26c8bdf0cf21d0456c813d027e210c57683c90a491d4e3a98991053225ea3a9c28d04fe260a0e7caef0311062e1508753052a25f201fc1cf007e00ec0c5483590a203b441a4977928600020f9c1f30ca2053a010c5650041241e49986bf12551aee49886bb12650bbe48382ee92a7265c2fc89c0929f039407189529287250c4a7495794aa29a40fe8a5a929f2c0c0fe8b428d3312a466c45a5821e2a021dec3bd0772150c61e442f87fe0f6a10ec51f0b49086610c821d14010fe61fc842f0d320242217c037006610ba34cc05d00c21a6233ac6750a4d190e1ff86750c85223607180e512ad1ece3d9888d042e253a4b3cb0916a207f456e46218002188450481fb16151886108897684bb09743108b990c3a2e8a310c6190c422e6a48bc4bb0972245a2d6c6370b5a18424a7c1ff13f1216e50089f9040628521cbc39d072e2832429c9b10d7e26b2410c0e301ca253a3c5c4ab0f150a2615082890536259a3b9c77310411ece5048b0b04022cb234fc5650a7a0082292c5250d3d1c4e4f788ee8c9326644d786491349176e42d88630c92214a2e7c5db0b9e149a20ec3e3083a0f9a1cac7130f66) (q (ReplayFast.packedGroup 6 0x6063398181100a202c06f8bbf0dee048437a82f713dd09ce45f88f112060c5c179413f81c2231446988ab0fb2135c37a40bd81c2233447d88b9124a0c64475823b0b7e09f405e40b5816a246448788c104e624d205ac0b50a1e13ec24088c7121a22cc47a88e706420bca05bc32f17be1d0409f80b701360e5c0448120872f015c389867b061613dc24b87ff165e2da40b688cd11f609f445c41a983520e5a18ac4d310fe12e4070893311a2248c26e8315122906a625c80e1085206a447b8905019e1c9c46283158bf2214418a8672885321dc441886d10e619cc0c0880b01be1bdc09082f7011a21a21cbc4b901c20e5c0d4890511ea1c9c46285d710a10e5e25c80e1110621e4436887509be12044284315900a201c379839685ef0c5414182f687a3146c28e876484e7136c13940ef899e03ba19ec4390bfd0c66070891281a3174c068423988f608e20a1c1430f7102d648b80ae80af0abc02b40b381820cf2001c0b5000602ca15ac9b513860c644d14273890209ca0acc20f041a2852016c15908520f42005c02d00160ad230dc94d12b1181e5608b95087e2e12300cb5f048e2cb22f3c03d02450e5e26d839685e709f417987628bcb068c3ba45d7890223ea287c7ab0f5a2ef45df863f0a1d0c660aa83188b9b0a6c14a89628433106c1ed421784322d0c10b8a1485270a5c149883a8b570384491455f933223da28ac16d124506ae0d589008a1f23a445786f511e103ce07983c7017602a227acbbb0c0d13ae14f8291131112f64b389c5145e259a25cc4bd097221da274c29d052622c2272cb97158610fc5c344d797b21452261c4ab0d650d861b08904838307043d844bb8d8624ca25bc4390cf605b427b849310462eda0b6c16d1265064e0c9874901a22b8a23ecabb08962dea1a3c05f011d015e1a388d100ae11f422284bb112a06744418325096d12ee23e8445087213dc326849310462254499832502e219ec47781550bad12de4eb887088fb0cac222c3cf112910ee4a78600868f248c2048609033a0d1c070440980ae22521fbc1230a1e047a1f8c11f0cfe048a1f6c297115503f607e899a87a713d448a43c38e2e209c38e88bc872f0f0c1cb405780ae0e421cbc73108760fb21c8c32912010d8631f88e480af015c470431b819a17643e387a680af234419b805683571b2449840c38fc6048a02bc1ab00ae030c34b849c835f06a44a340c3926613dc0d480c301c222f443f892304fa0cbc32688ef0cf6208c2498669169d030e382887e80af06a406181ab00ae21fa061c1ab155e06a40d788c1126a220c061864d0df6249c48f891908fa2b5a0d7c1a909be0c6c25d81af10d6030c32688b9116e11f442841af8976137c1b080e107221934339880510122efc0d786f51226244423e84fa872306a443b89f50de90d860d483478df621fa18dc4df1102030c32686fb096e211442843198cd218fc30d86f885eb0a0c17a8762826f16a409b426d8196047a128c20914a508f65098239872e1cb20f4ca1510720e4450841d3801e1daa044c089010600620e7c12918c106c6345838283231f0c3f1414f89e6073a077c3e507ce0d841e38018817b0c6c17980bd0ec102be49480af01de0ca40a7817703221b7c5694191829e24545fd80ab02ee12a456986b70dba209c1e184f503221df419388ce832324b40c8889682ef12a419481768323038c564417990ce0554438416d8cd223ba0a7c431104d03c647e882481df02bc49480f101de0ca425486df0a16123448589150dbe13b428384cd0c56142c246881919060d24178814f064e0c94498816d09ae246c47788a9112a23441a680ed03a605e20b6c91b11c20ab40b6887e82f329bc1f88b0e829f1a8436f84ed0a0e1334285848d1906053c1a440ef815e0ca4077414f864e07a42f3822f029e0482077c0af02ee03ba0a7c14f024505de193832511a217e40bc40f1925602bc194891501de24a40c880af01e208e43498163064e06c2078c23902c622942f2806f1262130c0788177099a19045198c2b0b56242a0bbc4c303761c0c3fa87fd177a05dc37486f081e3223c07888b6847313b40efc4cb0dba141a0ddc323064221aa0c8c0af01de0ca40c841b18362225c43388890646139c37341b18be206c44028bbf09d21db20c8c327064a06444908893119e275c47641918be205e649188d111de189444a41638d7224c20a7c91d0146040a078c5f10fe103be25480af9202058c49480af122a1e1c077868711421b54098831881df22842788c83126102be0578914817308ec13e871a815f24a40b180af11f21aa40a7892902c602bc47c833309e202e4263806f0cc210cc46889231266242c272836f078619cc2fc823c817324a40b180af11f20ccc41b831b098603bc19b88d112660f0c33985f9100a2efc0ef85b50172037c33240ef89861a0c199869301e22344491891b10fe13941fb817901de19ca078c337126502be0b1892901e20ccc46880f114ae02bc0a7c33702631fec49840af8262295c19b814f117a16fc37a87f50ffa2ef439e867304a202bc441414f905e24d444088bf09ce17e43398179047609f45e3880710161cfc37b826d0dc60cbc11c88f082630ccc4688a5714ce2b2c35b89330ce620145df81bb126103c6078884281f3214c44340f1899a1d7c07c84c30d7a) (ReplayFast.packedGroup 6 0x320c05e42238a86088a0a1c28f050622aa070c0e102850c561f984a307dd052e0e983bf029505564ce86a31305043653d810d1429044643e843f087a2ac2072caab10fa110459e407b81c603944a4402d897e00b202bc32917f602bc06587170952015c26681770dda1adc03d88bc80af24ac18a84a902220b34057871717f6032c19484cd064e1e4407f843b124605c4526866902aa221c02b8888862b12a40888bfb015e032c19484cd102221841938791102e275c4914111864a23ba03dc5f109ce225441380e30532126c3148701126101b614083ec808718cc12e8860803b0074088857b00f6010c09080b680871544021806d0af60e1c138c64b06290076138801d065e100c23380ff06d61d2c2708cc088cf15443a58cc10222100c2c6846708d60e8c2bd834f003a15ec27b84c308160f9c23983c50ce913de03680a30eb2040a235c4c907ba13da233c01d0af6119c0b2834e88cf010c201858d022233043a5857b00da006405184f9010a0d3c233846b07b513e626484f789c202da27ac87b0179100e6608357015d04462bd807b0fda0414021857b00da154408880a3003202bc27a879f0806121c61483868807100420181a115bd13d608880af07ba01b405180d50fe61e5a279c57b00da13b41c344df81da23fa088c4df0232137c2bd807b0222274a26fc57b00f628040868a6489bb0e542e38636867b0a6c19e44db800228241068b2c867b0a7c142899082e7021c040801882df01740b9832f02dd05b60b680ae85cb004400a809482db0cf405e86e505ca05b213fc95304fe1a4226cc57b0ade0e521bac37512150efe00b801502050cf619e8122831b06341df890a89af2cb430e8b6089a7281c0fd8b0688530ed421444cf8a92310a1b7c36f1215132e3c980bc8977123405e44b9891e02f225bc9df096e28ac1238a3e896f09141258ae8885f10bc3a444af8fda209a255ca250179128643188650d7a215a228c8a91096240209dc13b06d10eee4e3850d072b0eec1ca434d869a242a227c4510942113a24ec5d90c71125e27786d70b5d124e25584ae890313b405e41e983d21f6a222c08f013201841db40f589e603d43d44429845e168a209c0870b891026079870d0fc620d400c43d3974e2eb430c8b4a872b0e5448543cf8a3e19da1e1c4cb0179068e0d187c8872f15b438843078ac20c1a1c8c86110ae1b04432437596aa2d5c1c78a0886c307d43f0433d819a02ba128c9c9098907f60fe89d514c207ec52c41fd84a2273c0fe89cc84a3085412843218b620f9a18fc00111ba1f9c4fc41e983d220e41ce839316f90c761d58350863312ac27c43178d9a12920e7c425039d0c560378a3306d10bde198830e85e70ebc2d142e5996e001215ac8431201026e04d835c856312b420942ad895a0dd2150c6fb015d09fe2f98d0e84fb0ccc468427389da1b7c2d7426f8a361782127cc0309e9090e38b80ae8277150c2a48638803f007c09d85f6847b207c64f423b819a0f942c58972847303342ec83e484470ecc62040b989ce02e201fc03f137107ce40f8bce80d701ac02e83ba837b13bc2858a630a0d02be01f80ae835f123456841ab850e0a0c42a41a98a8a1d5a0d3c5d90379068e3478247049628a20d0c067048506762648908831b08f411c88a70e59061e0c3818d0d8e1af44e0418d935a1ae44d84187937e270c36089ae830316f43fa40bd807e24a205bc03f10bd015e13f823b044500fe01f8609016e068c02b8894816f00fc05b81a700ae07ca05bc87f063a234401f80b703020f0c05e4181817a23440c0803f07a5060605b882682f32f5c1aa40bd817a24ca0a1c83301ca2552070c0e301c103b61508825052a22ea05ec0bd034625f205ec32b120102de01f80bc816b1d241f3403f816a05e401f81a1016d0386076884e819f01740b740b5819e0ca405a40cf912a068401fc03f104d02d619b8803007f038405a803f019e25b42d540cf819e1aea070c907019f0cac05ac6b709ee02d40a187c512021b0c06789eb035d033e48086c3016a00fc07089b6816b149405a803f0d6e06ac067833713d61792067c1a301c20cdc4ad40b5816a1b440d540b5819e00fe05a803f0ca105ee19e89b0816b14ac01fc03f016a0cac48340b58a4a00fe35b817b0e16136421c84f7016a0cac1948adb0312061c01f824f02560ac205ac0b502f105ee35d832b035505e625d890082db1774288405780ae1bec24e8390827f032c136805b024502f637d8056816b0cdc222405780ae0cac05e40578b5602f41938179016a015c48a8181027e238c57388d0827f05b405a813f00ae05ec070818d09a624cc49888d1117a0ab434285df063e1d720c6c16d0cf613dc32d882309260ad45728bb483030c9405e41798ba202d209fc0bd065602f41938915016a04fc2e8869711a224ac573826f118104fe05e8327065602d4070813f119a0c645738926827f02d40c680e1017a0c940b8832700ae0cac0ce86db02da19ec25b8ac7007e05e205ec3cf016b02dc44a8333016a015c07084f71046124c197830b0e262d6a05ac895066625f405a80b78652225205ac315081206a4204889501c2137402b832f016e02f405a813f1232230446a8905126a23cc172413f817a015c09f88c9116a23dc2dc82f311d104fe05e813f04e606041b08bd90abd))) (q (ReplayFast.packedGroup 6 0x1e845b040638a8614fc2a085970b3202f42248063044e33042a4803f024e1a240af8623137d057e2de8b34824f10f45bc406383ea16642cb8021024e018c2cb853f0a821124064415583ea04e45aa8b71166a2dd4311824706820adc0aa4139805e1ddc30085791692091c5d24129800214442a4857906e9049e2a280010a86150428d852916f22c844ba802f036e1c84306812709be04a43d0825f0a9e2e1c0f6817509f504a619a8337175e03fc0288a84824f18342a08bb10a7e2ea428d8529060a2ebc2b085a900a21ed4542863d19162ecc5c389ab0439043e4c589da81af1ab440040b7833e225203ec73905aa159431e815e80eb0c0c495406380420d22025c5650c7a10da01cc61f10b9008617c8225045e15142a1853f0b2e16640fa80010a22008401f874f0e4218340da81f50b32165c2a1822f044a0be42a2800100c600e401085410a92144429f803f0e9e1c84306804b0e5230241c78a9508ce14e2025ca0d161e2dac362854f01ae2dca010c0630072151400082f9044a08bc2a1853f0a82166429481f5035a012c5b88a0d161e2dd45498ab7048e049c010813916ee101c22f84948097018c1b6803908f61514000853f0a82166428d81f500962e9428585c51535012e1128063035a01f402580390a8a08bc2a1851100020be42a0859903ea1d3c3948ca7181202dc03a404b8096012455340b78a3614a408780af07960d546458a49082a169203ec0630072151411780010a8207d450d89d90b8a2782031c545045e150c288800105f2089429f85410b32147c29481f500c616fc03e8a1714261d3c20687291812119c1aa407d80c601341cc8b15171e1d3c390860d0d8a2e442e38a790b762a343cd8263059a15943118b9518ee13ea031c04d16e22834587874f0e421ca43068ca70d8a2dcc2e3807d14dd01360268b6d141a0e4c5b5404d809a0e641c78b7a809b28441c58a12807300e4057403f8b062dc201cc03f0a8a08bc2a1851100020be4112853f0b2e166429481f507ca00e405b8499092a0134223846300c604a462380a509d6048400c81e1055e0c2402281b703161c8412f860d036a1f5c11d40b7879614a420380b7047605e439786c5037e1e8412f854f16fe2dac282874e82f32fa439183550e9e2dc205bc529141a05e40da404d844a00fc117804d016d08ee587838f162106fe2c68b72836b283450889f9094e05362a780d784be1e8205bc5430a7e0f942cc8499088e029401f8545045e144400082f9044a165c29481f5016e041411d89a9029a0abc18481b705021c84394860d194e01d4508854f13f102de01c82f90a7e165c0df80b701ad00fe0d68545045e150c288800105f2089429f85970b32146c0fa80af07960f944b4838302ea005401f8a390f9e078406580b780ae03b201fc51b0a5200fc24c8407036a0a6436580b6836b06d43948c0906aa28345878ab700422dda17cc225045e15142a1853f0a82165c2cc852903ea000459a8b4909ae2d045818a010b7a06b45568b45166a24ac0ba8b4b0c7a159434f8a830b6e0be22e2c415140516fe50d83991725129e2df8a1113f2129c50c45bf871e16343628b108b7b28041c78b368b73146c365458396fe0e3c50b44df8d6a0cd43d0426389be284c58a82470e8a160c1318b910b8e29e22d5c2c9062116361c78b808b03133409e448f86ae123c1bb455f8d8224022a8caa313ca07ec55445499706286c1c78b748a6f0e6c50b452b8f960b2c40f85a08a4b14dc29e8b708a2300044b0802f141904d609a814d0c922a42287c7a5146d142e5c78b7f127e2afa27dcb9716f20e6450f44f9865a040a273c56d0d95137e26b8b4089272d745aa838d16ad11f61e383f0887b287c1c78b8686070cac4464163865205c2036c28100da2312078c303015e1c5c3c6843d1266040407f843b01e222340b18a8a887b0c9c14d430386560a6a079c0f3028b061409f8144853702bc38b876e826304c448040ed89be03b4181881c852317344b88291130901ee03d80bc82f7181c23e8441087a2ae208cc29b023211042258a7282331e3c525407b89f2124c187807b124611440bd407b866a041408c82b3066e01ec187845114d905ee33d817b16c90a6e53a8a87087e29420bdc4e7053605ea27cc4f9023311441878119141113e6082809889ef0f7c27b425b8bba096a27bc631031901ee03d829b104113ae5bb8b85071e2872144c105051206aa14ac4eb12c60a6414a896e89cf25e44b544d794020e6459a44bf94020e4c59b44a98d5a1e02251c0af093706bc05e4493835e02ba23fc50b017911ce24989e688d70ca407f443795060b6c21b4467879602ba222c35107020482201c4ef01890e86222818c869b1224223877117d900b61a683a1005a1dea0ccc19907db100c43041998c360fb40cc894487db186c1f681991275100e1f6883e87e724dc415819f12710fbe0cc8768867b0e345ba431783021a32146c31706ed06ae1f7828d107606ac424428d867a0a344b243ef92de0cf443043cf879e10421d0c3a112150e7e1cf890a87330e6448543ed8b02242a039c07312150e7623f890a87270e4c485438f871e242a1c6c38d12150e2e1c5890a86e70dcc485437186e2242a1b5c39d12150a1626b8b5c83570a140d5430783be02f2028c051060d06a62b781a88507) (q (ReplayFast.packedGroup 6 0xd2c0a683df04460f541cf811f0ef2037c07b878507fa0c5425a85f109de24ca005c0bd054200bc0cd836f06a202bc2648b6b0016037c08d83e305621adc1e08ac90b91002e0bb82a1015e047c53880cd0c9e13a403a80010f7a222c0408409045e03a4075818f024a2d5c0058ab918f22a52017c2a1015e052c06380bb0236053c01782b483a729f45cc8b7f07d601f45d140f994ca2cdc5a183eb03a501d614b80f8805f0c9c05e80af0296031c05d811b029e033426486ed0d6e13b4062806f1466184c118842b1266077c03a81010d4a201c3ee802f04de16d409981ed0c4e2dcc1c68b80805f2d1c3098ba304ba17ec21481f300020b1c0178247115908c615082b483a701f45a3414b815e047c02d814b03a608c425983c704a60fc413e832f04aa021c228830f0c222cb212ac0190e6e04ba129c1d30542093e19982b4846302f403784c914662fb41f3814d0d99074e0578329064e02f408f806f099228cc0e983f1014e013c3668bec829702f4057811f099228cc276806f054210741188329064e052a118c0bd078202bc08f80df09921bb435b82310da62b24499423b911a2d1a118c0bd015e0a8426486ed0c261b8419b82b4844b0ec4232421d82ee0ad20cdc17710f223ec0cd889083c702f4264856908862eec30541e1925e23120edc0bd099215a412741d9817a048c1da83b306ed075630980af019a01b20e6c291102a204c40e41c18bfa18ca0dfc641017906d655b8ab9071a2af20d9cae1017906b655a843f16b106ae09180cd0a19067e0fc81cd0f6d0646129823482f3063424486aa82af28045a0836b097e25a45a141558caa2c620a8c859029b00dc2f34149840a095209cc00f001a00c4237405780ae02f2094c0cb08b60fc2088c36b140103f614a884705262182004c5a300122f72072c49113e5036e2468177015e1bf449980db01ca04c449186fb10fe24c4480832303362254199832f11a223bc17a88a9107a138406f80cd017222f206dc0af0dfa123406d80e5815e1b640a840db82ee24cc05781311202209c3c480b70e2e035e45e80858e3a09f203ec3390012103a03bc11101c9018e05786fb0e2e0ca41978333061e1bfc2288b2c80b3143c4c3405183560a74430404f89920212023c5a300121672022c3dd032100e65b88b99071a2dfa017cbab056e2d82010c1bf143100262a280010a82150c2cc80091982089c2a4802106ea0adc16388e0801300242a280010042150c29f85410b2e166428d81f500722d7c5b88ba5163200bc2bc87210c1a01140f68c8b142e29f40a4805101ae2e9a022c0210a7e00e45af8541174a151400081f50a862dc401785790e42183458c85970b322dfc02c854f009e161c0bc4039801200842a0859700c600e440086ad0d4201145968b03169207d459b8b4b00b201f2022c59700721e8412f88010d4200243568545000200842a185410b32146c29481f503da322c4b483830afe144421c804501b601dc39787330e6a1c8c0ab8ca7036e011c5b18ab316ca159431e82db0ce1036e5858b1d154e2c7c16b83e880ef07540ec856516ca0b4c560403980c6151400080210a8615042cc851b0a5207d406d81ed191625a42bf8511087200e403b80fd00a229b453f852f149903f65858b1d13f22c6c5538399162a05d458f855d05ae19ba028c05114322d840a48399175a05d45c84077961e2dcc0288a6e80731cbc39181b700721cbc39181b70e6a329c0238b63161628245b08a6d15660e642d4826b00ee2d6c0ba8b64808f0adc50d80471501036e2a280010042150c29f854103ea036c397872302722cd206dc0210a8616640fa804e813f08ec4fc404f965a2cd45818b370716016404f804f16821ce455682cd1696118c33e40638012151400080210a8614fc2a085970b32146c29481f5048e08c40f680630e4218343f2814d020a04a407e81f5048e018c390860d01b62c2c2a78b5681b704140fa824700c61c943e687210c1a05542a78b6b17062e0415b80510c320ae43238a71133a28f41e586a301b505560828b1d16222c6c15b83eb0c32297c4ce81c1133504a628d81ed10021e8435686a104be04a45858b1d16222c7c2b1863d0cda19ac16682d70872076c553414d83ea14a42a0853f0a8600842a28001048e018c39287470e421f94306851b0b3208c40f680090b2e067c0a6815501fb097c07e8266833f07d429485410a7e150c01085450002091c03187250e8e1c843f2860d0a36166411881ed0012165c0a6815504ce046c0c5c3e5015d055615286191702153c58d414d90021e8435686a104be0a8c094833f161504a62a78b8516ae2e0c16a85650fa5018e09c81b3007326045aa40098a8a000401085430a7e15042cb85990a3607d40318105025208c40f6800917522de45908b4d170e04e412380590e42078c306814d175d002628d859900c600842a28129046207b408280010a8614fc2a0859703ea02f4224834902aa1c84392860d0e8e00245af8b4516322dfc1a080590a9e00e40bcc25f0f422e8a004c0090c46185c5818b37029a2d1a004c17900122d220bcc247054a0aac12f83410f422c2c1328b608253018c0828545000200842a1853f0a82165c2cc852903ea089c66085110252152401f812702be1c943448623048e1f343a382ab0e8a170c1a0825f0b52) (ReplayFast.packedGroup 6 0xa0c0ef827d0c260ddc1e581e3072a18c403e8020802305741bb84b9015e0f2c17c81e303be004417283fd07ee12d406683bb07ba0f641ca85a300fa184c13e828300430f3c275801f072a00040af851100421494123855d026e191c31d863d0fa215243778541037219620aec4b9028b078c22241258242047c0308ce88187003c0098017012a030a089c1df0e1e0f1c0a240d984ca07fa037c14d06d100fe06d800a803f01bc00f803f01b230940228859007a102c09281130229049650b801f16fe0e4c5c7411380de007c01f80d910b200f40208a17021208645228a9b02fe044c40740d9824a285c1c980d9171d049600f8b7e821307b40a88123029a106c243841e81b3078c1f4406f803e285c5cc801b16fd01260bb80c8803f007c02485371731007e2b68cc10afe322c00f8a7d00fa08c413c81210875007e00f810512d212042b68c8b0e56042408a806d008a036200fc96904aa120421c857f0e5633042b6847f022a05d40368ba70f9e285c58c8abf15360b6c00f81f503f616842a28000809301245cc8b7112d21cac006806f10b101fe30782ba8093285c5b8836b171e01fc21c81e308be11842c58ba7157e00044b08cc1009214c410a8b1905b62a0c39787330e46323c0db85f702ba0abc54d812513f501fe1758b19070226ec0ba807f14fa2afc5d38ba304d60b6c468832d11dd0d061888681151d0be60f68376851b0d745a140478a36011c1bb80f3072a0e7c169849482cf006c4ec40f3815e12ac1a08177056a11fc1c582f912660d040bb86b709560e3c01b825101960a34079816712010fa61b7892287cf063c23f434187160e3c240806f06810f8e5cb8a1f07262e1a1eec3fd090d059e45e889502ce23421c5c38f02460e7c1c5847f0016063c0a681e9083e032c27a82b4873f077c0228592871f0e3c005439980be10b21c7c38f055a11fc31882d7015d0e3e05e8383071703a4240844487070114057437786ee09540bb437788fe095425c847f06ee0ac40ef80af0e1e0ad21bbc1a108fe04540ef849486db0ff424a4181830213121a6c34d15310d7659b838d16690cf65ce833d1705022e1ae838d166e2a540458a3c86bb28ec59a808b15250d565c28b9f071a2dda1a5cb11071a2c3a0d2c3f3034a0d2a1a6ca95071a2a4a18cc48103be0fe205ec31901790d1602283e507c618c425880c685d30d14174812086970fbc4a54341818a27da191c95110c106663b78225033106960d2883083ff07fc6794321890212cc25687150b6211c425480c686330c645b7838b16f90c6605e8509013a2daa18ac04517a905e637f8178817b2db45bd838d1719013e02780bc86132fac05e4305891e02f2181c5810179036e06d80bc85ff11cc05e42fb869a02f217cc40301790bd627980bc84e709cc05e42d7888e02f2146c28d01790b5624b80bc85a71bb405e409b813602f2166c37701790ac615880bc858f0c6405e42ad855a02f20dec1bd017906760ce80bc8573127c05e42ab8d6a02f2062c0c501790a9651980bc8547129405e4299944202f214bc41701790a562d780bc85271a6c05e428b889a02f2140c42b017909f621980bc84e32fec05e42638dfa02f212ac62b0179094e64080bc84a31a4c05e423186ba02f2112c2ff0179086617d80bc80df01bc05e41f397da02f20f6c4fd0179078e24580bc83bf131c05e41d58db202f20d7c4ef0179068627880bc831f1b7c05e414b8dae02f208ac507017903a628180bc818f140405e407589fe02f2036c4cd0179011626480bc8017002c495402f817a15d426487550642149a005c0bd015e184c150800b024600bc0d78177008a01b40ea8075168e17d413e81e080eb02f40f18a21075e0312036c2a1005e0ccc05e80af035e0872022c0bd015e00bc0d781770542093c05e80af0016048c022839507be09743098a2102021abc2d74045817a02bc01781af0016048408a80bd005e02bc00581af0242068412e806702ee048c06682a10c260e1c13786d3049e02f4057802f035e05dc005812303aa08ea017c0bd015e002c0918121099200bc27680c5008a019c22981d10e5612d41e4825c808b02f4057802f00de1324376800b008a01f40a880210be217d4499827d065608c2022c0bd09da048c06381210c260e5413883df07ae146c28e825d0ece0112017c06d015e1114005812314022cdc0af801b07be01d2005c2a1005e05dc005808d01d2184413e82b481d30a840178177056a184c199827d0bea052c5a3400b817a00bc15080af0c260d44005857d00da2cdc284838d01d22d0459a84f106660534075825d02970cdc08040eb84321b32036c17700da197413e406d82ee08c2005c02f06a205dc15080af001616d403a86190c4601b40748b7d17022e1c19c822f045a2d5c0008973067e091c458406d817a00bc0bb82a1015e1324309887b066609f40ea806d0c220a2c1f2897310e6089411688d880eb02f415080af0c262cdc5a180e9144e002403e832f07a60cdc28a400b805e0d44150800b168a2cdc5a1807501d30dbc0cd40758666110c19b823a801702f40178177054202bc309800b144e0ccc13e86b700da0a2c0b68873120617d4128400b805e0d440bb82a103360dbc5be8b7f0016078422185f51701002e05e802f06a202bc150819b06de2df403884c90016)))) (q (q (ReplayFast.packedGroup 6 0x10424d8176817f011405f409d80820e942b6804503ea027405fc5271776172c2cf40b385ea031204ec3a9074a018629f80b28087010402180610ada173c1d480b280c303340fa809d00c211da059c69901890276021801d00820634044c4bb0111010e0fa80e7003a01041d2804501a603041eb80430113079418f401d808201140fa808906b6122405983d701820074021c48106f60c3200ec1f50112122405980cd07be010408880bf14d600141ad83590746039c00e8043013a0d3c3c18125008a07d41878253065e17f421d412583760c9c1958100808703342b9837d0086011427a8c6d04f2253c3c140b383ea0224244804106b204941bc837d0165049602285270b9e2682059c1f50112010408880bf0746039c15181f5091229ac51881ef06b60d5c1ea85d9024a005c0598405062a068409180ff064e1dba092c005008a0064092832504a504960228125025a05c40d084b4824b0b1c097408983ea010408880bf024a146c1bc837d03ba058c3b881f309660f1c0ce818d006a023c04484ab025e0b7c0b8419d83ea146c1bc837d02c61dc41d58123095d058e0ee83e505ae1e2c01d83c7003204bc16f8163061d04960fa8041022202fc09283270d7d049602081f5008a044405f80fb0a4e152c1f2869901d212ec1a783870756155409281c7057e04840df88de824b07d42a583e501f603340e2831103760ca43c1860b04ba0c8a07dc04501f50446022856d074a151429380fb878a2eec3b881f2817f010405f83ab097607943db40bf83ea031415682f50f6e0bec03083a7033a1fa204ec5270a76072a020c0bf03ea010420c820f022200ec091800d013a0ca407d409d99820ca40d8809c822302fc0fa80410832083c6608111024a0ca4193809c8377063c24e4125864e11aa088c4190d62144c36540bf83ea010420c820f198202fc079815d0902114c18a87b7061e0cbc09240bf8082083c66081f50f761edc020820f03ea0c3c3dd8cc1065a0cbc07f809d88761e0a020c20f022233040fa8041017e06ec10d809906c20c3c196832f0139086e22981f5090233040fc830f065e0c54092c1250433019c27c41bb8222083c020848103760a54108c18f001506ee1078cc103ea026418f40bf8222083c0fa80f30132063204ec0ff017d010666081f506a20af4234815d1246010441681bb088202741b58a0e841f07d42b685a10a8a121466088da822307d468481f501ce330410c858b002204441078210843333040fa80e7063d084e423828f10ad01460fa828900a105e60fa817884232c5c100885a841f044410d885a822304445a140e780c20e9c07341fd83fa24f40008211042628120fec00103fa282c10789fe83fb08343ea41cf845e0c42026c3b9009904460888b40838701141c38527002a0f1413441bb905a15442208a23164a07ec57e411988760462070c75301c21ae419141b9808a0b4a089c11301960c140794167806e024402f80990466162c0b38922834b06fc0198885133608c20cbc1a1133602440cb801502dd068e1ff83fb09290666200836c82d306fc3b7416783c60c620b2c3b50189056624a80f280b309640d18058826b059c270868102ca05a4057815908161754182865b0542210c09a416b84e21dba0b4c31109c2059e138876f02cb06840acc0af01b603120a1c3eb14d904ee13180ae808320b4020836b0aa104760c78636817f10ec0fe40738aae16146278a8280c7056450082151685013e2b48248808f1014243404193c6277404e89e4807b00fc23f400f8022003c031815d090205ac0b28041008e01b415c803d0431011e027800f047e0574230801100c605ac0b28041027605a4023858b00e6069408e889e80e7162c0a1404f808e01ca020c589039e120c02087a3017e013a0a1ca1500020c7c10982e1141104ee09d8a98807b00f41eb83690a3e293a027c6cd009d04ee0b38a9480c70574031810d87060b4a031c15d08ae120409d8047001e08fc008858b00ea018c1b28bcd0d9a0da418a8737028606240e782cb037608940dc8bd1033204320dcc047001e00442c5830704e2070c0e782ca828701d4187818f050220040a1406380ea057409d8047001e08fc0088c9708ba018c194830e80c7018c0208481037206ec18382250fda070e32d85db07da2e720ddc45106821fac3b941b98b1615341ea81c3065211443f581a3108d0576008849482871fb4021413b801e00441cf803d0b260f5c1b4851f18b2117424381a102e1011e007823f0022048c01e83690a3e31642c98143090e07b401e813b008d050e23083850a3601ba007c15d015e3294018800f028606e40dd81ff864e0fc20ddc1b905fa32940a18035030a1ef44bb874d137906e64dd81b909960cbc01041b98016050a0dbc32f061d050e616815c8023078c0bb81e3002206dc0a1890100c602da0dbc011104d05764dd8394828705dc3c44073904e01cc45440ef82ee1dba00dcba1170e006c50f4021861e11442494011815e12e4008811f024200c417281e302de026c065821c8023078c0bb800b002202bc25c815d06ee1adc17c81df04fa044c14180210236016c1fb80ef016205342da86310bb20e2432282b506660a3403e89af03760c5a09bc27b116101f60a1880d1135008605782f902461b3c0ae84b9015e048c06683bb05f2) (q (ReplayFast.packedGroup 6 0x1ea030c1f5005e01dc0ae84810076010c00e815f11b613643a4878b00c20c3c171802908f101864f88374808307d40e6402f801607d42d182f300820054187803b008600bc0308475125601ec17184d908da0f4a03dc04311b501860fa85a30082011e17b8014805f07d42d18041002a0c3c19881f50b4612ec0208923002a00ec021801d005e000446d820d00522ab42258b36805f07d423a85a30082010c017805104fe281a020c1f50b4612ec0bb403b8076011c0fa80610b4606a401d80430ee2048c021804100f600bc028407b864e11ac0838861050e2132030c03b03ea010c0228077003e057431882d2807716d42a28043003a07d401d85a3187a24ac25d806102ee07d400a802f05ee08ea01dc545002201dc0ae858b0822168424083e505ae1e2c2b4803b0a1a0f1c23c86350e6e0c6c3ce818f0edd01de1d7808e80c315140fa86130c3206a461e8a1904022c6a023c04303ea007c1d7808f07ca06a428680cd008224ac14f88268083010403080471689018602181f50f6e168c25d81770029011e0fa87710a96010c00e81dd008e12240e48183072a168c23684bb04de0a4c187832f035603ba023c1f50bba2d0c2d184bb02ee011c0c386e11699011e19582f6808301041048b028083010c500402f83ea1afc00ac041065a010c3d9804303ea00543ad81a910de1a0426d4015802a010c495821705090056021801d036607d41de80610f420a6425d82ed187a00bc00a8047072901860fa87b70b4e1882020c00b03ea11440208b2c808701140fa806100ee0264302804305660a940b7823080ef002c0fa804500c213d40d08043003a132c03b82e502ba0cbc07a80950fc600dc1f28089004101de265804504fa07d427a832f076a0ec40f5830f047207e407d85ef1082146c3b2406183ea01f4035807b010601840218077040a040c04e845b07620f9c15a407783ea01f4035806100f601dc02180b304da0ad203dc1f5008601f4035806100ee0acc05989230c0a033c00e807b017e0ec408c82d90c660f7c0b540bf80c207d403e806b00ee007406d83b680f707d431b80d1093a315c03d40b383ea04740c78c570376034403dc5ef12ed01de03b808e80c307d403e8043003a018403d892b001601ac1db804501d20a64077827107be097203dc00b008607d4022807b022a06bc03e8061056601ac1d88699056207cc3b88031068e05dc028876f01a612f44ab81f90586038203dc07b00fa002c0fa80110c0a101403080b302ee09740f680450ede09c41ec84b48167010c622407b80fa002c0fa8605019e010c1598061003a01144308323182a00c41a380b302020a04198807a816729ec53282031396297204ec47d03e501ae0ae806a80c307d42d181f500ee0ed41668061076a010c0fa807d003a081467d800b0c0a248c067811880c30ed40fa807700c101f6022848100fa03a2047c58f0b2a02fa03ec1f5011e15f42408043003a011400883b50132168c18d85fb04e6045406183390c620fc40188205073203e40fa807d04ce00040aa824712f5023e04784bb013a010c0fa8011013204a400e80b304c60c6c05a828d00fa04dc0f040b5899e0f4462140b383ea002c04c409d811e07d425d809904e6002a047c481018901ae079809880870274021803703ea007404c8347011e1efc1d8835904f20174301849b04f2248c0bd832d0ae1010e0fa801d008602cc1db84bb02ee02d4059801d03ea010c1db84bb01820f9423b833300d60cb403dc30f08a22cb403d881b1565030605a801d03ea010c06080e700b61fa44bb40e783ea1afc0608279016a00740fa804303f221043b8854b04b6176430186e1066603c2069c1f50622067a060c1f5016a017c19982cf0edd02d6059801d03ea010c01f83b6816707d404c809d86661bec19382b48087010c03bc3b30446026400880f28087010c03b809d016609e419681f08167011410283e503e612c40b28089822a18c42d14077808a14fc34c83e5040a022402f827900ee0ce408a407780ba14fc16b8699076a165414580830642076c1808923029603f403b40898062059404a40438086022429f82568113010c04e853b0a32022204ec5fd0c06076a044c14904f1010e01a854501f6149c2b4856f04f208143df805b03b20252020c07b10c20a7442b401d808202d41d181f501ce010c044809d003a02ca05ac041008607d4044809d003a02d416683ab063d02d624d81e4813b15b41d2846d07c90226021804101120e941d483448113010c020808906b202a41bc857b013902a60228527078a02d204ec04101120d5c1ac8043013a102c28b81c2813b010406981f50112039c00e8207061e0c441ab835900860e8c14b865706b60f543a4837d013a005c20283db03420cb416480a918c21bec07f409d83ea081c188801912be02741ed81a102461dba04ec12b0b55022602080430112036c0c6408983e60eac1564043803a010404e80430756031400082f51285010e088804101820274021801d03ea022425d81e50d560a44109408982220224060809d008601040fa818d06b20f7c31985fd0aaa05e2088c0c103ea027400e81fd061e02ec090832f0431022604e801d008204440448041013a007408880b381660c7a088c1f5074e0eac018800b0741034e09d811d031e15cc0c985ac8183) (ReplayFast.packedGroup 6 0x150c07980290021007624388bd02a2077c0798423001600442c880ad05f202bc00e81e307d212dc116822b003e042401240298052048c06683668053108411687a6804b00940238b3f04962902012ca3504962caa003c4e30e3e113a001c007000500561f2805880132d5c0a18b60800700240058003015e098c098400d8012002c0018639015e01142ea827d02610026005803d08fe0ddc24a8273015d001e1e1803d05a60052001c47f007e000c0068b788007001c004846700050026230801480072e1c5a6800700ba04141c68ba10a6600040018b67045e1354058802900622a745908009148d000e0038b87071a2e8429980010a7a2d34082820b0006291c08d803106ee2a141cc8495067e014c4cb8b210902159c4d989d1052a33cc1208ba90c26178a001cb4d000e041412285e90e4a1c241bb800302fa05fc0198a9c801307dc12286150e4a1c240124007806e0024003847f056202bc02281f307c20b4c018831d0072065c0de81770732266c3b7804f05360bbc0248b4d00861fe44624037821a005200dc295015d00260038009001b00542408255052a27da004c01b000e003401b809912ba02444cd805f001208bc01d804b00c201445c340618b1206e42324051800e257417f83e88077001c01b809112ba32ec17f803a8097012c5758a97162629dc5c58b8900a22cfa025c04b150a2a745908bb100022d34028c07f0675012e5dc8a89164e2bfc54f8b510576159c2a34009800e00dc048805f0132006c0048255044608ca004c009000e006c0068ac3000211fc65b8495080e2a745018bb08013001c01b895d06a6024402f801b001a012c05682ff172e248c1f480091715012e003809100be1d4200dc0070b160954025801b12ba10942728922809708a404c403b87d22e1a00dc007013208b40b3895d01262b0c2728cb705a22d9a006c1f501310026561839d087e06b45898aeb056e0a9a003c051000e15f400d8009143e2b0c1cd8b7902ea2ecc006877f176100361cd8b79001a162c0008215092a10e4660804b1641003612a837e8013001c2be801b00a22b0c2a985730af615dc1558a1f07362de45d78b21176600241048bb1150624cc296863d0e5e01cc2f68d128013146c29184230cae12541b183c306120f5422c4007943e01445618ba1000e02b454e80af001a2e1c0048bb300c2148c2b7803b032a2c82030c00d04c20fa42408255085e01a423c4009815e00345c38543082215ac00483e9090209542178455090e21642c58ba9148e069c000824d1179001e0288ac316f2049c011856d198225a40ba8c8b164210e45d98a8505b602bc02d8a8305ce1ccc071800680b707d4002851f0b4101461f184fb00a22e5c5d0836b143d01464b4848104aa031c0228c24801b1cac4b4800d04aa2162024c06d0f2a0392019c0330ca5011e35b82f106920d0c480403385e200d40198349010e0b14340402780161254013842518d21dba013c28d0082009c1ca80470062065c0bb829b01d9011e05e84950082248c057804703be0e540178c1503e60f1c0248189001a065c0774049808202f424a8395012e11bc03c834c808f0e5402d899b0922025c09c808b06de2df2020c00b004f0e540578027008100be0178a3c8073248c01c836f170d00e605e8039072a01044958177092a01242af84d112660cc40234039817a0ddc24a4027817a12541bb818f051a240419f80bd092a077c1ca806b0102009c08f87e305f20ff425a83c9007208e41468493045201364f68000804f02f424a839500d60fa408d8113147a009c0b0834c804f0e5408d81f3078e05cc1bb818f07ca28f411c8087051a04140fa80bd0c26109c0a0833d008e1fbc197809d04be009c0004041808200c40cb81770ede02f424a864d034a0104248805b02ee0fa40238a71065a10ea021c847009a24ca020c177017a12541f481f307ca28f41e385d90baa01040d281471052011c1988043170e24cc2378c150c5a1e54423804d903a205c21d80b8808f1c4c185849280871284538810b166d01060bb876f07d228f40cb8033069a05fc4078117166d00be521838d147500763a481a307b610d200ac37702b100160fa801d008600bc030804100c601340f48543008e001408283bd0eb60054187805100ee122400084d3065a09fa03bc30f008a0cb427a810501fe041c06a8694800b0014020800a800b011c0318043005e0074026835b03d2150c020806103ea218403b85f1077a1d6c1c88015061e01445838a0716a607ec370800109120b040024051865a014203bc865008f018c020806103ea011a031c04100c501a645184c2808300bc02280e9005e018403480f303421dbc017806900860184240815701e61c5c0204069808600bc00e81e90b1e01342a180a907ae149c3a4847f0c5e16ca030c1770936018401781f502ee12042d1818f0515018e2ac8061808600bc00e81e8805f0074021802f072a00ec25d817700d2018c030816880d307d401d8069002a0c3c021802f06b2077416e831e80d3036c01d4063807607d403181b70029018e01d8359008600bc0fa80630bb212240db81fc80c700bc02181f50c6617f403181b70f6d018e13a857500d208c2030c03f007700bc0fa80110086162c0318000805f07d4017807702ba09cc0fa802f00ee0184683856f0076))) (q (q (ReplayFast.packedGroup 5 0x3cc09181210146019c2e3800d088a26ec6608453046a08dc2098019001e0644012400f857e04ba006c0010ab60482000c0010015001e052811e80030014003800f00820e540068087031e000408d80af019602ec0a782b48003003c0038395001a0a34309800503ea0414019862d000208a410f8493067e00441b8837300260e341a580d916e5004e0828b9b10ba2c5a008c0f3001e001c1ca800d051a0014000822909260cfc10f80330c5a010430981f5020a2e04588885d04ca015415481b50e86118c30681d706a900060008007001e02bc0178239051a091445e400f801e056420383e9006e18c43178005000e04145b58b3716fe2e04009800100220884508809f00460282009c00716d614d459b800503ea119c087400f806e063c3188005000e003c117822d0022004c1f28259002a22744c383cd067e2612009c00f00220014117822700e203cc0f18037031e18c4317857d0c2607d423d81050156046c13c800904ce074c07c833f048e1d144c7897b005600b418d898c802300141168000801f00dc318801f000e057c0c78005015e1ac4480833f06ea08ac026400581e6003c2d18011004200142fd831b015d0016079800f0b4600740108035023600e40018031012a004c013818f05ca00440148283047a057401d82a10f820374295830f0c8600143de403b84a21f0416440398006063c31781cf0d02002201ac00f0b46008400186310067001c0c5402781e6003c2d180210006063c318815d000e0cbc07a81b708a2025401a803100290086014801b003a048c0578021001e168c0c780cd019614343de88db0ade016a010c00f0b46063c003832f036e11441ba401d89ce003e079800f02ba001c014801d001a0b9400580af031e009c3658021065e00cc3de800503461f7a019c13f062609c2013c0af0a460014454401d8016001c1ca81210b8e048c079815d09ba18cc03a80af07b21162003c0af006603cc0038029029a03ac2618199017605cc06581a3145a026c00282950016063c3de400781e600cc014801d07b6001c00582630c6602d42438277023d001e01483db003a001c012c6330015001e0148315006603cc008817307ba047c06f8045096a0f04212818506be078c1ed8cb7004a007423d85eb00720ccc193802707d207040ad812f0cc6054c003819a8073047c06f8029052a01141df832f007209f400540398bd61adc1f489330a2a1fdc1fa81e6806700a40918487003a048c099800b0c66098c090814d01e6106c0cc806f01ee1cea014c0f309020be40ac402581e605142dc806e803b03cc0a881e305d202bc079815108360be400e81510016) (ReplayFast.packedGroup 4 0x5dc00081a11185000e41380018002000c002800b015e00fc003847f0c5a0a8c06582b4800b0014003c001000e002a002c0050242048c05180030012040c057813f05690026196800b00120c9c00281210002166c032830f015e048c00180cb035618843de4009800a048c000800b0c6618dc057803f09ed00160058001001a0eb401e80830006063c0028008801b0004041803d001e00441c3800b03aa063c006806d04a204f41cb80cb026900462518000801f000425181770002020c007800a8013000404681350d020c4408d8008801f18cc0008003015e00fc1db83df000a04d2006c2b5000702bc00184aa800f00fc1f3400586060ad2001c03f0003003400180f300ea00140008029088a114c25a800f02e6029c003400f81e6003400180010d96148422281e300ea00a400b8aed001e05b418d80cd00221b8419b833507e10046066832903fd003e079800d000601d4000844500521b2c2908aed0422002c079800d0006000400280810e56111437d80750052114c25a81d10c660f6408f80df005203cc006800305060014040800103a21cac31985b500ea09f4127800d00061adc0798001088a078c0078011126213043fa8bbd126619cc4684011801a000c35b8933117a02e4465400f801a000c35b89af03022502006c001000a)) (q (ReplayFast.packedGroup 2 0x60028001000500161e180030d6e0012000c0010191001e00085c0800b001408a4003800e002421880028013000c00380b700ae2402003c003000e22f419b80851265001e19482430cbe000a000c0050002063c00d40018002209c4808001000e02dc057878904c61c5c499813101ad001e14180058902) (ReplayFast.packedGroup 0 0x3000a000400382d5015d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23962 : (runProg 6 (evenMask 217) (s23962,get4 s23962 0) p23962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h80 h88 h95 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s23962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,(R (R (R Z6821 u40 40) u88 88) u104 104),Z995,Z995⟩,(R u109 Z2122 109),Z2822⟩,⟨⟨Z173,(R (R Z4919 u12 12) u76 76),Z173,Z173⟩,⟨Z1205,(R (R Z7149 u40 40) u104 104),Z1205,Z1205⟩,Z2247,Z3051⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z7567 u88 88),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,(R Z2482 u104 104),Z3355⟩,⟨⟨Z696,Z5436,Z696,Z696⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7772 u40 40) u104 104),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2647,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4744 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z6863,Z1019,Z1019⟩,Z2175,Z2853⟩,⟨⟨(R u1 Z201 1),(R (R Z4941 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1221,(R (R Z7312 u40 40) u104 104),Z1221,Z1221⟩,(R u45 Z2302 45),Z3211⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5043 u12 12) u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),(R (R Z7611 u40 40) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2511 113),Z3488⟩,⟨⟨(R u16 Z786 16),(R (R Z5669 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1844 u40 40),(R (R Z7807 u40 40) u104 104),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R Z2678 u124 124),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z7008,Z1095,Z1095⟩,Z2199,(R u113 Z2933 113)⟩,⟨⟨Z283,(R (R Z4965 u12 12) u76 76),Z283,Z283⟩,⟨Z1348,(R (R Z7375 u40 40) u104 104),Z1348,Z1348⟩,(R u45 Z2335 45),Z3273⟩,⟨⟨Z495,(R (R Z5145 u60 60) u124 124),Z495,Z495⟩,⟨Z1624,(R (R (R Z7660 u40 40) u88 88) u104 104),Z1624,Z1624⟩,(R u113 Z2550 113),Z3543⟩,⟨⟨Z923,(R (R Z5870 u60 60) u124 124),Z923,Z923⟩,Z1871,Z2755,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4898 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1149,Z7101,Z1149,Z1149⟩,Z2224,(R Z2998 u124 124)⟩,⟨⟨Z308,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),Z308,Z308⟩,⟨Z1394,Z7516,Z1394,Z1394⟩,(R u45 Z2386 45),(R Z3312 u124 124)⟩,⟨⟨Z538,Z5316,Z538,Z538⟩,⟨Z1756,(R (R Z7708 u40 40) u104 104),Z1756,Z1756⟩,(R u49 Z2588 49),Z3615⟩,⟨⟨Z968,(R (R Z6771 u40 40) u104 104),Z968,Z968⟩,(R Z1971 u104 104),Z2782,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z999,(R (R Z6831 u40 40) u104 104),Z999,Z999⟩,Z2144,Z2835⟩,⟨⟨Z180,(R (R Z4923 u12 12) u76 76),Z180,Z180⟩,⟨Z1209,Z7162,Z1209,Z1209⟩,(R (R Z2268 u12 12) u60 60),Z3169⟩,⟨⟨(R u16 Z355 16),(R (R Z5015 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1450,(R Z7577 u88 88),Z1450,Z1450⟩,(R (R Z2486 u80 80) u104 104),Z3375⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z5503 u60 60) u124 124),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨Z1818,Z7786,Z1818,Z1818⟩,(R Z2652 u60 60),Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4750 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z6948,Z1029,Z1029⟩,Z2180,(R Z2864 u40 40)⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1226,Z7326,Z1226,Z1226⟩,(R u109 Z2313 109),(R Z3235 u31 31)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z7629,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,Z2522,Z3495⟩,⟨⟨(R u16 Z793 16),Z5742,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1852,(R (R Z7811 u40 40) u104 104),Z1852,Z1852⟩,(R u49 Z2682 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4815,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1109,(R (R Z7045 u40 40) u104 104),Z1109,Z1109⟩,Z2207,Z2965⟩,⟨⟨Z287,(R (R Z4970 u12 12) u76 76),Z287,Z287⟩,⟨(R (R Z1358 u89 89) u94 94),(R Z7489 u88 88),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R u109 Z2357 109),Z3280⟩,⟨⟨(R Z506 u76 76),Z5194,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z7664 u40 40) u88 88) u104 104),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,(R u113 Z2554 113),Z3550⟩,⟨⟨(R Z931 u81 81),(R (R Z6723 u40 40) u104 104),(R Z931 u81 81),(R Z931 u81 81)⟩,(R (R Z1920 u97 97) u103 103),Z2762,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4905 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R Z7112 u88 88),Z1160,Z1160⟩,Z2232,Z3018⟩,⟨⟨(R u39 Z315 39),(R (R Z4993 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u95 Z1404 95),Z7534,(R u95 Z1404 95),(R u95 Z1404 95)⟩,(R u45 (R u39 Z2397 39) 45),Z3318⟩,⟨⟨Z557,Z5353,Z557,Z557⟩,⟨(R Z1762 u97 97),Z7716,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2602 113),Z3633⟩,⟨⟨Z972,(R Z6794 u88 88),Z972,Z972⟩,(R Z1976 u104 104),Z2786,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4734 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z6848 u40 40) u104 104),Z1003,Z1003⟩,Z2152,(R Z2839 u103 103)⟩,⟨⟨(R Z189 u76 76),(R (R Z4931 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1213,Z7245,Z1213,Z1213⟩,(R Z2289 u124 124),Z3183⟩,⟨⟨(R u16 Z361 16),(R (R Z5022 u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z7597 u40 40) u104 104),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u49 Z2492 49),Z3422⟩,⟨⟨(R Z750 u31 31),Z5538,(R Z750 u31 31),(R Z750 u31 31)⟩,⟨Z1826,(R (R Z7799 u40 40) u104 104),Z1826,Z1826⟩,Z2661,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4768,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),(R Z6973 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2185,Z2877⟩,⟨⟨Z270,(R (R Z4955 u12 12) u76 76),Z270,Z270⟩,⟨Z1316,(R Z7341 u88 88),Z1316,Z1316⟩,(R u109 Z2319 109),Z3254⟩,⟨⟨Z459,(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),Z459,Z459⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z7637 u88 88),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,(R u49 Z2526 49),Z3501⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z5751 u60 60) u124 124),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1859,(R (R Z7816 u40 40) u104 104),Z1859,Z1859⟩,(R u113 Z2719 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1119,Z7066,Z1119,Z1119⟩,Z2214,Z2978⟩,⟨⟨Z291,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),Z291,Z291⟩,⟨Z1364,Z7495,Z1364,Z1364⟩,(R u109 Z2361 109),Z3292⟩,⟨⟨(R Z511 u76 76),Z5231,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1735 u33 33),(R Z7677 u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2558 113),Z3582⟩,⟨⟨Z936,(R Z6736 u88 88),Z936,Z936⟩,(R Z1946 u40 40),Z2771,Z3817⟩⟩,⟨⟨⟨Z141,(R (R Z4909 u12 12) u76 76),Z141,Z141⟩,⟨(R u95 Z1191 95),(R (R Z7137 u40 40) u104 104),(R u95 Z1191 95),(R u95 Z1191 95)⟩,Z2237,Z3025⟩,⟨⟨Z328,(R (R Z5000 u12 12) u76 76),Z328,Z328⟩,⟨Z1413,(R (R Z7541 u40 40) u104 104),Z1413,Z1413⟩,(R u109 Z2412 109),Z3331⟩,⟨⟨(R Z561 u76 76),(R (R Z5370 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u39 Z1771 39),(R (R Z7743 u40 40) u104 104),(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R u113 Z2612 113),Z3645⟩,⟨⟨(R Z986 u81 81),Z6800,(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R u39 Z2001 39) u40 40),(R u39 Z2795 39),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4738 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1007,(R (R Z6859 u40 40) u104 104),Z1007,Z1007⟩,Z2159,Z2844⟩,⟨⟨(R Z193 u76 76),(R (R Z4936 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1217,(R (R Z7266 u40 40) u104 104),Z1217,Z1217⟩,(R (R Z2294 u76 76) u124 124),(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R u16 Z370 16),(R (R Z5028 u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1503 29),(R (R Z7607 u40 40) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3460⟩,⟨⟨(R u16 Z779 16),(R (R Z5605 u60 60) u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1833,(R (R Z7803 u40 40) u104 104),Z1833,Z1833⟩,Z2670,Z3726⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4785,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),Z6987,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2189,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z276,(R (R Z4960 u12 12) u76 76),Z276,Z276⟩,⟨Z1323,(R (R Z7362 u40 40) u104 104),Z1323,Z1323⟩,(R u45 Z2331 45),Z3266⟩,⟨⟨(R Z483 u12 12),Z5077,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1606,(R Z7653 u88 88),Z1606,Z1606⟩,(R u49 Z2530 49),Z3519⟩,⟨⟨(R Z908 u17 17),(R (R Z5863 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1866 u104 104),Z7841,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2748,Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4865 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z7089,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2220,(R Z2994 u124 124)⟩,⟨⟨Z295,(R (R Z4981 u12 12) u76 76),Z295,Z295⟩,⟨Z1374,(R (R (R Z7504 u40 40) u88 88) u104 104),Z1374,Z1374⟩,(R u109 Z2365 109),Z3304⟩,⟨⟨(R Z534 u12 12),(R (R Z5274 u60 60) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1750,Z7704,Z1750,Z1750⟩,(R u49 Z2578 49),Z3594⟩,⟨⟨(R Z959 u17 17),(R (R Z6756 u40 40) u104 104),(R Z959 u17 17),(R Z959 u17 17)⟩,Z1960,Z2776,Z3826⟩⟩,⟨⟨⟨Z164,(R (R Z4915 u12 12) u76 76),Z164,Z164⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z7145 u40 40) u104 104),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2241,(R Z3047 u124 124)⟩,⟨⟨Z334,(R (R Z5005 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1434 u12 12),(R (R Z7545 u40 40) u104 104),(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R u16 Z2454 16),Z3341⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5416 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1799,(R (R Z7747 u40 40) u104 104),Z1799,Z1799⟩,(R u113 Z2616 113),Z3652⟩,⟨⟨Z991,(R (R Z6810 u40 40) u104 104),Z991,Z991⟩,(R u109 Z2110 109),(R u39 Z2807 39),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z996,(R Z6822 u88 88),Z996,Z996⟩,(R u109 Z2128 109),Z2828⟩,⟨⟨Z174,(R (R Z4920 u12 12) u76 76),Z174,Z174⟩,⟨Z1206,(R (R Z7150 u40 40) u104 104),Z1206,Z1206⟩,(R Z2264 u12 12),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z352 u103 103),(R (R Z5010 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1440,(R (R (R Z7570 u40 40) u88 88) u104 104),Z1440,Z1440⟩,(R (R Z2483 u80 80) u104 104),Z3357⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),Z5460,(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7773 u40 40) u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2649 u60 60),Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4745 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z6872,Z1023,Z1023⟩,Z2176,Z2855⟩,⟨⟨(R u65 Z221 65),(R (R Z4942 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1222,Z7314,Z1222,Z1222⟩,(R u45 Z2303 45),Z3216⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1510 29),Z7612,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2512 113),Z3489⟩,⟨⟨(R u16 Z787 16),(R (R Z5705 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1846,(R (R Z7808 u40 40) u104 104),Z1846,Z1846⟩,(R Z2679 u124 124),Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4802,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R Z7010 u40 40) u104 104),Z1098,Z1098⟩,Z2203,(R (R Z2942 u89 89) u125 125)⟩,⟨⟨Z284,(R (R Z4967 u12 12) u76 76),Z284,Z284⟩,⟨Z1349,(R (R Z7376 u40 40) u104 104),Z1349,Z1349⟩,(R u45 Z2337 45),Z3274⟩,⟨⟨Z502,(R (R Z5154 u60 60) u124 124),Z502,Z502⟩,⟨(R u16 Z1625 16),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2551 113),Z3545⟩,⟨⟨Z926,(R (R Z5872 u60 60) u124 124),Z926,Z926⟩,(R u45 (R u39 Z1873 39) 45),Z2756,Z3795⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4901 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,Z7106,Z1154,Z1154⟩,Z2225,Z2999⟩,⟨⟨(R u39 Z309 39),(R (R Z4990 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1395,Z7517,Z1395,Z1395⟩,(R u45 (R u39 Z2393 39) 45),(R Z3313 u124 124)⟩,⟨⟨Z551,(R (R Z5324 u60 60) u124 124),Z551,Z551⟩,⟨(R Z1759 u97 97),(R (R Z7709 u40 40) u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2589 49),Z3619⟩,⟨⟨Z969,Z6772,Z969,Z969⟩,(R Z1972 u104 104),Z2783,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3886,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1000,Z6833,Z1000,Z1000⟩,Z2145,(R Z2836 u103 103)⟩,⟨⟨Z183,(R (R Z4926 u12 12) u76 76),Z183,Z183⟩,⟨Z1210,Z7169,Z1210,Z1210⟩,Z2269,Z3179⟩,⟨⟨Z356,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),Z356,Z356⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z7580 u40 40) u104 104),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R (R Z2487 u80 80) u104 104),Z3385⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R Z5529 u60 60) u124 124),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨Z1820,Z7795,Z1820,Z1820⟩,(R Z2653 u60 60),Z3688⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z6950,Z1030,Z1030⟩,Z2181,Z2867⟩,⟨⟨Z247,(R (R Z4952 u12 12) u76 76),Z247,Z247⟩,⟨Z1227,(R Z7334 u88 88),Z1227,Z1227⟩,(R u109 Z2314 109),(R Z3237 u31 31)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R Z7634 u88 88),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,(R u49 Z2523 49),Z3496⟩,⟨⟨(R u16 Z797 16),(R (R Z5744 u60 60) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1853,(R (R Z7812 u40 40) u104 104),Z1853,Z1853⟩,(R u49 Z2687 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4822,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z7059,Z1111,Z1111⟩,Z2209,(R Z2967 u60 60)⟩,⟨⟨Z288,(R (R Z4972 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1359 u94 94),Z7490,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2358 109),Z3284⟩,⟨⟨(R Z507 u76 76),Z5197,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1712,(R (R (R Z7665 u40 40) u88 88) u104 104),Z1712,Z1712⟩,(R u113 Z2555 113),Z3566⟩,⟨⟨(R Z932 u81 81),Z6726,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1924,Z2763,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4906 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z7117 u88 88),Z1167,Z1167⟩,Z2233,(R Z3020 u60 60)⟩,⟨⟨(R u39 Z318 39),(R (R Z4996 u12 12) u76 76),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u95 Z1405 95),Z7538,(R u95 Z1405 95),(R u95 Z1405 95)⟩,(R u45 Z2398 45),Z3319⟩,⟨⟨Z558,(R (R Z5360 u60 60) u124 124),Z558,Z558⟩,⟨(R Z1763 u97 97),(R (R Z7733 u40 40) u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2603 113),Z3639⟩,⟨⟨(R Z983 u81 81),Z6795,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u39 Z1996 39),Z2787,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4735 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R (R Z6856 u40 40) u104 104),Z1004,Z1004⟩,Z2154,Z2840⟩,⟨⟨Z190,(R (R Z4933 u12 12) u76 76),Z190,Z190⟩,⟨Z1214,(R (R Z7249 u40 40) u104 104),Z1214,Z1214⟩,(R (R Z2291 u76 76) u124 124),Z3195⟩,⟨⟨(R u16 Z364 16),(R (R Z5023 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R u29 Z1483 29) u31 31),Z7604,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,(R u49 Z2495 49),Z3427⟩,⟨⟨(R u95 Z767 95),(R (R Z5539 u60 60) u124 124),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1827,(R (R Z7800 u40 40) u104 104),Z1827,Z1827⟩,Z2664,Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z6974 u40 40) u88 88) u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2186,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z271,(R (R Z4956 u12 12) u76 76),Z271,Z271⟩,⟨Z1319,(R (R Z7345 u40 40) u104 104),Z1319,Z1319⟩,(R u109 Z2322 109),(R u95 Z3255 95)⟩,⟨⟨Z469,(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),Z469,Z469⟩,⟨(R u95 (R u93 Z1593 93) 95),(R Z7638 u88 88),(R u95 (R u93 Z1593 93) 95),(R u95 (R u93 Z1593 93) 95)⟩,(R u49 Z2527 49),Z3503⟩,⟨⟨(R Z905 u17 17),Z5800,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1860,(R (R Z7817 u40 40) u104 104),Z1860,Z1860⟩,(R (R Z2731 u85 85) u125 125),Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4835 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z7082,Z1140,Z1140⟩,Z2217,Z2989⟩,⟨⟨Z292,(R (R Z4977 u12 12) u76 76),Z292,Z292⟩,⟨Z1368,Z7500,Z1368,Z1368⟩,(R u109 Z2362 109),Z3293⟩,⟨⟨Z512,(R (R Z5232 u60 60) u124 124),Z512,Z512⟩,⟨(R Z1736 u33 33),(R Z7684 u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2575,Z3585⟩,⟨⟨Z941,(R (R Z6740 u40 40) u104 104),Z941,Z941⟩,(R Z1948 u40 40),Z2772,Z3821⟩⟩,⟨⟨⟨Z160,(R (R Z4910 u12 12) u76 76),Z160,Z160⟩,⟨(R u95 Z1192 95),Z7138,(R u95 Z1192 95),(R u95 Z1192 95)⟩,Z2238,Z3037⟩,⟨⟨Z329,(R (R Z5001 u12 12) u76 76),Z329,Z329⟩,⟨Z1414,(R (R Z7542 u40 40) u104 104),Z1414,Z1414⟩,(R u109 Z2421 109),Z3335⟩,⟨⟨(R Z562 u76 76),Z5376,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u39 Z1772 39),(R (R Z7744 u40 40) u104 104),(R u39 Z1772 39),(R u39 Z1772 39)⟩,(R u113 Z2613 113),Z3647⟩,⟨⟨(R Z988 u81 81),(R Z6806 u88 88),(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R u39 Z2002 39) u40 40),Z2796,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4739 u12 12) u76 76),Z35,Z35⟩,⟨Z1008,(R (R Z6860 u40 40) u104 104),Z1008,Z1008⟩,Z2164,Z2845⟩,⟨⟨Z194,(R (R Z4937 u12 12) u76 76),Z194,Z194⟩,⟨Z1218,(R (R Z7267 u40 40) u104 104),Z1218,Z1218⟩,(R u45 Z2297 45),(R (R Z3207 u94 94) u125 125)⟩,⟨⟨Z380,(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),Z380,Z380⟩,⟨(R u29 Z1504 29),(R (R Z7608 u40 40) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2506 113),Z3465⟩,⟨⟨(R u16 Z780 16),(R (R Z5635 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1834,(R (R Z7804 u40 40) u104 104),Z1834,Z1834⟩,Z2673,Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4788,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z6993 u40 40) u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2191,Z2893⟩,⟨⟨Z277,(R (R Z4962 u12 12) u76 76),Z277,Z277⟩,⟨Z1327,(R (R Z7370 u40 40) u104 104),Z1327,Z1327⟩,(R u45 Z2332 45),Z3267⟩,⟨⟨(R Z485 u12 12),(R (R Z5085 u60 60) u124 124),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1617,(R Z7655 u88 88),Z1617,Z1617⟩,(R u49 Z2531 49),Z3528⟩,⟨⟨Z920,(R (R Z5866 u60 60) u124 124),Z920,Z920⟩,(R Z1867 u104 104),Z2749,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4886 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R Z7095 u88 88),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,Z2221,(R Z2995 u124 124)⟩,⟨⟨Z296,(R (R Z4982 u12 12) u76 76),Z296,Z296⟩,⟨Z1380,(R Z7506 u88 88),Z1380,Z1380⟩,(R u45 Z2383 45),Z3305⟩,⟨⟨(R Z535 u12 12),(R (R Z5300 u60 60) u124 124),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1751,(R (R Z7705 u40 40) u104 104),Z1751,Z1751⟩,(R u49 Z2579 49),Z3595⟩,⟨⟨(R Z960 u17 17),Z6766,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1967,Z2779,Z3827⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4916 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1202,(R (R Z7146 u40 40) u104 104),Z1202,Z1202⟩,Z2242,(R Z3048 u124 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z5006 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1435 u60 60),Z7546,(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R Z2456 u40 40),Z3351⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5420,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1800,(R (R Z7769 u40 40) u104 104),Z1800,Z1800⟩,(R u113 Z2617 113),Z3653⟩,⟨⟨Z992,Z6811,Z992,Z992⟩,(R u109 Z2115 109),Z2809,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R Z6823 u88 88),Z997,Z997⟩,(R Z2133 u97 97),Z2831⟩,⟨⟨Z177,(R (R Z4921 u12 12) u76 76),Z177,Z177⟩,⟨Z1207,(R (R Z7151 u40 40) u104 104),Z1207,Z1207⟩,(R (R Z2266 u12 12) u60 60),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z353,(R (R Z5011 u12 12) u76 76),Z353,Z353⟩,⟨Z1441,(R Z7572 u88 88),Z1441,Z1441⟩,(R Z2484 u80 80),Z3359⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5461 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1815 u97 97),(R (R Z7774 u40 40) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2650 u60 60),Z3680⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4747 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R (R Z6893 u40 40) u104 104),Z1024,Z1024⟩,Z2177,Z2858⟩,⟨⟨(R u65 Z227 65),(R (R Z4945 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1224,Z7323,Z1224,Z1224⟩,(R u45 Z2306 45),(R Z3233 u31 31)⟩,⟨⟨Z406,(R (R Z5045 u12 12) u76 76),Z406,Z406⟩,⟨(R u95 (R u93 Z1580 93) 95),Z7621,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,(R u113 Z2515 113),Z3491⟩,⟨⟨(R u16 Z791 16),(R (R Z5735 u60 60) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1847,(R (R Z7809 u40 40) u104 104),Z1847,Z1847⟩,(R Z2680 u124 124),Z3737⟩⟩,⟨⟨⟨Z88,Z4809,Z88,Z88⟩,⟨Z1107,(R (R Z7011 u40 40) u104 104),Z1107,Z1107⟩,Z2205,Z2946⟩,⟨⟨Z285,(R (R Z4968 u12 12) u76 76),Z285,Z285⟩,⟨(R (R Z1354 u89 89) u94 94),Z7381,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u45 Z2339 45),Z3278⟩,⟨⟨Z503,(R (R Z5187 u60 60) u124 124),Z503,Z503⟩,⟨(R u16 Z1626 16),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2552 113),Z3546⟩,⟨⟨Z927,(R (R Z6369 u40 40) u104 104),Z927,Z927⟩,(R u109 Z1905 109),Z2757,Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4902 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R (R (R Z7110 u40 40) u88 88) u104 104),Z1155,Z1155⟩,Z2229,Z3012⟩,⟨⟨(R u39 Z310 39),(R (R Z4991 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1396,(R (R Z7523 u40 40) u104 104),Z1396,Z1396⟩,(R u45 Z2394 45),(R Z3315 u124 124)⟩,⟨⟨Z554,Z5329,Z554,Z554⟩,⟨(R Z1760 u97 97),(R (R Z7710 u40 40) u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2590 49),Z3620⟩,⟨⟨Z970,Z6773,Z970,Z970⟩,(R Z1973 u104 104),Z2784,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3892,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,(R (R Z6840 u40 40) u104 104),Z1001,Z1001⟩,Z2150,(R Z2837 u103 103)⟩,⟨⟨Z186,(R (R Z4927 u12 12) u76 76),Z186,Z186⟩,⟨Z1211,(R (R Z7207 u40 40) u104 104),Z1211,Z1211⟩,Z2273,Z3180⟩,⟨⟨(R u16 Z358 16),(R (R Z5019 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z7582,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u49 Z2490 49),Z3413⟩,⟨⟨Z724,Z5533,Z724,Z724⟩,⟨Z1821,(R (R Z7797 u40 40) u104 104),Z1821,Z1821⟩,(R Z2654 u60 60),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R (R Z6951 u40 40) u104 104),Z1031,Z1031⟩,Z2182,Z2868⟩,⟨⟨Z262,(R (R Z4953 u12 12) u76 76),Z262,Z262⟩,⟨(R u29 Z1255 29),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2315 109),Z3242⟩,⟨⟨(R u65 Z447 65),(R (R Z5052 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,(R u49 Z2524 49),Z3498⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R (R Z5747 u60 60) u124 124),(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨Z1854,(R (R Z7813 u40 40) u104 104),Z1854,Z1854⟩,(R u113 Z2708 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4823 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z7060 u40 40) u104 104),Z1114,Z1114⟩,Z2212,(R Z2968 u60 60)⟩,⟨⟨Z289,(R (R Z4973 u12 12) u76 76),Z289,Z289⟩,⟨Z1360,(R (R Z7493 u40 40) u104 104),Z1360,Z1360⟩,(R u109 Z2359 109),(R Z3286 u60 60)⟩,⟨⟨(R Z508 u76 76),(R (R Z5205 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1723,(R (R (R Z7666 u40 40) u88 88) u104 104),Z1723,Z1723⟩,(R u113 Z2556 113),Z3569⟩,⟨⟨(R Z933 u81 81),Z6734,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1943,Z2768,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4907 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u31 31),(R (R Z7120 u40 40) u104 104),(R Z1170 u31 31),(R Z1170 u31 31)⟩,Z2235,(R Z3021 u60 60)⟩,⟨⟨(R u39 Z320 39),(R (R Z4998 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1406,(R (R Z7539 u40 40) u104 104),Z1406,Z1406⟩,(R u109 Z2409 109),Z3324⟩,⟨⟨(R Z559 u76 76),Z5363,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1765,(R (R Z7741 u40 40) u104 104),Z1765,Z1765⟩,(R u113 Z2604 113),Z3642⟩,⟨⟨(R Z984 u81 81),(R (R Z6798 u40 40) u104 104),(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R u39 Z1998 39) u40 40),Z2789,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4736 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R (R Z6857 u40 40) u104 104),Z1005,Z1005⟩,Z2156,Z2841⟩,⟨⟨(R Z191 u76 76),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1215,(R (R Z7257 u40 40) u104 104),Z1215,Z1215⟩,(R (R Z2292 u76 76) u124 124),Z3198⟩,⟨⟨Z365,(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),Z365,Z365⟩,⟨(R u29 Z1501 29),(R (R Z7605 u40 40) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2496 49),Z3430⟩,⟨⟨Z768,(R (R Z5574 u60 60) u124 124),Z768,Z768⟩,⟨Z1828,(R (R Z7801 u40 40) u104 104),Z1828,Z1828⟩,Z2666,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z6983,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2187,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z273,(R (R Z4957 u12 12) u76 76),Z273,Z273⟩,⟨Z1321,Z7352,Z1321,Z1321⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z3258 u125 125)⟩,⟨⟨Z478,(R (R Z5056 u12 12) u76 76),Z478,Z478⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,(R u49 Z2528 49),Z3505⟩,⟨⟨(R Z906 u17 17),(R (R Z5850 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1864,Z7830,Z1864,Z1864⟩,Z2734,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4855,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R Z7083 u88 88),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,Z2218,Z2991⟩,⟨⟨Z293,(R (R Z4978 u12 12) u76 76),Z293,Z293⟩,⟨Z1369,(R Z7501 u88 88),Z1369,Z1369⟩,(R u109 Z2363 109),Z3298⟩,⟨⟨Z531,Z5233,Z531,Z531⟩,⟨(R Z1737 u33 33),(R (R Z7689 u40 40) u104 104),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2576 49),Z3586⟩,⟨⟨(R Z957 u17 17),Z6742,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1956,Z2774,Z3823⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4911 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1193,Z7143,Z1193,Z1193⟩,Z2239,Z3041⟩,⟨⟨Z331,(R (R Z5002 u12 12) u76 76),Z331,Z331⟩,⟨Z1418,(R (R Z7543 u40 40) u104 104),Z1418,Z1418⟩,(R Z2433 u103 103),Z3337⟩,⟨⟨(R Z563 u76 76),(R (R Z5379 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u39 Z1783 39),(R (R Z7745 u40 40) u104 104),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2614 113),Z3649⟩,⟨⟨Z989,Z6807,Z989,Z989⟩,(R u39 Z2003 39),(R u39 Z2797 39),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4740 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,(R (R Z6861 u40 40) u104 104),Z1009,Z1009⟩,Z2171,Z2847⟩,⟨⟨(R u1 Z195 1),(R (R Z4938 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,(R (R Z7271 u40 40) u104 104),Z1219,Z1219⟩,(R u45 Z2299 45),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5040 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1505 29),(R (R Z7609 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2507 113),Z3469⟩,⟨⟨(R u16 Z781 16),(R (R Z5647 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1838,(R (R Z7805 u40 40) u104 104),Z1838,Z1838⟩,(R Z2675 u124 124),Z3730⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1062 29),(R (R Z7001 u40 40) u104 104),(R u29 Z1062 29),(R u29 Z1062 29)⟩,Z2197,(R u49 Z2895 49)⟩,⟨⟨Z281,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),Z281,Z281⟩,⟨Z1330,(R (R Z7371 u40 40) u104 104),Z1330,Z1330⟩,(R u45 Z2333 45),Z3268⟩,⟨⟨Z491,Z5100,Z491,Z491⟩,⟨Z1621,(R Z7658 u88 88),Z1621,Z1621⟩,(R u49 Z2532 49),Z3531⟩,⟨⟨Z921,(R (R Z5867 u60 60) u124 124),Z921,Z921⟩,(R Z1869 u104 104),Z2750,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4891 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z7098,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,Z2222,(R Z2996 u124 124)⟩,⟨⟨Z298,(R (R Z4984 u12 12) u76 76),Z298,Z298⟩,⟨(R u95 Z1391 95),(R Z7511 u88 88),(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R u45 (R u39 Z2384 39) 45),Z3306⟩,⟨⟨(R Z536 u12 12),(R (R Z5307 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1752,(R (R Z7706 u40 40) u104 104),Z1752,Z1752⟩,(R u49 Z2586 49),Z3596⟩,⟨⟨(R Z962 u17 17),Z6769,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1968,Z2780,Z3829⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4917 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1203,(R (R Z7147 u40 40) u104 104),Z1203,Z1203⟩,Z2243,(R Z3049 u124 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z5007 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1437 u12 12) u60 60),Z7555,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,Z2467,Z3352⟩,⟨⟨Z671,Z5427,Z671,Z671⟩,⟨Z1801,(R (R Z7770 u40 40) u104 104),Z1801,Z1801⟩,Z2628,Z3671⟩,⟨⟨Z993,Z6812,Z993,Z993⟩,(R u109 Z2116 109),Z2817,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R Z6825 u88 88),Z998,Z998⟩,Z2136,(R Z2834 u103 103)⟩,⟨⟨Z179,(R (R Z4922 u12 12) u76 76),Z179,Z179⟩,⟨Z1208,Z7156,Z1208,Z1208⟩,(R (R Z2267 u12 12) u60 60),Z3158⟩,⟨⟨Z354,(R (R Z5014 u12 12) u76 76),Z354,Z354⟩,⟨Z1444,(R Z7574 u88 88),Z1444,Z1444⟩,(R (R Z2485 u80 80) u104 104),Z3373⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z5478 u60 60) u124 124),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7775 u40 40) u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2651,Z3682⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z6896,Z1025,Z1025⟩,Z2178,(R Z2861 u40 40)⟩,⟨⟨(R u65 Z233 65),(R (R Z4946 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1225,(R (R Z7324 u40 40) u104 104),Z1225,Z1225⟩,(R u45 Z2312 45),(R Z3234 u31 31)⟩,⟨⟨(R u1 Z408 1),(R (R Z5046 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z7622,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3493⟩,⟨⟨(R u16 Z792 16),(R (R Z5740 u60 60) u124 124),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1848,(R (R Z7810 u40 40) u104 104),Z1848,Z1848⟩,Z2681,Z3739⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4810 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R (R Z7015 u40 40) u104 104),Z1108,Z1108⟩,Z2206,Z2964⟩,⟨⟨Z286,(R (R Z4969 u12 12) u76 76),Z286,Z286⟩,⟨(R (R Z1355 u89 89) u94 94),Z7397,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u109 Z2356 109),Z3279⟩,⟨⟨Z504,(R (R Z5191 u60 60) u124 124),Z504,Z504⟩,⟨(R Z1628 u31 31),(R (R (R Z7663 u40 40) u88 88) u104 104),(R Z1628 u31 31),(R Z1628 u31 31)⟩,(R u113 Z2553 113),Z3547⟩,⟨⟨(R Z930 u81 81),(R (R Z6371 u40 40) u104 104),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u109 Z1906 109),Z2760,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4904 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R Z7111 u88 88),Z1158,Z1158⟩,Z2230,Z3015⟩,⟨⟨Z314,(R (R Z4992 u12 12) u76 76),Z314,Z314⟩,⟨(R u95 Z1403 95),(R (R Z7531 u40 40) u104 104),(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u45 (R u39 Z2396 39) 45),Z3317⟩,⟨⟨Z556,Z5336,Z556,Z556⟩,⟨(R Z1761 u97 97),(R (R Z7711 u40 40) u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2591 49),Z3632⟩,⟨⟨Z971,Z6793,Z971,Z971⟩,(R Z1974 u104 104),Z2785,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4733 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,Z6846,Z1002,Z1002⟩,Z2151,(R Z2838 u103 103)⟩,⟨⟨(R Z188 u76 76),(R (R Z4930 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1212,(R (R Z7240 u40 40) u104 104),Z1212,Z1212⟩,Z2279,Z3182⟩,⟨⟨Z359,(R (R Z5020 u12 12) u76 76),Z359,Z359⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z7589 u40 40) u104 104),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u49 Z2491 49),Z3417⟩,⟨⟨(R u16 Z729 16),Z5535,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1822,(R (R Z7798 u40 40) u104 104),Z1822,Z1822⟩,Z2660,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4765 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R Z6971 u88 88),Z1035,Z1035⟩,Z2184,Z2871⟩,⟨⟨Z267,(R (R Z4954 u12 12) u76 76),Z267,Z267⟩,⟨Z1307,(R Z7336 u88 88),Z1307,Z1307⟩,(R u109 Z2318 109),(R u95 Z3246 95)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5053 u12 12) u76 76),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z7636 u88 88),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,(R u49 Z2525 49),Z3500⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R (R Z5750 u60 60) u124 124),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1858,(R (R Z7814 u40 40) u104 104),Z1858,Z1858⟩,(R u113 Z2713 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1117,Z7061,Z1117,Z1117⟩,Z2213,(R Z2970 u60 60)⟩,⟨⟨Z290,(R (R Z4975 u12 12) u76 76),Z290,Z290⟩,⟨Z1362,Z7494,Z1362,Z1362⟩,(R u109 Z2360 109),(R Z3289 u60 60)⟩,⟨⟨(R Z509 u76 76),Z5224,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1734 u33 33),(R Z7671 u88 88),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2557 113),Z3581⟩,⟨⟨(R Z934 u81 81),Z6735,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1945 u40 40),Z2770,Z3816⟩⟩,⟨⟨⟨Z139,(R (R Z4908 u12 12) u76 76),Z139,Z139⟩,⟨(R Z1172 u31 31),(R (R Z7129 u40 40) u104 104),(R Z1172 u31 31),(R Z1172 u31 31)⟩,Z2236,(R Z3023 u60 60)⟩,⟨⟨Z321,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),Z321,Z321⟩,⟨(R Z1410 u89 89),(R (R Z7540 u40 40) u104 104),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u109 Z2411 109),Z3328⟩,⟨⟨(R Z560 u76 76),Z5369,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u39 Z1770 39),(R (R Z7742 u40 40) u104 104),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2605 113),Z3644⟩,⟨⟨(R Z985 u81 81),Z6799,(R Z985 u81 81),(R Z985 u81 81)⟩,(R (R u39 Z2000 39) u40 40),(R u39 Z2790 39),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4737 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,(R (R Z6858 u40 40) u104 104),Z1006,Z1006⟩,Z2158,Z2842⟩,⟨⟨(R Z192 u76 76),(R (R Z4935 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1216,Z7264,Z1216,Z1216⟩,(R (R Z2293 u76 76) u124 124),(R Z3205 u125 125)⟩,⟨⟨(R u16 Z367 16),(R (R Z5027 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1502 29),(R (R Z7606 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2499 49),Z3456⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5581 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1832,(R (R Z7802 u40 40) u104 104),Z1832,Z1832⟩,Z2667,Z3725⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),(R (R Z6984 u40 40) u104 104),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2188,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z275,(R (R Z4959 u12 12) u76 76),Z275,Z275⟩,⟨Z1322,(R (R Z7354 u40 40) u104 104),Z1322,Z1322⟩,(R u45 Z2330 45),Z3264⟩,⟨⟨(R Z481 u12 12),Z5057,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,(R u49 Z2529 49),Z3506⟩,⟨⟨(R Z907 u17 17),(R (R Z5861 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1865 u104 104),Z7832,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2738,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4856 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R Z7087 u40 40) u104 104),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,Z2219,(R Z2993 u124 124)⟩,⟨⟨Z294,(R (R Z4980 u12 12) u76 76),Z294,Z294⟩,⟨Z1370,(R Z7503 u88 88),Z1370,Z1370⟩,(R u109 Z2364 109),Z3300⟩,⟨⟨(R Z533 u12 12),Z5234,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1749,(R (R Z7697 u40 40) u104 104),Z1749,Z1749⟩,(R u49 Z2577 49),Z3591⟩,⟨⟨(R Z958 u17 17),Z6743,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1957,Z2775,Z3825⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4912 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u95 Z1194 95),Z7144,(R u95 Z1194 95),(R u95 Z1194 95)⟩,Z2240,(R Z3046 u124 124)⟩,⟨⟨Z332,(R (R Z5003 u12 12) u76 76),Z332,Z332⟩,⟨Z1424,(R (R Z7544 u40 40) u104 104),Z1424,Z1424⟩,Z2435,Z3339⟩,⟨⟨Z564,(R (R Z5405 u60 60) u124 124),Z564,Z564⟩,⟨(R Z1789 u33 33),(R (R Z7746 u40 40) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2615 113),Z3651⟩,⟨⟨Z990,Z6809,Z990,Z990⟩,(R u45 Z2084 45),(R u39 Z2803 39),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4741 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R Z6862 u40 40) u104 104),Z1018,Z1018⟩,Z2173,Z2849⟩,⟨⟨(R u1 Z200 1),(R (R Z4939 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1220,Z7282,Z1220,Z1220⟩,(R u45 Z2301 45),(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5041 u12 12) u76 76),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1507 29),(R (R Z7610 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2508 113),Z3471⟩,⟨⟨(R u16 Z785 16),(R (R Z5660 u60 60) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1841 u40 40),(R (R Z7806 u40 40) u104 104),(R Z1841 u40 40),(R Z1841 u40 40)⟩,(R Z2676 u124 124),Z3732⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4796 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1065 u17 17),Z7004,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z2198,(R u113 Z2921 113)⟩,⟨⟨Z282,(R (R Z4964 u12 12) u76 76),Z282,Z282⟩,⟨Z1347,(R (R Z7372 u40 40) u104 104),Z1347,Z1347⟩,(R u45 Z2334 45),Z3272⟩,⟨⟨Z492,(R (R Z5112 u60 60) u124 124),Z492,Z492⟩,⟨(R u16 Z1623 16),(R Z7659 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2549 113),Z3540⟩,⟨⟨Z922,(R (R Z5869 u60 60) u124 124),Z922,Z922⟩,(R Z1870 u104 104),Z2754,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4895 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z7099 u40 40) u104 104),Z1148,Z1148⟩,Z2223,Z2997⟩,⟨⟨Z300,(R (R Z4987 u12 12) u76 76),Z300,Z300⟩,⟨(R u95 Z1392 95),(R (R Z7514 u40 40) u104 104),(R u95 Z1392 95),(R u95 Z1392 95)⟩,(R u45 Z2385 45),Z3310⟩,⟨⟨(R Z537 u12 12),Z5313,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1755,(R (R Z7707 u40 40) u104 104),Z1755,Z1755⟩,(R u49 Z2587 49),Z3613⟩,⟨⟨Z967,Z6770,Z967,Z967⟩,Z1969,Z2781,Z3830⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1204,(R (R Z7148 u40 40) u104 104),Z1204,Z1204⟩,Z2244,(R Z3050 u124 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z5008 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1438 u12 12) u60 60),Z7556,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,Z2473,Z3353⟩,⟨⟨(R u16 Z682 16),Z5434,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7771 u40 40) u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2641,Z3672⟩,⟨⟨Z994,(R Z6818 u88 88),Z994,Z994⟩,(R u109 Z2121 109),Z2820,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23962 ok23962)
