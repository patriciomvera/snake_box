import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s37111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952545) (lf 891789696731316236) (lf 57349)) (node (lf 158336117096464) (lf 12080930868) (lf 9003056061838852423768) (lf 158336117096464)) (node (lf 1613893) (lf 112160789856286) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 738675560972320788) (lf 17114587351) (lf 17114587351))) (node (node (lf 13356032135) (lf 3359035) (lf 7969732111551181389844) (lf 13356032135)) (node (lf 33538393350157) (lf 16107462768) (lf 33538393350157) (lf 33538393350157)) (node (lf 972888033719779464) (lf 109962840309806) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 3482023) (lf 7305739405685070168100) (lf 96217938927759)) (node (lf 64325255864357) (lf 7527172381168909221904) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 9371864833728054919240) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 1130537660177088582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47832446984211) (lf 1080971123422527516) (lf 1153022668266995760) (lf 47832446984211)) (node (lf 1548459) (lf 100066027552796) (lf 1548459) (lf 1548459)) (node (lf 119311441764553) (lf 698140414741495816) (lf 119311441764553) (lf 119311441764553)) (node (lf 1103514964915290292) (lf 8707610875103090622472) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597575) (lf 3326217) (lf 8707836057283482812428) (lf 1597575)) (node (lf 1026919682631049378) (lf 963880284506996808) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 139648580960286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668572) (lf 738675561106538518) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624254603) (lf 3227975) (lf 6789140491931134230550) (lf 13624254603)) (node (lf 846771849111306380) (lf 6715317483540607893520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 9372080992216517935150) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 129752774836272) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3383707) (lf 8707836070477622345764) (lf 26939175854089)) (node (lf 6936804533563976614036) (lf 116557896908816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 8855392030659290234956) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 1153049058358591592) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 900806791724818462) (lf 1071975465952673840) (lf 118209782145171)) (node (lf 4094074909) (lf 8265096193911231774748) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 1130531058946473992) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 7305793433487435923464) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 7969732108252646506510) (lf 4630814725)) (node (lf 2617548809) (lf 1080976068271767619) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 7527172396562072010796) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 137999715532836) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3490135) (lf 1153003976569258006) (lf 95118293049483)) (node (lf 96218744414351) (lf 7895918111459421437968) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 117659824472116) (lf 16040681615) (lf 16040681615)) (node (lf 16040943787) (lf 1044936279022436408) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 900827137522073616) (lf 882796790993518630) (lf 79724123619464)) (node (lf 101717107957927) (lf 9372080975723843518480) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 8855401042256591503444) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161841) (lf 9002641686692668473352) (lf 7584161841) (lf 7584161841))) (node (node (lf 118757323341960) (lf 13087522846) (lf 7305793459875714990136) (lf 118757323341960)) (node (lf 4228309039) (lf 139648446742556) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130494775330652172) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 8707908112678497615880) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 8560181040999756775438) (lf 4764803079)) (node (lf 7046832137) (lf 1135023662652096579) (lf 7046832137) (lf 7046832137)) (node (lf 57729259970569) (lf 8855446056262632734764) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1130538757407031332) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 7969741127546529169444) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 6715398548333900709904) (lf 3288702993) (lf 3288702993)) (node (lf 7584096329) (lf 112162400469046) (lf 7584096329) (lf 7584096329)) (node (lf 130307900154029) (lf 1130533261996294212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981046450943836164) (lf 711654507528044572) (lf 8560262118987189125158) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 7822203199355556839452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 138552827412566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 1080971124496269356) (lf 8707836088069808390212) (lf 990878240020267148)) (node (lf 17248542905) (lf 8855247890182446678046) (lf 17248542905) (lf 17248542905)) (node (lf 16980353229) (lf 1130534357749841932) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 7969669056758351577100) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 1098955282677366796) (lf 90119)) (node (lf 1351843) (lf 900827140072210486) (lf 9445795934007196483672) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 8265105202209998159902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 85222083657748) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731907719) (lf 3506491) (lf 1098959680723877908) (lf 9731907719)) (node (lf 90673421238059478307651620) (lf 1135039060579942512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874296242312) (lf 112161863598126) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 3277175) (lf 9076626836764408348708) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 8855337954478412857360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 8265105225299742343240) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438291503) (lf 1130531064315183192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777044238822162438) (lf 1134996726765027356) (lf 1062957271447273520) (lf 10256777044238822162438)) (node (lf 1564843) (lf 8265042150715703230492) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 1130494775062216712) (lf 14564384969) (lf 14564384969)) (node (lf 69826975031351) (lf 882780298319101960) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335443) (lf 3162383) (lf 9003074034455920082956) (lf 1335443)) (node (lf 1368103) (lf 13423108168) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 7895990184446622285868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 876645) (lf 882790749182656534) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3375437) (lf 8560027923010472411158) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8264843985735028801552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9297978767246163886132) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 134150821412912) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473615) (lf 3506559) (lf 9445705833427346587684) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 8855401004873196158992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 117661435084876) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946281) (lf 1130537662727225452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551422750854) (lf 918841536971112478) (lf 1071984262045827120) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 9371900838335818137628) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 1130534357481406472) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 9002893888271801679880) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 9002749776382260445198) (lf 13221568645)) (node (lf 7046832167) (lf 13691805772) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 8855337969871575646252) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 891802896575283236) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 3277145) (lf 7969885235038023893014) (lf 112709673787525)) (node (lf 131403384938639) (lf 9297870661063897497616) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528134) (lf 131953475846196) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722712109) (lf 1071957876786708536) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731948680) (lf 963849490866135056) (lf 1071947978161651750) (lf 9731948680)) (node (lf 101717107859607) (lf 86871887822876) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 9298167936022699835476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363565) (lf 639585917098639368) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 237595) (lf 1144003926154002462) (lf 8560181064089500958776) (lf 237595)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 882790748511567884) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 9445777875628221857800) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3359023) (lf 9002983963562884136974) (lf 2617434119)) (node (lf 11745468587) (lf 14362001475) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 9372026947921477763116) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 91267719888934) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3309929) (lf 9445480653445977653284) (lf 25840603750411)) (node (lf 1466419) (lf 95667175669776) (lf 1466419) (lf 1466419)) (node (lf 1513271053890715720) (lf 8855401025763917086774) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 139104396091597) (lf 1130537660042870852) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295408787) (lf 783712101566103580) (lf 9003056034351061729318) (lf 14295408787)) (node (lf 12416639157) (lf 9297942725255005323292) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 138553498501216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 900827139535339566) (lf 8781713136357328388164) (lf 1302559)) (node (lf 140750240579768) (lf 8264961087021922041886) (lf 140750240579768) (lf 140750240579768)) (node (lf 1826911) (lf 738675560569667598) (lf 1826911) (lf 1826911)) (node (lf 70927023841393) (lf 738667307924226060) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 7305793435686459179020) (lf 1106053)) (node (lf 1351717) (lf 12215148598) (lf 9445795942803289505896) (lf 1351717)) (node (lf 117111747322053) (lf 9371909846634584522782) (lf 117111747322053) (lf 117111747322053)) (node (lf 794713) (lf 891797948303196180) (lf 794713) (lf 794713))) (node (node (lf 110510650499205) (lf 3178821) (lf 8560172037099036901396) (lf 110510650499205)) (node (lf 90673421238059478307602444) (lf 16913031292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 8265105211006091182126) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 107762541953072) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 3375485) (lf 9002893903664964468772) (lf 11745222791)) (node (lf 101716973740197) (lf 7896125277042280857616) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 9298167929425630068808) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 1153059507812696152) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546503) (lf 1144000075715338268) (lf 1153029265336860720) (lf 10671546503)) (node (lf 1466523) (lf 7822338307344378200092) (lf 1466523) (lf 1466523)) (node (lf 15101272265) (lf 1130504670667014152) (lf 15101272265) (lf 15101272265)) (node (lf 140204310421687) (lf 1062924286098276360) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 3326223) (lf 6051198666989325418510) (lf 872488965)) (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 7527082324569524437036) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 1130537656955863062) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3244369) (lf 9076536757075279380502) (lf 42334217707533)) (node (lf 61026184060967) (lf 9371648630159615164432) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 8265060178308352278580) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110461640) (lf 138005219033136) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473613) (lf 711647908310794256) (lf 9076843009546522525732) (lf 3288473613)) (node (lf 31339772698647) (lf 123154966773776) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 9371954907919625748556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 1130538762238869612) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416376969) (lf 963877533244899358) (lf 1071986461069115440) (lf 12416376969)) (node (lf 2072765) (lf 9298122869240100470812) (lf 2072765) (lf 2072765)) (node (lf 1728715) (lf 1153006725885853704) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 8560181037701221892104) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 8560036925811680657422) (lf 11074183301)) (node (lf 3825606693) (lf 1144026463994478659) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745223) (lf 8855355984270085161004) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3440987) (lf 9002983967960930648086) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 7527046280379342618640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130856783495310) (lf 9372080995515052818484) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722466349) (lf 891820488761327684) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 7231952430489609371686) (lf 12013707411)) (node (lf 135801968418983) (lf 7527046286976412385308) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 139652204838996) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753663541484) (lf 9002650693891923230728) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1269907) (lf 819749694678155308) (lf 9076861034940148318264) (lf 1269907)) (node (lf 1564831) (lf 9297933719155262193694) (lf 1564831) (lf 1564831)) (node (lf 8389369885) (lf 1130512367516958732) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 9445795890026731372552) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 9076897040647423164430) (lf 10134560903)) (node (lf 15772016811) (lf 1080987066810892384) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 8264952088618760306734) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676901) (lf 882796796832153638) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 972867685371478052) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 7379517363785671557136) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890682896) (lf 9298167919530025418806) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 139104127590573) (lf 1153029267149291588) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295474325) (lf 878301993364799516) (lf 9076897053841562697766) (lf 14295474325)) (node (lf 499739) (lf 7896017197248293535772) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 139654083887216) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576181) (lf 9002749773083725561864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999886538786652302) (lf 819754099167117364) (lf 8707836089169320017990) (lf 999886538786652302)) (node (lf 565315) (lf 7822320294045380313118) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 882790748645785614) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002337) (lf 7969732107153134878732) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 8560181039900245147660) (lf 1597573)) (node (lf 99517413499013) (lf 918844280247222307) (lf 9445831973799331790956) (lf 99517413499013)) (node (lf 125908377247941) (lf 9371954882630858309662) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345474265) (lf 1130533258775068692) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1138699) (lf 3293509) (lf 9076861015148939018260) (lf 1138699)) (node (lf 103915460010125) (lf 1144052852273938499) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996997) (lf 9298167915131978907694) (lf 5167996997) (lf 5167996997)) (node (lf 16040911047) (lf 118757658394672) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973581) (lf 3473789) (lf 8707755005684329529380) (lf 1140973581)) (node (lf 101716973625493) (lf 9298077826646756917264) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 139651399532616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 1130534363923857512) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642887) (lf 783715955963707422) (lf 1107994367903711280) (lf 14429642887)) (node (lf 2056347) (lf 112160655638556) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 1130512367248523272) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 1152996279987863560) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 738668407435853838) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1008918473160097827) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 98967589650476) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 747687706351681572) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 828744798566744086) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 6715326490739862650896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 8265096207105371308084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 1130511270958104632) (lf 1925227) (lf 1925227))) (node (node (lf 139273) (lf 783715955024183312) (lf 9445795905419894161444) (lf 139273)) (node (lf 93694038668630720082395158) (lf 9298239956233342550032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834291348) (lf 138552156323916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8657969261) (lf 1153059509825962102) (lf 8657969261) (lf 8657969261))) (node (node (lf 14563844233) (lf 1080950779504255006) (lf 1108016358136594480) (lf 14563844233)) (node (lf 12684992669) (lf 131951865233436) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 698140415009931276) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658288700) (lf 9445624753240890982408) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 3326245) (lf 1098956382188994574) (lf 1105927)) (node (lf 7046897701) (lf 1080980471888609364) (lf 7046897701) (lf 7046897701)) (node (lf 7047028805) (lf 116559775957036) (lf 7047028805) (lf 7047028805)) (node (lf 7852630117) (lf 1071946881670430756) (lf 7852630117) (lf 7852630117))) (node (node (lf 6346382602072256233604) (lf 3162467) (lf 747687701318516772) (lf 6346382602072256233604)) (node (lf 62125695688749) (lf 8855211853688846254096) (lf 62125695688749) (lf 62125695688749)) (node (lf 5167980561) (lf 109963377180726) (lf 5167980561) (lf 5167980561)) (node (lf 132507057873101) (lf 1130522266879852612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 9076626837863919976486) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8855211860285916020764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 9298167937122211463254) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 675614714117668872) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 918841537910636588) (lf 9002902928456405270596) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 9371729702649489375262) (lf 17114325175) (lf 17114325175)) (node (lf 15101304989) (lf 1130531059214909452) (lf 15101304989) (lf 15101304989)) (node (lf 141304358887647) (lf 639588116121894924) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 738671705970737172) (lf 11208351879)) (node (lf 59926672416811) (lf 15033983072) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 8264961095818015064110) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 1130522264866586662) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 3244399) (lf 1098968476816900132) (lf 9731956875)) (node (lf 16308920467) (lf 8855256889685120040976) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 139650191573046) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 1044943975603830854) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339626117) (lf 963877533110681628) (lf 972878680487821360) (lf 99516339626117)) (node (lf 417835) (lf 7379517370382741323804) (lf 417835) (lf 417835)) (node (lf 1549287205854937160) (lf 1130480481410842632) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104664330421) (lf 7231871349203642138632) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6509813789) (lf 963869287243235380) (lf 9445777909713082318918) (lf 6509813789)) (node (lf 1614019) (lf 109961766567966) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1130531059349127182) (lf 1843423) (lf 1843423)) (node (lf 17249067233) (lf 747674507178983436) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 90117) (lf 1157564759124345056) (lf 972854491231944716) (lf 90117)) (node (lf 158336117080080) (lf 12080144436) (lf 9076843038133824847960) (lf 158336117080080)) (node (lf 46734412161093) (lf 9298077834343338311710) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 8560027921910960783380) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 16107044931) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 7822338317239982850094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671497359) (lf 3195253) (lf 7969822192339821985828) (lf 10671497359)) (node (lf 64325255864341) (lf 7822320286348798918672) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 7896161336625625464904) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 10940022812) (lf 891820483057057840) (lf 47832447049751)) (node (lf 1548443) (lf 9297978754052024352796) (lf 1548443) (lf 1548443)) (node (lf 14564384981) (lf 738675560167014408) (lf 14564384981) (lf 14564384981)) (node (lf 9298262528114529304756) (lf 9002758780282980319240) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1204363) (lf 3178765) (lf 9076770938758344933388) (lf 1204363)) (node (lf 1026915284114751620) (lf 1008916280780783688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 9372080983420424912926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668568) (lf 1130493676490096662) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 11476787339) (lf 3260743) (lf 7231862349700968775702) (lf 11476787339)) (node (lf 1062952877763674276) (lf 7379400270195359711248) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 7379517383576880857140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 138004547862576) (lf 1908841) (lf 1908841))) (node (node (lf 1140973577) (lf 3408255) (lf 8781623046772594769956) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 9298113855443775946768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 116561923440716) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718383) (lf 1153059508886437992) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985488007) (lf 900806791725080606) (lf 1108004263508508720) (lf 100615985488007)) (node (lf 8389107765) (lf 8855392004271011168284) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1062934733338279944) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 7969876220142187741192) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 8560027918612425900046) (lf 9463472261)) (node (lf 7046750245) (lf 1080976073842098252) (lf 7046750245) (lf 7046750245)) (node (lf 4899528773) (lf 7822320301741961707564) (lf 4899528773) (lf 4899528773)) (node (lf 1990891) (lf 828752501791981604) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3178841) (lf 8560172038198548529174) (lf 112710479093899)) (node (lf 131403384971431) (lf 8264852992934283558928) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040845511) (lf 9298122882434240004148) (lf 16040845511) (lf 16040845511)) (node (lf 9224444023324234301610) (lf 1130531062167699512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 918813493921603600) (lf 972868784883105830) (lf 79724123619464)) (node (lf 101717107957911) (lf 6641539521041959993372) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 117661971955796) (lf 65426780905495) (lf 65426780905495)) (node (lf 8657969201) (lf 9076428662987640897544) (lf 8657969201) (lf 8657969201))) (node (node (lf 118759605059732) (lf 1134996726899245086) (lf 8560172056890246201400) (lf 118759605059732)) (node (lf 4228309023) (lf 9372080982320913285148) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 85221546786828) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 8781695088973470040072) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3440941) (lf 8707754993589701623822) (lf 1543626759)) (node (lf 7046897673) (lf 1144030862041055299) (lf 7046897673) (lf 7046897673)) (node (lf 7047159881) (lf 123156845821996) (lf 7047159881) (lf 7047159881)) (node (lf 6778560549) (lf 1153011674963247140) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 8560036937906308562980) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 7527055287578597376016) (lf 7583703085) (lf 7583703085)) (node (lf 6510157841) (lf 8265096208204882935862) (lf 6510157841) (lf 6510157841)) (node (lf 139104396091621) (lf 1071964473856475204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645083369476) (lf 878288799225069596) (lf 8781623047872106397734) (lf 10182981059645083369476)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 139652339056726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 738665108900970504) (lf 16309182643) (lf 16309182643))) (node (node (lf 990895282651873428) (lf 11544059948) (lf 8707908145663846449220) (lf 990895282651873428)) (node (lf 17248526521) (lf 98966650126366) (lf 17248526521) (lf 17248526521)) (node (lf 14832738461) (lf 1130537656284774412) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 8559964867118130970636) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 155655) (lf 3227907) (lf 1107962482066325516) (lf 155655)) (node (lf 1368227) (lf 918834384642531382) (lf 8781713156148537688168) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 8855401012569777553438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 137998641790996) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3522875) (lf 1153002877057630228) (lf 110510650499207)) (node (lf 90673421184014633310388236) (lf 1144046255204073539) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1153059504457252902) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 3449251) (lf 7305793448880598712356) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 109960827043856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 117661166649416) (lf 46734814781461) (lf 46734814781461)) (node (lf 13503521126143666995246) (lf 1130533263338471512) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671546515) (lf 1134992876326379548) (lf 1071964470836232240) (lf 10671546515)) (node (lf 1564827) (lf 8855337961075482624028) (lf 1564827) (lf 1564827)) (node (lf 123709622493385) (lf 85221278351368) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798732086116386390102) (lf 891787497708060680) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597587) (lf 3211535) (lf 9076861010750892507148) (lf 1597587)) (node (lf 3691372583) (lf 13422362691) (lf 3691372583) (lf 3691372583)) (node (lf 12027664485213765386246) (lf 8264925065921484406828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 876647) (lf 1130511268676403222) (lf 876647) (lf 876647))) (node (node (lf 24740957888523) (lf 3457357) (lf 8707601875600417259542) (lf 24740957888523)) (node (lf 1062952877763625100) (lf 8855139796094808195088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 7527172400960118521908) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 138005084799024) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140957193) (lf 3539327) (lf 8707908128071660404772) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 117657408552976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 8855446073854818779212) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211053) (lf 1108015258624950299) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659209) (lf 954849988058832926) (lf 1099005860212703280) (lf 10134659209)) (node (lf 1548469) (lf 8265105201110486532124) (lf 1548469) (lf 1548469)) (node (lf 1827019) (lf 1130537656016338952) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 9076680864566774104072) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 9076536752677232869390) (lf 10000375941)) (node (lf 3825524745) (lf 1135019264605519939) (lf 3825524745) (lf 3825524745)) (node (lf 5973286983) (lf 109962706092076) (lf 5973286983) (lf 5973286983)) (node (lf 1990819) (lf 1130512369127571492) (lf 1990819) (lf 1990819))) (node (node (lf 95118293082253) (lf 3342681) (lf 8560181045397803286550) (lf 95118293082253)) (node (lf 855780147877691534) (lf 9371657637358869921808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122059348295822) (lf 9298239976024551850036) (lf 122059348295822) (lf 122059348295822)) (node (lf 68726792478797) (lf 1130537659237564472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731932296) (lf 963849490866397200) (lf 1098969576328527910) (lf 9731932296)) (node (lf 135802102669479) (lf 9297870667660967264284) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 9371954912317672259668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419363561) (lf 7969633025762309292040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 253979) (lf 1144021518340046878) (lf 8707755016679445807160) (lf 253979)) (node (lf 8523341855) (lf 8264916051025648255006) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1130511268005314572) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 8781713103371979554824) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3408175) (lf 9003056021156922195982) (lf 4764917767)) (node (lf 11611234443) (lf 14362894422) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 138550008840236) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 137999849750566) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 3342697) (lf 828752495148138532) (lf 25840603750407)) (node (lf 3691421747) (lf 9297942718657935556624) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256455483408) (lf 117659958689846) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 139104396091565) (lf 1107993268392067099) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670547) (lf 878297595318222876) (lf 9445777892120896274470) (lf 117108525670547)) (node (lf 1515703) (lf 6715425576528734748700) (lf 1515703) (lf 1515703)) (node (lf 9076798001593970114710) (lf 139653010145376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 7969732104954111623176) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080563215) (lf 1008901984982138926) (lf 9003074065242245660740) (lf 2080563215)) (node (lf 17181425852) (lf 100066161770526) (lf 17181425852) (lf 17181425852)) (node (lf 6510338135) (lf 1130494775464869902) (lf 6510338135) (lf 6510338135)) (node (lf 70927023841377) (lf 6789140486433576091660) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7969876222341210996748) (lf 1138821)) (node (lf 3557138469) (lf 12214362166) (lf 9445831971600308535400) (lf 3557138469)) (node (lf 112713432342661) (lf 8855446048566051340318) (lf 112713432342661) (lf 112713432342661)) (node (lf 8657838169) (lf 1130522263658627092) (lf 8657838169) (lf 8657838169))) (node (node (lf 13490004101) (lf 3195205) (lf 9002893894868871446548) (lf 13490004101)) (node (lf 95119232770189) (lf 17046986878) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 117659421818926) (lf 1925323) (lf 1925323)) (node (lf 15638257863) (lf 138001863180336) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 3391869) (lf 9445615761434799013924) (lf 11745353871)) (node (lf 134702322573477) (lf 8265060158517142978576) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 9371954905720602493000) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 1062977065811017832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282224791) (lf 1144021518205829148) (lf 972886377069330480) (lf 12282224791)) (node (lf 2056371) (lf 7896125283639350624284) (lf 2056371) (lf 2056371)) (node (lf 1008925627905638600) (lf 882790748243132424) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323415) (lf 1071931485487235080) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 6051207674188580175886) (lf 1409359877)) (node (lf 819750800901554310) (lf 954875276826345539) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503794375) (lf 7896017206044386557996) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 1107970730551590934) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3375445) (lf 9445471638550141501462) (lf 42334217805837)) (node (lf 61026184060943) (lf 6346391609265000529936) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 8855355988668131672116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108541542600) (lf 140747891277872) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 139277) (lf 711647910458277904) (lf 9445777891021384646692) (lf 139277)) (node (lf 65424767508519) (lf 9298167898639304491024) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 131955086458956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 1130537662861443182) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563860617) (lf 1008895937332641822) (lf 1099008059235991600) (lf 14563860617)) (node (lf 12685058221) (lf 8855446047466539712540) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1153059502443986952) (lf 2056403) (lf 2056403)) (node (lf 70926889558125) (lf 8707754990291166740488) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221666949) (lf 3178785) (lf 972855590743572494) (lf 13221666949)) (node (lf 3288637449) (lf 963886881576763476) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964745) (lf 112161729380396) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1130531060825522212) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3490139) (lf 9003056025554968707094) (lf 112710479093893)) (node (lf 1071961176664227982) (lf 7822194185559232315408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770662473870) (lf 7822320307239519846454) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792233005) (lf 891820486613844036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 10939924496) (lf 7305739406784581795878) (lf 14161191059)) (node (lf 135802505322663) (lf 7822194192156302082076) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 9372081013107238862932) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663541480) (lf 7231790284410349322248) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1269899) (lf 900814488306475052) (lf 7969885260326791331908) (lf 1269899)) (node (lf 2089151) (lf 8264925058224903012382) (lf 2089151) (lf 2089151)) (node (lf 15101305045) (lf 972862741059141644) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186097745982) (lf 9076897037348888281096) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 6051207677487115059220) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 1080987068958376032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 98967723868206) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 1130511269750145062) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879765196806) (lf 3309933) (lf 1044925280483147812) (lf 9961448981879765196806)) (node (lf 12148170899) (lf 7527091316375616405520) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473472743178256) (lf 9371954895824997842998) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 130307497500845) (lf 1153059506470518852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925125) (lf 918820090991370268) (lf 9445831935316424818726) (lf 12147925125)) (node (lf 516147) (lf 8264952078723155656732) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 9372081028500401651824) (lf 53332287348809) (lf 53332287348809)) (node (lf 134706483601589) (lf 9445471630853560107016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999903581552459926) (lf 900827139937992756) (lf 8707908146763358076998) (lf 999903581552459926)) (node (lf 581699) (lf 7896107270340352737310) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 882783600545136654) (lf 6376054815) (lf 6376054815)) (node (lf 17249067261) (lf 8560027917512914272268) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 8707754992490189996044) (lf 1138823)) (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 131951999451166) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942040) (lf 1071941933398343700) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3342661) (lf 9076897043945958047764) (lf 1006739467)) (node (lf 130304812884133) (lf 5829873768000938803216) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315497029) (lf 9371954891426951331886) (lf 7315497029) (lf 7315497029)) (node (lf 16040911015) (lf 138003205521456) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 3506557) (lf 9002902910864219226148) (lf 26939175854093)) (node (lf 134702591025317) (lf 9371864802941729341456) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400518164) (lf 9372081006510169096264) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718443) (lf 1130537662458789992) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429905047) (lf 878297595452440606) (lf 1153030364848504880) (lf 14429905047)) (node (lf 9224227824150015983770) (lf 9298077833243826683932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 679963) (lf 972862740790706184) (lf 679963) (lf 679963)) (node (lf 1144050111280365782) (lf 7231952413996934955016) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 6789140487533087719438) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1008918473160097859) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 9297969755648862617644) (lf 15503909063) (lf 15503909063)) (node (lf 1925351) (lf 1130494776941264932) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3359063) (lf 891795194289455126) (lf 86321394720907)) (node (lf 91277957880799342247591950) (lf 7379409277394614468624) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472097415308) (lf 116560312827956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449976939) (lf 1130512370469748792) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473609) (lf 810727102260609040) (lf 9076897052742051069988) (lf 3288473609)) (node (lf 93696104730989123407855654) (lf 9372026932528314974224) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 139651667968076) (lf 1761367) (lf 1761367)) (node (lf 7584194609) (lf 5239505895649074839560) (lf 7584194609) (lf 7584194609))) (node (node (lf 14564139157) (lf 1080971123556745246) (lf 1153052355081388080) (lf 14564139157)) (node (lf 16980091053) (lf 9298239962830412316700) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 738675560435449868) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672121417788) (lf 8560262102494514708488) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 8707745986390446866446) (lf 1006706695)) (node (lf 7046733833) (lf 14228414548) (lf 7046733833) (lf 7046733833)) (node (lf 4899512329) (lf 9371900847131911159852) (lf 4899512329) (lf 4899512329)) (node (lf 7315693637) (lf 1130534359360454692) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 3195235) (lf 6789149506826970382372) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 94567664025616) (lf 3288719377) (lf 3288719377)) (node (lf 7584096333) (lf 9298059833138968330294) (lf 7584096333) (lf 7584096333)) (node (lf 132507057873069) (lf 1044942876092203076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 1143993478645571600) (lf 8560172046994641551398) (lf 1220629)) (node (lf 9076653869361651925142) (lf 94568469331996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 9371954913417183887446) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 7231799291609604079624) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 954857684640227372) (lf 9076689904751377694788) (lf 103914386137229)) (node (lf 12819226783) (lf 7379508364282998194206) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1062934733606715404) (lf 14832804045) (lf 14832804045)) (node (lf 141304358887615) (lf 666609713886167052) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 6789140490831622602772) (lf 13355835527)) (node (lf 59926403964941) (lf 1135030259721961539) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 7527172397661583638574) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1044926383417786406) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 3285391) (lf 1107975676205858852) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 100065222246416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 7822338331533634011208) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 1130531063107223622) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 1008895937198424092) (lf 1044936275599491120) (lf 117108525670533)) (node (lf 94905178124558540946620442) (lf 7527091322972686172188) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1549291054346977352) (lf 698136016694919176) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1135041812513980628) (lf 7305658325498614562824) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6509813777) (lf 1008905279020490804) (lf 9076861042636729712710) (lf 6509813777)) (node (lf 1630403) (lf 9371846796239801221150) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 1062934733740933134) (lf 17114603743) (lf 17114603743)) (node (lf 141304224686305) (lf 7231871351402665394188) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 1044912086343614476) (lf 155653)) (node (lf 303139) (lf 13087703092) (lf 8781713147352444665944) (lf 303139)) (node (lf 46734412128261) (lf 8855392005370522796062) (lf 46734412128261) (lf 46734412128261)) (node (lf 2089183) (lf 747682760227078164) (lf 2089183) (lf 2089183))) (node (node (lf 1122313) (lf 3440955) (lf 8560036929110215540756) (lf 1122313)) (node (lf 59926403915789) (lf 16107724912) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 8265060175009817395246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 3211639) (lf 8560118002699601379364) (lf 11745239183)) (node (lf 64324987297813) (lf 7896107262643771342864) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 8855392028460266979400) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 1153059506604736582) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256632915856606773254) (lf 10469531676) (lf 972885277557686320) (lf 10256632915856606773254)) (node (lf 2056381) (lf 9371765730346996776988) (lf 2056381) (lf 2056381)) (node (lf 123709622509769) (lf 1130493675550572552) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041811574325428) (lf 9445480638052814864392) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1335435) (lf 3195149) (lf 8707908114877520871436) (lf 1335435)) (node (lf 1026919682161262724) (lf 1080973874818842696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 7527055302971760164908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589652184) (lf 85222217875478) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13624270987) (lf 3293511) (lf 7305649325995941199894) (lf 13624270987)) (node (lf 1062944631225090188) (lf 7526974222785304559632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 8264961099116549947444) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161865) (lf 130852286480432) (lf 7584161865) (lf 7584161865))) (node (node (lf 3288473615) (lf 3441023) (lf 9002983975657512042532) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 9371900831738748370960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 9298113888429124780108) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017710) (lf 1130534364192292972) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532423) (lf 900827138461597726) (lf 1153040260453302320) (lf 118208171532423)) (node (lf 4094009373) (lf 116558702215196) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 1130533257969762312) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 8560172030501967134728) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 8707601871202370748430) (lf 10000343173)) (node (lf 3825606695) (lf 13691543628) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964805) (lf 7896107278036934131756) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720901) (lf 3211609) (lf 8707745990788493377558) (lf 86321394720901)) (node (lf 131403384971407) (lf 8855148803294062952464) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966907023) (lf 123157382692916) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 1062950677531951160) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 918841536031588368) (lf 1044926379994775590) (lf 79724123619464)) (node (lf 105015777091751) (lf 7895918118056491204636) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 8855446078252865290324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111225898279995991999184944) (lf 6051171642093026263048) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118759605059720) (lf 1134993975838007326) (lf 8707746009480191049784) (lf 118759605059720)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 137998104920076) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 9003056017858387312648) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 8560262105793049591822) (lf 2617368583)) (node (lf 1400875) (lf 1080981565829988419) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 9298167914032467279916) (lf 5973286921) (lf 5973286921)) (node (lf 15906709733) (lf 1153059504323035172) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3228009) (lf 8707610890496253411364) (lf 1171471)) (node (lf 62125695672337) (lf 7822203192758487072784) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583899665) (lf 116560447045686) (lf 7583899665) (lf 7583899665)) (node (lf 132507057823949) (lf 1130534361507938372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537312403) (lf 774708756574732316) (lf 9445705834526858215462) (lf 10537312403)) (node (lf 3825655861) (lf 8855220867485170778140) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 131956428636256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 6789140484234552836104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873420) (lf 1135014320024813612) (lf 9003056050843736145988) (lf 990895282651873420)) (node (lf 12752224440) (lf 7379517371482252951582) (lf 12752224440) (lf 12752224440)) (node (lf 16980353181) (lf 1107970729880502284) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 9076473701182937939980) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155659) (lf 3260675) (lf 7231952416195958210572) (lf 155659)) (node (lf 1400995) (lf 954863182198366262) (lf 9003074085033454960744) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 117658348077086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 828747553519894548) (lf 794719) (lf 794719))) (node (node (lf 13490004103) (lf 3350935) (lf 7305739396888977145876) (lf 13490004103)) (node (lf 90673421238059478307651596) (lf 16912769148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 9298113871936450363438) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 101165472088112) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3187075) (lf 7969876235535350530084) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 9298059812248247402512) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610181) (lf 8855446071655795523656) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194347) (lf 1130534362850115672) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 1098986069003108400) (lf 12282159251)) (node (lf 2056383) (lf 109961632350236) (lf 2056383) (lf 2056383)) (node (lf 15101272277) (lf 137997836484616) (lf 15101272277) (lf 15101272277)) (node (lf 13798700558169410289718) (lf 972852292208689160) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 9076897039547911536652) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 8855220876281263800364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843811) (lf 1044920335768289302) (lf 843811) (lf 843811))) (node (node (lf 24740957921293) (lf 3178833) (lf 8781388851895389683734) (lf 24740957921293)) (node (lf 1433647) (lf 85771570872336) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 8265042163909842763828) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 135250333057072) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 26939175837705) (lf 702640711203520528) (lf 8781695104366632828964) (lf 26939175837705)) (node (lf 1499191) (lf 9371909838938003128336) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 123158993305676) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946225) (lf 1108015261108060268) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416376981) (lf 954870333990141982) (lf 1108013059601662000) (lf 12416376981)) (node (lf 1548461) (lf 8855401011470265925660) (lf 1548461) (lf 1548461)) (node (lf 2056415) (lf 1107970729612066824) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 9445615746041636225032) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 747675606690611214) (lf 11074117765)) (node (lf 7046897703) (lf 1135019269370642508) (lf 7046897703) (lf 7046897703)) (node (lf 7047028807) (lf 7896125292435443646508) (lf 7047028807) (lf 7047028807)) (node (lf 8929278100447367282850) (lf 972867689868099620) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479126669) (lf 3359067) (lf 8707754997987748134934) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 6715389541134645952528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855441318030) (lf 138550545711156) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727060930637) (lf 1153022670079524920) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 1008895936393117712) (lf 1107976775717486630) (lf 1543675923)) (node (lf 135802102669463) (lf 9371657643955939688476) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 131955623329876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419347177) (lf 8559928836122088685576) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1286299) (lf 878300894926897196) (lf 9002902921859335503928) (lf 1286299)) (node (lf 1564855) (lf 8855211861385427648542) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 891789696731144204) (lf 8389369933) (lf 8389369933)) (node (lf 70927023792239) (lf 9003074032256896827400) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 9003074035555431710734) (lf 4765048839)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 828753601303609382) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 3178861) (lf 882795691481890852) (lf 81604190059559036492267526)) (node (lf 3691405331) (lf 7822230214356251344912) (lf 3691405331) (lf 3691405331)) (node (lf 1513271052548505616) (lf 8855446061760190873654) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 132507057627309) (lf 1107993270875504708) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10537312389) (lf 810737553593761820) (lf 9076861025044543668262) (lf 10537312389)) (node (lf 1515701) (lf 7379508363183486566428) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 9372081019704308629600) (lf 1777753) (lf 1777753)) (node (lf 13724904574675183108148) (lf 8560027915313891016712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86441664369572064459407374) (lf 1080959579020197934) (lf 9076861041537218084932) (lf 86441664369572064459407374)) (node (lf 17181425848) (lf 9297978755151535980574) (lf 17181425848) (lf 17181425848)) (node (lf 8523620447) (lf 85221681004558) (lf 8523620447) (lf 8523620447)) (node (lf 70927023743073) (lf 7231862344203410636812) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8560172032700990390284) (lf 1204357)) (node (lf 6778363941) (lf 13087719478) (lf 9076870070726705397868) (lf 6778363941)) (node (lf 117111478853765) (lf 123155906297886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056865) (lf 1044920335634071572) (lf 1056865) (lf 1056865))) (node (node (lf 13490069641) (lf 3227973) (lf 8560262109091584475156) (lf 13490069641)) (node (lf 130303739125925) (lf 17046683715) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 8855446057362144362542) (lf 1663115) (lf 1663115)) (node (lf 15638257831) (lf 108862053597232) (lf 15638257831) (lf 15638257831))) (node (node (lf 6420178585566483398790) (lf 3416479) (lf 7969885242734605287460) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 8855355968876922372112) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 131954818023496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 1130533264412213352) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429708439) (lf 774708756708950046) (lf 1044943972181000240) (lf 14429708439)) (node (lf 1400987) (lf 8265060165114212745244) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 1130511267736879112) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 1098953083654111240) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 9076473702282449567758) (lf 2483101701)) (node (lf 1035927981531652258) (lf 954875284275494988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512007) (lf 8264952087519248678956) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 1153059503383511062) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 747680004737122326) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 6420178585559972954128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 112162266251316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957033582792) (lf 140754333728816) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3288473613) (lf 878288798419763216) (lf 9003074047650059616292) (lf 3288473613)) (node (lf 65424767508503) (lf 9371954874934276915216) (lf 65424767508503) (lf 65424767508503)) (node (lf 9002984002601856041108) (lf 9298239989218691383372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194665) (lf 1108016360619688046) (lf 7584194665) (lf 7584194665))) (node (node (lf 14564139159) (lf 1008893184392585246) (lf 1108015258624950320) (lf 14564139159)) (node (lf 12685058205) (lf 123155772080156) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 698136016963354636) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658419804) (lf 9002902895471056437256) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221798021) (lf 3244321) (lf 1044913185855242254) (lf 13221798021)) (node (lf 7046832165) (lf 1008922871206674499) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 9371864818334892130348) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1062939682415673380) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3318163) (lf 9076843001849941131286) (lf 112711552835717)) (node (lf 3288719405) (lf 7895981161854204739600) (lf 3288719405) (lf 3288719405)) (node (lf 6510190665) (lf 8265042165009354391606) (lf 6510190665) (lf 6510190665)) (node (lf 110016382146554406048989228) (lf 1130512371275055172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 9664225296) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 135801968320663) (lf 7895981168451274506268) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 8855446079352376918102) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753663525096) (lf 7305577260705321746440) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1286173) (lf 900827139401121836) (lf 8560181070686570725444) (lf 1286173)) (node (lf 12819292335) (lf 95668115193886) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 1130522263121756172) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 9445831918823750402056) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 9002686729286012026900) (lf 13355786375)) (node (lf 1417261) (lf 15033720928) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 7379517380278345973806) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3342701) (lf 1062939679261065252) (lf 87420906365067)) (node (lf 16308936883) (lf 7822239221555506102288) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 131953610063926) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 972886381565771846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408773) (lf 918841536836894748) (lf 882806686598234160) (lf 14295408773)) (node (lf 516139) (lf 98966515908636) (lf 516139) (lf 516139)) (node (lf 53332287332425) (lf 139654889193596) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461525) (lf 747672308155727880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 999903581552459918) (lf 918841538447507508) (lf 9003056051943247773766) (lf 999903581552459918)) (node (lf 614467) (lf 8265042151815214858270) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 1130511268139532302) (lf 8523603999) (lf 8523603999)) (node (lf 141304358904033) (lf 8707601870102859120652) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 9076689873965052117004) (lf 1204359)) (node (lf 125906229436549) (lf 954873085252239432) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 9298239963929923944478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095064) (lf 1107970730417373204) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9597722763) (lf 3162439) (lf 6125057705276382412822) (lf 9597722763)) (node (lf 130303739076749) (lf 6346382602065745772560) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 131953073193006) (lf 5167947789) (lf 5167947789)) (node (lf 16577781959) (lf 127553751547952) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973581) (lf 3539325) (lf 9076689887159191650340) (lf 1140973581)) (node (lf 134702591025301) (lf 8265096187314162008080) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 7896161338824648720460) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040943791) (lf 1108013062084804712) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 810734798842003486) (lf 1044953867785797680) (lf 100615985488019)) (node (lf 1548349) (lf 9371864809538799108124) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 1130522262853320712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 8560117987306438590472) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 7231862345302922264590) (lf 4630618117)) (node (lf 3288653861) (lf 1008918479804039244) (lf 3288653861) (lf 3288653861)) (node (lf 14430036103) (lf 8264961094718503436332) (lf 14430036103) (lf 14430036103)) (node (lf 1990887) (lf 90170355744804) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3408215) (lf 972859988790083606) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 7526983229984559317008) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681671) (lf 9298113875234985246772) (lf 16040681671) (lf 16040681671)) (node (lf 16040960235) (lf 972878684984377400) (lf 16040960235) (lf 16040960235))) (node (node (lf 401425) (lf 819734301515366416) (lf 9445831934216913190948) (lf 401425)) (node (lf 93696104730989123407855638) (lf 138548129792016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 9372081008709192351820) (lf 65426915254343) (lf 65426915254343)) (node (lf 8657969257) (lf 630578717843881992) (lf 8657969257) (lf 8657969257))) (node (node (lf 14564139145) (lf 10940039198) (lf 1108019656671526960) (lf 14564139145)) (node (lf 16980091037) (lf 9372026939125384740892) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1130493675819008012) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 8707836055084459556872) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 9076680867865308987406) (lf 1543577607)) (node (lf 3825606665) (lf 14227767363) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745221) (lf 8265105209906579554348) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 1130537657895387172) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3309923) (lf 7231871364596804927524) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 9297933711458680799248) (lf 7583703087) (lf 7583703087)) (node (lf 6510190609) (lf 7822338321638029361206) (lf 6510190609) (lf 6510190609)) (node (lf 139104127639757) (lf 1130531062973005892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 1144021517400522768) (lf 9002893904764476096550) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 9297933718055750565916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 131955757547606) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 8559964864919107715080) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 954870334929666092) (lf 9445624786226239815748) (lf 121506572181645)) (node (lf 17114325167) (lf 7896017198347805163550) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 1130533258238197772) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 6051207673089068548108) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 7231862348601457147924) (lf 11208417415)) (node (lf 26941055082509) (lf 1144037461594194016) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 7822320302841473335342) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 3342703) (lf 1153011673150652452) (lf 96216999387271)) (node (lf 1482805) (lf 9297978747454954586128) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 8855355999663247949896) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 1130533262130511942) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957683957892) (lf 1080953531236483100) (lf 1062950674377408560) (lf 7822230220957683957892)) (node (lf 1564861) (lf 7822239228152575868956) (lf 1564861) (lf 1564861)) (node (lf 1549291054346960968) (lf 1130481580922486792) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1135041812513980596) (lf 7969741112153366380552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6509797393) (lf 1080962877555081268) (lf 8707908156658962727000) (lf 6509797393)) (node (lf 1663171) (lf 8265060166213724373022) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130533258372415502) (lf 15101321375) (lf 15101321375)) (node (lf 17249050865) (lf 8560036924712169029644) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 1062926485121531916) (lf 286725)) (node (lf 319523) (lf 1135006073083625524) (lf 9076861052532334362712) (lf 319523)) (node (lf 97926681115943860034904130) (lf 116558836432926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826975) (lf 1130494775867523092) (lf 1826975) (lf 1826975))) (node (node (lf 9740205138888510980100) (lf 3473723) (lf 9002758786880050085908) (lf 9740205138888510980100)) (node (lf 90671650296583557193433100) (lf 1135039055815114819) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296258696) (lf 8855355985369596788782) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3252619) (lf 8707691955289546227748) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 8265042144118633463824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 1044953871208480856) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777031044682629126) (lf 13087506460) (lf 1044942872669356080) (lf 10256777031044682629126)) (node (lf 1564851) (lf 7527172387765978988572) (lf 1564851) (lf 1564851)) (node (lf 15101272279) (lf 747682759421771784) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 828737101985349640) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3244301) (lf 9076842996352382992396) (lf 1597579)) (node (lf 8412526040113556504708) (lf 13422362659) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7822203208151649861676) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 137998776008726) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7969732112650693017622) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 7822122127965194256400) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 112713566560397) (lf 100067638165556) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040712) (lf 138004682096688) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 139279) (lf 3473791) (lf 9076770951952484466724) (lf 139279)) (node (lf 9002839869819446395028) (lf 8265105194513416765456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 9371900864724097204300) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 1099008059235991579) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 918821190502998046) (lf 1062977062656868400) (lf 118209782210711)) (node (lf 8389107757) (lf 9298113862040845713436) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 1071941932593037320) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 8707745983091911983112) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 8781388847497343172622) (lf 11074084997)) (node (lf 3288653833) (lf 13690830915) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 8265042159511796252716) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 1130511269615927332) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 3227993) (lf 9076680872263355498518) (lf 95117487743109)) (node (lf 131404458746023) (lf 86871082516496) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040648847) (lf 9298167918430513791028) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930667) (lf 1130533261190987832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731948684) (lf 954842291477438480) (lf 1062940778772693030) (lf 9731948684)) (node (lf 135802505339063) (lf 8264852999531353325596) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 123159530176596) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107241) (lf 6124958618387998687240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118759605043336) (lf 1135014319085289502) (lf 7969885253729721565240) (lf 118759605043336)) (node (lf 4228243487) (lf 7822194193255813709854) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 828747552983023628) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 9076842994153359736840) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3506477) (lf 8781623034677966864398) (lf 4764852231)) (node (lf 3154485291) (lf 14362632278) (lf 3154485291) (lf 3154485291)) (node (lf 7047028745) (lf 131952938975276) (lf 7047028745) (lf 7047028745)) (node (lf 16443580645) (lf 91269867372582) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3260777) (lf 9002758795676143108132) (lf 25840603766799)) (node (lf 7583703057) (lf 8264925050528321617936) (lf 7583703057) (lf 7583703057)) (node (lf 7584096273) (lf 8265105215404137693238) (lf 7584096273) (lf 7584096273)) (node (lf 132507057823917) (lf 1098986071620747332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147925139) (lf 878296495806578716) (lf 8707908129171172032550) (lf 12147925139)) (node (lf 12416639157) (lf 95667980976156) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 9298240000213807661152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 7231862342004387381256) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 9076843027138708570180) (lf 8117414155484147122316)) (node (lf 140750240579768) (lf 7896026205547059920926) (lf 140750240579768) (lf 140750240579768)) (node (lf 9298167940976408625308) (lf 1153006726154289164) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2105473) (lf 6125057699778824273932) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 8707691942095406694412) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1008906378532118582) (lf 9076861061328427384936) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 9298122870339612098590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8657838169) (lf 882790749048438804) (lf 8657838169) (lf 8657838169))) (node (node (lf 9731907717) (lf 3547567) (lf 7305793440084505690132) (lf 9731907717)) (node (lf 90673421238057828838834188) (lf 16912449603) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 9371900848231422787630) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 138001057775664) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 3219847) (lf 8560172045895129923620) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 7822338300747308433424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 123158724870216) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 1130537661385048152) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429642899) (lf 1144003926019784732) (lf 1107993268392067120) (lf 14429642899)) (node (lf 1466539) (lf 9298059818845317169180) (lf 1466539) (lf 1466539)) (node (lf 14564368585) (lf 828747552714588168) (lf 14564368585) (lf 14564368585)) (node (lf 140204310421719) (lf 1044909887320358920) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1089541) (lf 3260687) (lf 9445840928222028414988) (lf 1089541)) (node (lf 100617059360903) (lf 1144024264971190339) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 95669054717996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 1130533258909286422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3211601) (lf 9002749780780306956310) (lf 42333143965709)) (node (lf 26941189316623) (lf 9297861653864642740240) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 109963242962996) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957033582820) (lf 135248185573424) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1140957193) (lf 878287698908119056) (lf 9003056033251550101540) (lf 1140957193)) (node (lf 31339772796951) (lf 8855446040869469945872) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834406084) (lf 9298167931624653324364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211049) (lf 1108015258960576620) (lf 7584211049) (lf 7584211049))) (node (node (lf 14563860629) (lf 963857187447791646) (lf 1153049056546455600) (lf 14563860629)) (node (lf 1548445) (lf 117658213859356) (lf 1548445) (lf 1548445)) (node (lf 1826971) (lf 1130538755527983112) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 7969885227341442498568) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 7969741115451901263886) (lf 13221601413)) (node (lf 7046750217) (lf 1144026466477916236) (lf 7046750217) (lf 7046750217)) (node (lf 4899528713) (lf 8265060173910305767468) (lf 4899528713) (lf 4899528713)) (node (lf 1876069) (lf 1130522264732368932) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3391835) (lf 8560262110191096102934) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 7379472327789397770256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528078) (lf 139650057355316) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930605) (lf 1153059505665212472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 1080943082922860560) (lf 1153012772662280230) (lf 10134659219)) (node (lf 100617327796375) (lf 6715389547731715719196) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 138552693194836) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 8707502788712033533960) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302683) (lf 819749701120606252) (lf 8707908139066776682552) (lf 1302683)) (node (lf 1564847) (lf 94568603549726) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 891797947766325260) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 9076861008551869251592) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9076861011850404134926) (lf 9597689991)) (node (lf 11745452171) (lf 1144031966183538774) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 9372080991117006307372) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1130504672680280102) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 3195245) (lf 891802890870849572) (lf 9961376916589078724614)) (node (lf 7717969971) (lf 98965710602256) (lf 7717969971) (lf 7717969971)) (node (lf 1513271053890715664) (lf 123157516910646) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 139104127590605) (lf 1130538759554515012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147990677) (lf 810733699330375708) (lf 9445804913718660546598) (lf 12147990677)) (node (lf 499755) (lf 7822230220953321111580) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 138554572243056) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576213) (lf 8707601867903835865096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 855771350710796430) (lf 11678277678) (lf 8560262136579375169606) (lf 855771350710796430)) (node (lf 17181409464) (lf 7527172388865490616350) (lf 17181409464) (lf 17181409464)) (node (lf 6510338079) (lf 137998239137806) (lf 6510338079) (lf 6510338079)) (node (lf 70926889525345) (lf 7305649320498383061004) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7969885229540465754124) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1135007169977540662) (lf 9076897092324469669996) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 9298167906335885885470) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490649) (lf 1130531059751780372) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 900799099506311300) (lf 3260741) (lf 9003056024455457079316) (lf 900799099506311300)) (node (lf 130303739125901) (lf 17047249022) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 123156980039726) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 138001997414448) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3441021) (lf 8560181053094384680996) (lf 1187857)) (node (lf 103916265447589) (lf 112159850332176) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 138551887888456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 1071984265065775208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159239) (lf 774706001822973982) (lf 1062958370958917680) (lf 12282159239)) (node (lf 2056363) (lf 8855355975473992138780) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 891797947497889800) (lf 761883) (lf 761883)) (node (lf 140204310192311) (lf 1107960283043069960) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 6125057700878335901710) (lf 4630585349)) (node (lf 1035923583015338118) (lf 963882476215304259) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 8855247897879028072492) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 747687708499165220) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 9076545764274534137878) (lf 81000833945388945089052676)) (node (lf 91276186993368266130636814) (lf 6641539514444890226704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464460) (lf 9298077846437966217268) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957033566408) (lf 882806692436803640) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3288473609) (lf 774698305241579536) (lf 9076861023945032040484) (lf 3288473609)) (node (lf 65424633159703) (lf 131951059927056) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 9372026965513663807564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 1153059509691744372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12416360585) (lf 1080953531370700830) (lf 1153051255569743920) (lf 12416360585)) (node (lf 16980091061) (lf 9371954881531346681884) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1130481581190922252) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419772) (lf 9076689871766028861448) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7231862348606289805445) (lf 3277089) (lf 1071934784022118414) (lf 7231862348606289805445)) (node (lf 3825508361) (lf 1080980466318344259) (lf 3825508361) (lf 3825508361)) (node (lf 5973286981) (lf 7896161321232462676012) (lf 5973286981) (lf 5973286981)) (node (lf 7047258149) (lf 1130533259848810532) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3514795) (lf 9076861016248450646038) (lf 112711552966797)) (node (lf 26941189365777) (lf 8264916043329066860560) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583932489) (lf 8855337975369133785142) (lf 7583932489) (lf 7583932489)) (node (lf 139104396091627) (lf 972885282054144068) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 13087408144) (lf 8707691956389057855526) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 123159664394326) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 8707529810309797806088) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946329101) (lf 918828892922937388) (lf 8707755023276515573828) (lf 1946329101)) (node (lf 12819292319) (lf 9297942726354516951070) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 1044920335097200652) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 6051171644292049518604) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 6125057704176870785044) (lf 10134610055)) (node (lf 26941055131661) (lf 15033172035) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 7822239238048180518958) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 972868789379727398) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 3162479) (lf 1071946878650023972) (lf 96216999387275)) (node (lf 12282388627) (lf 8264961079325340647440) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 138550679928886) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 1130522267014070342) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295670933) (lf 954870333855924252) (lf 891813885987192880) (lf 14295670933)) (node (lf 516123) (lf 9371756723147742019612) (lf 516123) (lf 516123)) (node (lf 12691792317210438565960) (lf 698134917183275016) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664461493) (lf 6789149491433807593480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080612369) (lf 954862087988478004) (lf 9076843028238220197958) (lf 2080612369)) (node (lf 680003) (lf 8855337962174994251806) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 1044920335231418382) (lf 15101321431) (lf 15101321431)) (node (lf 17249067249) (lf 9002749775282748817420) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 8560262104693537964044) (lf 1335431)) (node (lf 810742502000967812) (lf 963880282359513160) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7822338331541218279556) (lf 138549069316126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942040) (lf 1153059503249293332) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11476770955) (lf 3211591) (lf 738672805482364950) (lf 11476770955)) (node (lf 130304812884109) (lf 6420169578360718196752) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315496973) (lf 138550143057966) (lf 7315496973) (lf 7315496973)) (node (lf 16577781927) (lf 138004279394352) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 3359103) (lf 8560262117887677497380) (lf 1140973577)) (node (lf 134702322458773) (lf 8855391997673941401616) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 8265096220299510841420) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718439) (lf 1130538761970434152) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532435) (lf 878300893987373086) (lf 1062968266563715120) (lf 118208171532435)) (node (lf 4094074925) (lf 7896161312436369653788) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1044920334828765192) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 8707691939896383438856) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 7305649321597894688782) (lf 4630683653)) (node (lf 3825524773) (lf 1080976071694614604) (lf 3825524773) (lf 3825524773)) (node (lf 8486466154191170060422) (lf 100067101294636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 90168208261156) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 3424599) (lf 1107967979624464406) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 7822131135164449013776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13624729743) (lf 8265105214304626065460) (lf 13624729743) (lf 13624729743)) (node (lf 15906726059) (lf 1130522266074546232) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 878301992559493136) (lf 828753594659766310) (lf 79724190736521)) (node (lf 93696104730988573316399126) (lf 139647641436176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 8265105231896812109908) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084153393) (lf 8707493781512778776584) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101165137297544) (lf 10603749406) (lf 1153055653616320560) (lf 101165137297544)) (node (lf 1564735) (lf 138548935098396) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 747682759690207244) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 9445705818034183798792) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3375405) (lf 7969885230639977381902) (lf 2617319431)) (node (lf 7046897713) (lf 14228676692) (lf 7046897713) (lf 7046897713)) (node (lf 48933166948361) (lf 117659287601196) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 1107975678689460260) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 3342691) (lf 7305658340891777351716) (lf 7527046286980976582794)) (node (lf 62125695688721) (lf 9371720687753653223440) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583932433) (lf 8265060179407863906358) (lf 7583932433) (lf 7583932433)) (node (lf 139104127639725) (lf 1062957274601717828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 734173611149213724) (lf 8560181054193896308774) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 6715398554930970476572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 9372026971011221946454) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 8707538817509052563464) (lf 16577880275) (lf 16577880275))) (node (node (lf 846763051944411276) (lf 963864889196724268) (lf 8560262135479863541828) (lf 846763051944411276)) (node (lf 17114325151) (lf 8264952079822667284510) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1071941932861472780) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106302) (lf 7305586270103599759372) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 59926672416805) (lf 1144037459110920259) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258756) (lf 8265042160611307880494) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 3457393) (lf 7231952429390097743908) (lf 9731956871)) (node (lf 29140480991253) (lf 9371765723749927010320) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 112163608428616) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1130534361642156102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 1080949679992627228) (lf 1107986671322202160) (lf 1237015)) (node (lf 1548467) (lf 8264961085922410414108) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 698139315229851656) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513849524) (lf 8560036922513145774088) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1297089471254331408) (lf 1080971125033140276) (lf 8781695132953935151192) (lf 1297089471254331408)) (node (lf 1728707) (lf 8855355976573503766558) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 1130537656418992142) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 882782497342357516) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p37111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b49c8c6690d654e3e97a8086a71b227c982538b804603829c4c34b04714e1e1f8803708194dee1fc937aa70b04140a45383898e052297ad2f511254e060ed817ca6ff00dc971537b80a64dea9bec69525654dee23b8422a6f30fcc344853d085d4dde1ef860903e54dd693c889ea6e71e7c3d0869725814db6452936d0d4d4dc62d584b0a6df4c6c2abc6430e49154e2ab85530b754db646a88e8a6d74b6c47053698c861dea971c3f10cbe1434206456987f611bc97145678ace16a42b453678b064d9627c8564a6c7003407753618a1e10329afc0f9028d4d76339852325c948f61fc923c830f0fcc21781870656228a9adc6890a8610ba1afc69d00ea10fa1aec35d070e0d7a9acc043027e1e8a9abc06303d6061a9aac6670d654d4e3bd82f50e014d461e9922c905b241c416534f8c9218f441ec55b087d0cae47d883c864f0cac1bf8326a69b17fc2188560a697174c2fb861ca4ef020493b534982e2177c29949058bf218823c5c62f0f16236c4878904a50f0f7494353478412013410f4785891a132a3bfc7691749162e2e9858b0c391c063c286350efd1bf638086330df94d163d285cd01624b0c369828d26872464432c90110c94d0613382bc8a4314842dd533f8d7a1c9299ec09d01b14cee3ac86730ef94ce6084802c84770f5c1ed823aa66f0f541ab53358c624cce3198724a65b16b4265523b857a1e9c91d4861a65a2182998c09d02294cbe2ff85ba8f47027406e479f8f3e18f43d152df86f64b7c488532d922a248a928c1cf24a216ea995c20b0d3e08ea994c5d525914c9e1e7928ca647167c99153258bf21874991c5a3099118961fc85d30baa1092311c6250b3e188a990c5d925914c7e495888b86f6223c445433d867a4c76492887d921621f298dc6970fae1e720fac3db03e907960e681e4a6330f3c39253178bfa187298ac09d01b54c4e0e981cd01b54c4644f8903921e240a987c127026604f47ec530d841a09ac016530b879e0f92984c0ff02912016402889d08594c1e00f864ca60b1a34216c3f308594c0e2d784caa6030fcc036842ea5ff082c34d864ca5fb05542a98504a5f711ec35652f98bf2132a97bc69b00e608da97ac90f10354bce96d88aca5e322744868818a5df119c2268d98a5db09a416552eb8a2a4ba648b88b7921622da973c723022a132a972c3f908f24b8e0248422a5c31a3c35752df9242220296ec5c30f69102e1f8840a88530fcc21452db921a227296cc5a70b7212ca96bc13320154b5603792d380ea132a3dac7a50f694b4603c92cc8f6f1e941d187b6a59f1a3c35652cd8102132a3adc7ad0eb54b2e1f8865508b2102a964c5f90c391d6e3ad85baa58f09a4051811481c718241ef87e281bf037c00980e2a47f0f5c91f52c58bb6104425947758eea1dbc32652c3874e1b4c3dd41f3839e07ca960c5fb0f561fe495fc3d30fc54af66b292bb8fd235aa3e3c5e10f8d4ae63d487c50f8e1d64336864c87df08240238675063608921f6c3ef06fa0fb2404c053083d201e0078809100d4ade1ee87e4a56b19a420e52b384160d2411c52b18ab210fa957c0a305820452956c6670d5d4aae3ac834d0f414aa62ed84b6a54f489c5cc80b116b51f963d587e4a54b0fe4104805500594a8e27c85baa54319bc2548424a4d7176c2dd400b801600049354833921e20ca47bc90d11ed4a7e33b80550841226646a8898a4d7058c935857890b31d643d048119022216241bc8cb02c2204441b40a783a6029a94ec8e7119323ec464529b8baa4a6624684b2a52f1eac11d869b0d3e1f9294ac69f04714a4e105823aa4531764914417b8772078a0b5c17b02d600b2948c16902ea00b2947c6430ef94a3613482d083c7177c0f1528b8bb614c2944c723099d07d630381cf022607d293ac1cd24e94a1e3d586050e461f8a942c20b0d4208ea941c3af07d54a0644a8827920e209a93fc3b107d549ce0e69272906b23ec41a48f1920e23c293ec5d5096549ae9358832a4f71ea43e35279921e224a93bc6a1047122ee49088ba9183245443048bf91ae2302409c813117d499e0e69266a4eb178c939c3af03c949c62f084b8a4df0eb4929526d912649ae48788c4a457178c91552678bca499a3efc7ab0fbd49a6449890f11c5499e1de81e4a4cb084c87952638d7a1be2930c8731216245a92fc26905991ade318879c8d6b1ad431886b6a4bb205c48d48ff8d2e1e7240ac81511fd49261d29248a4b7247c4885259875a0f92916c36d2459495e06981e4a4ab0834107839aa4a709a415352438f4a490a421c915108549460aa81f290e32454438524f87fa0ffc2dd524d89ee1522925c6cf051949262e886cf0f75491e178826907660e6a922c3b502de4882921c5d10f7149060bb81c6a47f073c0c981f2a47b19cc211485b921a216a46cc80511b218ba91dd2370fa548e60cb81c4a46f249c436c90110d921a64908868a46b053c0165233839e07d2918c4f90a65244e48a89129097248442548519252235c428491f9242247a917c37f06b148b61d583e4a457073406b92298772079240bc817108d489e9138c53015e2b6a913c0ad01662c5a912c6430c660ef42f2922103c61f240b7878083c707340b881e2a447190c31d81cf03e606540c987a0a44307340f1521f891e12c290ec6c3072a16ea90dc4930991) (ReplayFast.packedGroup 6 0x51460338611289f19fc3a0944d885a512e97984f0a89318445835447944601c490e81b1287d511682084632085510e870846321c551063a08733225950fe88290db049243aaa1ec49d259550ee2268443221d50e63378420a86f1d0439d912aa86b16a42d884caa86712540165431a8521ad2a17d0ef04be445aa16c25f21e150ae05d802ca85320041f654279246244c44754258bfa48caa0cc5d903c1489609381331fad311e9129115089a447a511c071012e06cc08b81ab028e50641059295243a1334485869b046e4e5c1568719031a50949b08a2320824454878912700ce1a2421688a1105a03c404c802d0c6e1ac412f911e944718446848a231a1a00b405e8c4705c643bc29e90faa84b4fd41fc802d017e1254210841f099619cc2d48532a83350642668363282e0fb4a11c74b0d69508698288a1116213c4a0fc7270d69506ea0d941da1c20914878541b889643bc12290dea833243ca0bd3cb049a097c86c5415a59217e4a0353cba1e60914871539b8d3608da9b0d361222a110c886536188ae112c885535b849a43829a2d0ef0e82445a961c5d312094a5e2fc8784a4af181c1ef9232a4970c0c8974835906a003a924c60724654896231844b222d4876350843e9243242c5984915824e04f481c490f8d2610fa485d2c90bf24e6a294c46f0a51061e03581868477073c11d4909874e4d12483c20b252d24063d7921c91f71ebc91248df874e492a46ec72d2795235e1f9935a91ab1e9496148d38bc6495a3dec7a50f79085e102821683b307240ec440787e2101a204c3f10811103e1f8840e83db072c0f6422d840e08b2217c3f3085d1f3e3d387ce8fab1e9c3ea47d18f4e1f42447c7a524911ee63d287b88f771e943dd47d38f4e1f4a446c45d26c121264478848910f235c4434831911a20c2410c88d1041203e46a880e914b235445248ab920222aa439c90b10e5221648a8884901b245440648cd9242233243cc92110f1234647d890890af23ec42b48b1920e22c242ac90710a9209648788248c5f237c31748cf91ba18ba2cec8d10b392336466859c910f234c2ce4885919e16721bdc88506f5220e443837a901b220c1bd400f901a003a405c80b001d203e407800ea827190c37c53af839a4eba9ccc06727314d2e2bf934aa69f01fc9a7435f87f60d7a1a9c45306a54bde10592f6a5fb0ffc97e530580da4c123e3c7a90f8d20261fc8808a8230f3c92c52bf8f564afa950c3f925414ad61fc92b4a55f01e49575229839a48a20acc1d102b11d963d6876484e7083413947dd8f561f723f0c7ab0fc11f8e3d587e2846f082c11b4235841608d20efc1cd03bd07860e681e083cf07340f342278412089a112c209044908861048220844708241114233841608ca20fc3f9083d10961fc84248d871ebc36147c58f521f123e1c7a90f8510fe1fd843e85f7083c17d450587fe141210fc209043d07c60e781f083df073c0f747c98f521f22921c3a9248510861fc8420883b0fe420e529580fa4a5295bc605256d4f3e34e93cea6fb01f49be40e38f56038a942c08125094a7e1fc929ea81f075c556540d805a18fc11b540b831600b2a04c82911210aae24a85ba854b0a941c082aaa80f168c267452980920fec3398569084214a428f84d0a80b1c643a7540382b6070aa00c7290d4d4ffe14f839aa6c300fc9b053fd804603629fdc105028d4fe623983fb0ab20d7a9fbc6bd0ded4fd62cf939b8b46132a923c66f273522261ea9246908f211c1bd88d7111108e6039820b25ee1a6c16182c704714fce039938890bb223442e53f183d6026c077423984724fbe1a0839aa7db075c05b53eb891a12da9eec69727b94fa635e921aa7cf228441680f2a52b082c1aa92948477082c11d81eea7cb16c42b553e38bfe15929f0c20b06961a7c11a53df8c0e4f5e24684c8a713082c9c448b5922a22d29b0c3f10caa4d82295c3f327ad14862958520a7a719b49e9440d87e210329eec7d70f354f6e33f842ca7ab082c9ea53d9821600b29ebc53f085d49de105834b24ed4f561a49276a7131a7c9c453d38f7e1bda95bc723256d20f603f883ca7a313142dd53cf87f601fc2af843ea79b176c299490d8d261aca477c90f11dd134624685ba899b13342d584d09053243441448f9920e23e29e5c2830cb612849d1537b8cd24dea9e4c5fb0c414f1e0f580f2801b00340c2537b8a4a4dea440c92111020dea9e2c3d30fee0faa9e1c5f90c354f063ac879a907f223441f53bf8cca1af43a386faa77b0cb40c246278c4e10b2215c3f308554d8e9b18184913b227448688c30af14eee10592768a73341c29ac5350b4214e29dcc3ad05414ede333874b25c14ed601e814d0a1e075c0b0442387f2108a9d9c42d01e24ec641688a0a75f177c0f0538d8d221aba387c5b10b561582138c6af0c9a09c438782d09127224c487806d27194eb60f58ac6a7570f341ab837f07c94ea634a939188f64e4241cc90d10714e6e1fc804f2735149e18e85270f014e9e24684cea74b224c287890f118a15f29d1c6bb0da94e863b0839aa73f05340c4483d8d260fec238883ca73b18fc320802c86870d0c1cd539b895a1082255c4ab094e16ea958c3fb0d2211c495853998d0a10b21a9c06126f10d461a883530735236e48788db0c5d4e5e1058238a72b206c04353938d26)) (q (ReplayFast.packedGroup 6 0x3f9e854909d1fbb092484f4fd78086025a623d487208120be38c86b481df03bc9b081b9037a20bca1d84cd0d1e50d49fa93550a6e164c35a85f90e9618825fdc74b0d5920be03a890f243a20bc22c93cb220903be0778bfb290250da5fdc075121e4874a229043206e06f4126903a956f01cc04b48578d224f02077c0ef10ae06e40db8ab6957701cc34a823a956f311ca3e93a92835215e42b80ef2901215e42b80ef144651dc09381eb037a515c9ae8327144651b455d808900e62adca35844d2496420a55dc0b700862aec20f87850bf2164a55dca2328da13340de83f9016e010c2c68abb084218c49a28bfb0e3208dc0c24bfb982613545ff4abb899a288ca369435016e010c56380bf030a2686105869b272e00b447ec2f702b1215e07780b70086311c33484230842176c26694350d1e4d5429940ef816e491c0218a2300ea0d7c487921d28b210fca3686790c62108425384cf0bf203bc41fc1b7030903be07781ff837a0616a0b943e81df4204a339443029a07ac077911f226218442a08c0881df018c2319121224e448c39a86bb066e0ad43858185107e23f205bca2317f63fac0dc81bd244a07fc07780b71fae40f4818849d03ae4fd40f09299170d02de5118bfb1fd606e40de922503fe03bc0dc9225016e07aca3681471575208e2898cfa816f3f7485290a3292e026c01e849d00ce02dc411882725b6225458140ef80ea0d7c487921d28da03bc0c0d03b2086093481b40ef86ba4d6c031882f28e22fcc5f2818101de3f9c7f940ef87e2026c01e80ef13425262417d47521b907fe91281ff28aa51fca2f41ffa6ea514c031945d08863fb483e809b0072075c0f580ef105620bc4128857016e13540ff545d80c6442c7f7949d007a127404d81eb016e208c41480eea8a7429422190a2a6eb01d4487921d28ba514c04d820700ca4dd4a3a83f108b200f4841946f029a03bca4cc82d101551d6887824d21fd4dd6854845921453fae5fd8a2326c23fac7eb903d20664104a43903f00d614fc9ba904326c252b29bac03d0cfe50f49ba842ea81316ac30e4feb9fd62fec9b0949a9fd748947f58bfb26c252629dac06322163fbc83f90df07e200f404d814d276a081c41a53f18a7e150488e5281916222527f5cbfb26c2288c03a835f243a51649404fe79fd609347f3535ba1524284126909ca5034894a0a946d250206dc1ae943f27e2511c9ad53f1a14e42c484e861106663352940d28100c6511c886911f1fe24fc401e94092879511e0f5861117e94a067ee90a7215241cca4b90a30136223401c849d250202da9b0d36100ea243ca23910d08b2447a5fdc04928ea2fec7eb94a9037206f49ae90312076412419381d706062db49d781e10bc6107aa54ca2317f651d482094a9208652b68208a23206651fc81f853f295718444858d08a95340cca4394a7a07e01ac29f867f294b10bc45188c9294718442bd5487a0660d7c82585411a152feea3a804914462fec3348423294606e42c693af244a51b4a4354a397f651d4a4dd22528fe5266511890b29312feea3a8a2317f6526c02481b927ea0784a3694a30b1a17e43c2841ea9474894a43c1471546521c58354a18842107c3398532a9372fec485949aa93f17f40f8549d9fde075c83f549ba44a51d45119499828e5252a4bcfdd03ae41ca9f8cff127e2429aa4acb072922524ea368abaa92307ac30890a6a91b4284880948d2205523e84e90df21c25236308853f1a11522e33793eaa913184488a548783f22aeaa41c52d24792feea3a8049144601d41af921d28b210fc3188421091a133c3028607290606e40de935d064e0d74a388be517f62fcca39878922115216685818319b1520e511947500ea0d7c90e9459087e18c40248421091a108c26786070bf24894a41814715762c1c0db93af03f22a8aa41c1c306ba50fc0bb947128e551fe03a890ea8eb51fc03a9475290313343479390a8ff51d448780490cd2108c21085db099a1a3c356874727d551f6880844b220551d6511947d00ea01cca3a9436a8fb01240a38096a8f7124405354799c92392c2dd5477a15211348525475988e06f4a2b81b928d60fcc226806721523fcc8719083066205340f5809b0072081c0c2832b001d51ce5f5836517c551c6a319465049a51be0f590a8a8db181c0f8546ba22e515ca34c24d21bd519e8538463215142068418463210151960f5909ca8c707ac8504b05893a102a581c6270815288ea318071160a243c511804500860124581546380e22c144878a23009206cc9b05461a1be440412290eea8bf40fc221903ca85f50bc8805449a22e437c12490ee960b51245118049008651840228b038366023c9128b0527ea50d448581e10a622c1c5518b030ade3fc40eb9080a89301c4a2c921d1446012402194610366023ca2f9415244a5122a30c071288e50ec90e945f836206cc881935ba6b6447aa1dd43b222e1164885545d9fe611647f6544788c6115c8874a23944601c4a23890f012e06cc08b81b11216440c88086110896342429e9109252a508486d54478366511aa2dd44b2609516634c843ea8af44142269100a86f410c226903ea68b515c9a28741286e110c923910ea8af43bc22690f2a8ab410c22c903ca8a7438c22c90dca88f288c0389447188e025c08b81b12076440c882910121d6) (q (ReplayFast.packedGroup 6 0x42ac16888c709361c64458912b09e21f043a191328f8339447298073041606ac1a7818d21060e6c016850f007e1f0405390ab053e125c37e44c3830e04a435184c3016e02542b6948900ca2c9ca1793f303624fc4852450980c64f1a261c06500e61a8405b846f07f6061c3a0856d0252082c04a8093277608dc0fa88370c223f7438187230e32130c5948b2f158a2cec31192c90b16072c2f987a707961f9c2de85d5163e1f4c58a8509124612644424fdd87aa07d4094941505a22b0c137825f005a06341b59462906f07d43a0856d025218447ee8719158a097c41b81b121fd3f761ea81f5282a0b44561826f106e063401642018402445c23e9114840311cc23a911e830f061c87780b708e643c20c3c0b700ca1104877847508de4eec19681870356427c0318200995b19ec39784f1115a22c447b88e50e1618a43534c479576127492548c589322332446c88d107f49a43534065922a019481b80b7118a410481c847d107d2b061e983ea95470f441f548c5816e110403290372072231481f8aa30c22516a551c7410e761ccc821904501e6411a462d03908ea20fe1249042906f07ac8514627807e102c20684970a264f4c87c457b87a249220c3d0ed21e6428483c40f38d1e19943a386ae80cb049c05b809500ca03cc0c381850362311c84e418788fa11ec87090dd0c222b02079c06500ce049c05b809508824c1445088a3105a22c419588c901e606f40d881b7030e11ec2bd90f1214e0abc9e3457b888241f4623857a830f06dc0d881bd0d1a109c05b84411fba2a8c0c340f3816e061423e80f321e2091488140f3816e1104032818508f620dc23e9305114220b40338127107e0abc12280f328c618440d5862720f520fe21380b7012a11043088b270c4e14fc83c81ab213d20de876824521fd019605b883700ca11f423981bd285d20de22090df221a11d4237861121c643745f9883f20ed019605b8093012a1104103806526c606c40db8cad08ea11eca449115214a41fc88593b5029a143c01f83f1106e42ac2be81d5092e231406d8099100d32b67ee9449195a41229bac249223d4d8e0c2847528c14d862f18bf0964f242c593507da14641f429f814d26ad4d6ea36890b15854b2e24d92caa68b18542785281a596492e94084eca21b437c23990e097cb44342398be4a21b4454237910c830f42a4a3790830a7e05340c345798a1e15e2855c57d24da1022560c06708820254313907703564274a32853f28da2b02313c03f0a1e15f446288c324f24b6c313840c9a1300fc093809b093a4fb22bdc61109d615ec278849b1a121c9c85586912213199435750b389b62cda857c5d50c3508060f58127040220a441c93629fd74de429e8feaa15b4fd49e14aa3816e02540d881b7154541ce32986a69547049c2208c470ada429483993050c22228445188b1119213c42bd857d0e5e1cf46848511215a42cc55190aea163194439a86a690a719bc21242018c22214c10050a18c222fca656c0b7012a06c40db90a1195a42a2850c127088218446238bf320e520de41b857ca09302dc23780950362428c656c127188f07aca368ac697e74e944464bef8ba614c25f2c47922152f6e30884f096db18249194b078baa12c255dc03d28792a8e3ac93dc91d743c42a090fa906320c44754a2380920d1e334842083ff16ac31041818d021a3488b40ef8d221aca05bca2301de0d1c0dc81bd016e40c481d8181011207fc5fb882f20861a549aa8237272e0c9c82483d506062f6ca1883e5195a0ebc0fc8b6c905f40ec12f903883ff40ec81c8245206d06060778915161502de1a381bd0372060407780b70086288c0ff8aa3022e022455d882f00ce42c458390db28c62fcc8754b0783d61334a36868f26aa0c9c5ed836527562f9255dd0a520fe44040f594610d2a2aec9aa832722360c0c5ed4aa3956e2c1c0de90b083ff06f40dc804303fe01cc5518c4703d62fba5fbc1ef07ae0f6c1194bef899a50d4a36869b134a08dc4d08719017e12545fb8bef0996136c2fc8bf4988f4284854825f213d2a8e5518b07824e07aca494aa3a152427c09393f50e82524c5848aa328522c1a551c1f915462fc61d79220868f06041a3903f144640cc820853f01de52aa1afc03f25c50d1e623818101de288c1af8089068e20be34a8237105e13321a3ca2301de06041af8117188e492c0db834700ce2fc488490e121e207ac5f9d305055e4f9a5f8d0a7213a1844a104347a14a41fc5f981eb0d224d549c886b30a6a446c88586350a261e845f8834703dd492e925941d2205492e8589109921651b4a2350b1a1424274122909e988f06040778a23188e40cc82194a720813426853853d21612fce852911529124fc40f58d09293e2fca623cc47144603bc0c080732212133434d922586d64e5a884c4cd121651b434d948d046e1c648849447285a447a884d0a72152427c30887411a19311e0c080ef1446311c8199043206e410481f868100da14fca524feb914623242bd4c47830203bc511890b28da523c62394471fbb3fac88f4c479fba42a21afc90b024e52520c0c0ef144601d41af890f243a311c0de946d03020d74a388be5282e4284884833721b54206267848d1fcf028406d4c47944603bc623807528b24874487941528da3f9ca238ff3a23e43847f5c24921e1) (ReplayFast.packedGroup 6 0x1a9c8da874111ca22c4593489f849245b241dc35f23f601d40078fd720550d7e05a920721ae239c83740b5801e40ac02190d7240e46d40378097088220ec8b68069126247ec29f868d085e227c452927911d209148e881b7213208f405a9137241e0fbc23d921706be47b2498d1b508ea0924907483b80de003c8158043012e027490391b5041614ac90a883b23f60fec23784750d424eec01691ed241e1d3c11b83d505ee1cc41ad81b72132056409e850f09fa2c7a41dc06f0a564854007902b0086025c220809d21ae481c7988f2d00d614fc342842f113e229493c88e9016a483c23d88350d2a47b489b82370cc6010420582c1092e037498a83b9054500e63478bfa801f481c007906f007220ea444c047054920ee03780a9236a025c024804723da44dc152827d08ae04c45674039801e41bc03780a9236a00e441d91fb08de11d48f6920f096a1d0424e8b150e9e0924295916c9077481c86b800f20de00e4220842700d614fc2b3883b241e19fc05a936b085d20ee054847b23da12d424e8b10816b01bc8da825f049209548e8916d226e14ac1f79215242e1cc48394039826246d2007c00f01ca51b2007c0b521ae481c049808d107642640a68039001d20ee8da8f311e5a06dc8e8825104be091489b87cfa41e20d48b6400f811a46d408d809b00c602a43e7909903d6075c49889331536003ca0c93af06562b0c55f856f26ad20d634a866b272e08dc112888904451f3e03191b5036e47440f589311266097c1228807241e45b441d8695277a4e5a0b0c677044902d607280a9016a426402281b723a251b41f687e702c20cbe1d683e505030e241534161a36a046c86b81eb106a44dc0728f2b1e5e05841408277065e48b410f432f877e0f3c1e683d3156a2ae456582b3065e4c7c3e7483582360394054821104fa0a940b0d46d156502d68da811b0136435c03180a9029a00e4a0181d702c244dc152820504fa24dc05a880b904e202a0b0d0d7029a481c02383ef012e485c03a851123f6159c0b083f30a7e252441a4bdb8cee088a593c12717b5223632a888c9607011c10f49218bfe4e9a47cc475012d239e308812703d605fc2b6842726b5234630381f2918f05bc1da85e3244112ee40183e10fc912d625a85a3097520de3508105046d20c6376874e905f4a64246859f09911afe164869b252514ae164939a816f140c3b0815880cb2454032409980d614aa032c0b701320194820847d037a20bc82140658132019481980b7012a1afc81f856d0c2214fc593418786d60f92032c099016e025435f903f00ca06cc94a9041030e412a35fc06500e61a8405b8237055a025404c846f207a11d482184732082110430886bf206620dc38c90390e822ca42a0825f1062412a41bd0410c2232b48234831a71240ea35fd04103562fcc8184297852e1afc27847c1807a1274314478d851e2194441462989da22bc456927925b62c0a313c7410e5e43da296c2f10641142634f8236869f1a9c3c688d111cd08ee2d485b1099d03b60ac802c8133049c032809927e60d3c076806700e602dc220823b08fa1a549be9127046e429c15685088477019404c93f3069e03b40338073016e110411d84790a5a189c34d92f7272e0ab41a48629289e44c428490a88c53019c87d909f0a1314249d888d68c4f019c3148627288219fca264629a1e643b487b867f0caa1cbc9b693988a5b02dc23c809901da019c2138065088218542969133222643f433f86550e824db4216452d8c16133497b87230e32200c3d483e304720d562d785b9099508ee0338427088211fc88f867f085a228496d88b111c242c4890866f047644a439e9344847719fc033842d25b623848589121114223e445890f10e821a9c27686290ca6125c89287bf0476448c35e87490ded08ee159870a8133049c07680b706aa11f404c8095084e248204cc06506aa0d3c05b847d01da110404a80730d2a4e5c11b82ad00ce082c11d88a1105a142407890a70132026c7f88043031a255c016423b8d2a019c2168689224e4a5411d9491158d0d5629683548c4f44b4a20944b27310d561a7911f01da019c0328073016e1104313842d0cf21a249cb913106aa51bc11d8095158d189e450882d084e019403984cd0d3608dc1568509036642a2296c34f01da019c21380b7088219fc216889f25b649e447090b10a5a100432a847f0d4e1c9c3a0872f0e7a43d487e90f70d7a189c0dc90788a5b1f0423c852c8f8343fc12f90ec8a5b50b488144c38a5a10921a7c127016e03b4213856d0c22025449042018c761bda0c3c53d0c222c9a076c0b7069e2f94100818709861d0432a812900ca01cc22087c127e6447433e86a711c220a441c84cd0d364bdc9cb82ad065a0d24852806303d6003600680ec8f831a8ca1744f1813e09ca261c065016e1a8423987410caa04a4039844104be440c9ea93f3214e08dc89382ad0cfa142441886a6869f01942618187016e184427891170d2a01cc9cb823707aa11ec8858129012a01cc220834f214a08ec9d6434f9c9639240d5834f20fe143c01f857d2156231c24b849d093621547f791190406075406f829727fd13c603280730d4208dc9dd80b708ea11bc88783fb012602540fa8129088213c4a378ac689e30f54039820b03560634841802d0a1e00fc24a826f0afa)))) (q (q (ReplayFast.packedGroup 6 0xbac1158883249321b415c51378f4e1e241759136a46b0ec489850ff87b643fa90bc75b0f014856175887787461da40af830b10ee21cc40b891703b21ef405486c5054d483e3c48d5ca40f498418551fb86520e3c15151ed87a61fe41f551d18da62eea8dad25b0f713bc63e68ef09253221c494516d916e145289bd31f0fa944c61e783eaa25b0f3c16851278bb22fc2891c7890fa144762d4852ea2270bac44050dd8bee4372886c39f0b8e02cc881c15f03b143fe0809424a1bb15fc30f48bf917e24a286bc6750441419683281eb219d42ae06581e4a1530a8413686f6a14f014ca1c50a58cda1df4851c6430ded4286028821ea13b0f2c0f687d102fe1e1c1ad50998cd60882841c5d924e541f62ec81e4a0f70f341b583e8a0ef4bc42175073808e088a837c47528fd3f3e025817d039a07742dd4f2b80ee48d244fc15105f51afe03c86be8473137c7954035809a052a006c035047214ac006916c8a5701e4295400d801a227c7e75049910221bc18550478c861e02822c88110be0a32821c03308be20ea819c04d04453cae449840a956719dc8194035a36a00d48b6800d048e3f3a161c0511e5500d6559920f006a00347e791b504720b0c33592e0a0830044112503f87363cc63ae82fa9e5b012c9c04b2980fa4aca18fc0510cea0c7c1124833961210c4594481b917a15121a0c04f083d0b1e33b80550849058e1e6922c806b1c9c0068fcf20de46d481f920f2082474401a81630587094c89b41639e623cb411c869b272e0d0411b82c705860e6c3358317075a088201ad04123a24df486b8035001a3f3c090805b002202048fd844f04a644dc3358f2b044a021c84c82fd0636206c40e814d242e20cc458816309da141c2898497084a47b2820c00d04ba3f3a81fc00d04c23f3a81ec27307351b063608272a077190c3198780a06f156c235921ca067015421145558aaa153c2dd50318a4a2022815c05329053f7625f93d09faf05940164f2f9162207201ac00d1f9e00bc01a8033226e4264795c66b1c970c641124cad8cce1ab2624c66308152c163318b04891f123c36142f185e20d6a622c14f03e52fee334890d88ee1aca41ac69308da4d5211cd215001a3f3c11c8ab3241e24345fd902b009a20d25fdcab3241e00bc0068fcf236a091c12e8253025a45b48e8913726fa015486b91ed00ba021c40e88b1001a3f3c0968733093a13b25f2c69308e21aca567c7270d5d2ae634a86b2921b24348fd800d1f9e4e4c22d91ec956700347e7826123692a6e3508236816b1a140308031025e02d4216490d801a113c7e74239801a3f3c11c8835a26e094c8da4239801a3f3c41a91d1047245b444fc247236920d60068fcf04ba46d211cd215236a00347e78f311e5a04ec130920f0cd620d41128059010201e418c91fb20de42642278033273202d69788086801b003405a81bd23a102d68da80b5048a45b205ad1b5047202d23e7c8b70b3914a633a8224847346d47988f2d0f9e094489b40638d2a4d52007c59f0ac90036031890d241e14a40078075001a44dc0239207236a1d0454d82250cee19d48f692170472227c28681b70a6a341254dd1b5001e243454d920e913f1d3c34c889e9537097c12491d122da0da49dd489fa41e46d4a028237113d2436007800d226e19ac23a890c9263033c25a4529801e003489b8047240e3cc479684411262483c335947f044a17fc22b91ed253e108c29485db02ee48c2498c463240d0d7e0c78158801f0d7c90391fb1262483c228800f022e46d409f945120dd0d7e1af800d226e011c8158ab3044a0ecc54d4ab3a40e47ec498920f08a219fc0069137236a19dc33a91ed242e08e401e92e311224b6c04c81b121ad2a6e1af9253054e24c4907800d226e011c8da889f07120e3c0398233046e0da41ad863f031a4c32498d1fb240e112c7968f31001a44dc3e7916d0cd6018c8fd800f022e481c8da861128b61c9c39986b10d1e48523e7c04700e620d229cc66b04450d7e03191fb001a44dc0239207236a087c11186770cd619d48f69217088a143411c83190a71018e04a800e801b46d4006806308f609549074063a40e003c031800d027e084415291b5205609f43e7893106bd1f3e024846f098e2a6c3348a230f9e108a54dd1b5242a1ccc907874f08c63122031d1b500c60d7e1af90d6929313e49974063a0de0034024800f022e481c0bf80630c22252454d920f0cd2288c21185db1566112c8fd947f09f24f8a559c17f28da4b24a234a9b84aa46d24a4d1b5088211bc23d91fb289e483a498c17f240e47ec2b3853f089631123e7c5db27d500363e790d7240e47b48da823d22da01cc12a920f0d2a4e5c1968237055a09448e880410cc608440078457001a41bc09f902b054a12d413e849d012a3102006d20708ae003c08b81eb001a224441d81b72131003603188291072003247cc5d30a62239e2d4861c8f9f0d7c8da400f8f9e003a41dc50f08191f3e03891b51e623cb41af9137008e06c48e8825f048a1f3a1afc255047a0944907916d26fa474211cd1d1016b097c907400f801e40ac021835f23f601d405a88f9241d02d61af91fb001e40ac05a86810cf645b490a8043236a3cc4796825f04aa4eec8e8913704720da414c821e816b0d7c8fd80b520de481c8da883b088211bc8f686550e82) (q (ReplayFast.packedGroup 6 0xaf45868b79875e061a586cbf900b24ffa578c045012d0c2e1d887ff20f50af65fc83cb10ee01646258b0d15e207dc1728b79075e078c2ec90832442334c054815b02de328c1cf830b19b61ffca6586c5288a0f3c63a82670e0a039ca4682bd298f21a442f54458ffe0fa49f3c1bb0c450c2e1cf86cf0fd217243b487bb122e2464439886511be52341bc8c7506160f3c1b183e4961b2fe402c8b0d27ce21dc5fc805918961b3ca2294c7171a0ebc84192210152056c0b79477195d51162ec93fe961b01645fc94cd0bae51140fb8b0ca99b21dc5fc80590e4e345c3ff8b0b03ee2e34a6583b10f8a19b40e681e3244205bc1d88a290f0217e4246875aa88b1764a2254cb876249eaa64c3b10ffe0faaa63c2e5161553162fb85870aca168430e54af8bea0f2c3c494aea9870eac1b683e8a98301e411954bf84ce08ac15c54bda7761332a4bd3cf243a0d6228cc519122d521e38293c7879617d43e953ad90e60c22932c3d30fe60fa290ac36b2615411e171926480b32fe402c93d32922411a8f5c3d32429411e68784db19fd411624a80a69f9b05bc0ef48678ba21b3c3f494970f7501665fc887700b252cc6258b8d1a2e219c0598cff0baa4f2468c83cb0bea1fa44478911123e1f4c38187051f99219e36783a510ce33fc2ea93c91a320f2c2fa87e9111e244448c891f10ca1f4ca4687031f9b32042fc8105274d219e4338caf04064eb2433c6cf0ba21e941d281cb07560db442a8c81078e099c16c948d208a219c43282e9102e24640ec948702b64f1a42ac3cf2459080e1d2910d0ed2212448e948680b3182c08b872703aa0ebc0f194910bb2420c10192210176031442a816502de202440e8cff1452312c36886fd00b128a63ff87c524f6101633690470df5016608b8a2d1452341c67f8701195e345c016876900b202248f58fcd080a021aa5dc7ff24f5155e31e8556a97317343dd475f8ebe1412a5bc5d9279152d63b0889ea967175c3ff8904a9634c743ea54af83061f5442881eca95b4d5c68a53c98ff24f22a55c2eb263d52a6440885f051151de1cf82eb06ca084c18394770521529e87e91b7294b19c411050758ed241d2a4fc26705aa507611588829a371e9c3d28d1a91070f0c0e5837b110621f4436941c85ff0bfc0ec549da4c20c22a4dc5d9120943762e990dca9330ebc1f4549784ce244448c886910ca205415c828904861d12a3ac6cf074e223c0569474a92b0884a49c6750ce21f22a48c0cd24e9523e1489477061d523613382d90519522617582130611521e36985cd0f79520e1de927aa903173446a547f891a12c2a3ec3bd03c551de4398862a8eb4d0c14852078ed2481aa38c719020a133a3fdc7fb1209146645b8518a8a31254a28546f845e4cda407c80f119d51ae37386db0c99519e047814a830f0f340c35465820a0b2aa31c3a30ed21ee243bc87717f151861dc80cb03be05940b68089261a506aa2fc5d50c39514e0639452a8bb09a4a2dc1050e460f7416854578fce188aa2ac7050fa5514e05e802ca8a303e4053544f8b5612daa26c15b061d512646688b709321452a23c66f084551162eb8b8ea453033c0a54fd78bb248a4910804b01823f5aa21c2eb240f0e8c90387b8909f21f4427543f8ce61082a1ec69b046941d60af9074a86f01e4168542f923e1f4aa16c4fd02b150861209144a8071fec3114877875a500c43b83d323da0f941f5922d06d61f9c3f98cd91a1e50849e9941b8196506aa10c265195e0f0c1758d1703961e942e183a3110224443dc876927a6078c683541d867207ac15b541b83be0a9c150816d2809505e15094058ce20892a01d3cb27ba21da9ffcb8d27cf07dc58553dd875a47b243bc8771a314d8e1e983ad242b1fcc1f54b8b82de0c9243bc877242a0eb49b1887717161c9c3e583ed27ba200a9b7c69726dd4f2e90a8b0aa6c721dc90a887727ce4d8c1b6836b075a0fac1c493caa7e30eb489853e7875a4f729f1c4f90ac52e2e43b83ad242a2e2c83d83eb07da0e241b693cb27bb2c2c9e985e521554f2e9e58d1686774c7419d53cba7961fac68753cba7964f4a5c5c877242a2e2c9b1c877075a4d8c9e98b0b0196077c0db814a97171ff45848d0d03f22e2c9e8c0cb24cd4d8e3f38d1726c64f449e9cd0f03f22e329e8c3ad07ca0f341c493cb83c6343c66c8b0b195e341c2e180cb05d60e8c3b481df05421ee40ad8211122e21cc1865363875a343c58581f9171a05bc9b153c78ece0c929e0c22b06754d8e06581dea42b07ec6874877a6c621dc9de83ad20f60fac1f6838906da188c1b1858d171a336468b8caf1a0e174490a53bd8bae24129dac5f70b0e187a43bd36310ed4ec6a0484b6a737161c964539982b60c9243bc8010ffe1f9c2fa83cb075a34545c68d1703ee0ea42e88b0b10ee0f94a08838919021c149cd48778ffe345c2e888011a2a1f9c1d6836306d60db466c8caf05d64e64640826910ee4eb668393a58ba61634964539b8fa6248c48987bb0d8a1b3415380cf19fd4e662fa83cb0e0a0b7411587d3124a249c43e886d27030ce40f582bea6db01e40165363a6c6200484180cb24562c2c68a84df19fd4dae21e81990acd3f3e2828fcea6c717641d6922126b70fb40dd93c2a6af176497b53458dda033c15352f790022412978c5fd247d4b8e9a18288a567) (ReplayFast.packedGroup 6 0x19ac4084901848e14ac6df412d8b72169c25b812d050602141c18395054e127c47bc14b15a123d62508c52906b538c62948118c8609c2385c3910b6a4e24408421793ae005c00c8383072a0a9c2dc85af0716169c1c885b512023094166821704a6098412e88f30e16396478b88351d9123ce1c885b51b76375c6e388358cd61a549c488348e17169c2dc89d70b5e16d4480839507163094166821704a6098412e870b09720b441c182a7025a538c141810515a123b64798899081520d63268811a9ba1d92385c01700320e442da80551b76394472186950cd24e24326876526aa20d422080b51c91085e1ca838b184a0b342d385af0b7216d448089d7002e00641c882170e161004741825504a2367c6c786950cd24e243268765106a1322385c2171aee0a0c1c18395054e0e2c61282d10b72169c25c8d9309420414a778ad0842f0e541c58c2505a204144eb804729be169c2dc804909720e0c1ca82a7071630941668e1b039a16bc2da82171d06372412a82511db63adc9f9937d037a3bb47148ed70aca15045aa8c4d015e2b5210bc395071630944eb804729be169c2dc80490972011416682ad005e0e0c15382171b76128409a8ad0842f1cb412894e30cb61aec0e68b510daa23b447988f511ee2264408870b081e085c33c868302be4e5c706834b1c39386e2dc81cd0b4e377c6d382830092011425c8ee31c361284a7a54ef826a35da741ce8300aa01246c14e839b26011c7224c25a9de30947418d8329d2098411b86951ca13a0e61294ef29d2094c12a82370d2a367a71bc05d273d3096a778c251b76095411e8dd729e636fa612c5a70b72275c02484b907060e5415394ef1d06537c024872d29ee39142508c2518a20ac4a788e36a9ef012412a823d29ee128476d94f31ce153de61282db011e2b42741ce5904aa08f474154ef93ae0e0c1ca82a70b7207440e685a703a64a9402884b929de3b8c6ef8e1b09420a0ca7ac1d716a13a0e7418f1729e71a5411b54ef8b4e16e40e981d1254a12e44eb8047005e0e0c1ca82a729de35dc1238dbf046e1a541308dd6a9df1cb414194ef0942196c46e8c2518a223cc1588899081653c422d8d86a9e308dc34a874ea9df364c1238e71046e1a541308edaa9c315641ad540d84165032a6fd4e129be376aa70c27d050639524ebc383072a0a9c2dc85a729c23a846e194ef096e38f414289d6a9df0e0c1ca82a729c953b62d794eb87f6132aa72c1d103a653aaa70d4e507060e5415394e10b72169c25b94ed1b7e08f41248dbb0a72375aa76c28313af127c4eb480588822012a75c223041218dc01649d783a2074c4eb89d9005953a6a74823d04a6361aa74ce37048e360aa73d4e704aa092471b54e79ca208f473d54e587060e5415394e103a2074c73f94e5005a082411e8e54a9cb0e0c1ca82a71bb616e42d383f909723b7ca7394e51ca9539e31b8222a9c316e40e885a703a6082c01683f90c6e12e4a708ddb29ce088c72a54e787f23b7ca72c27d093a2762a70c5a70b720fe425c94e10b4e16e41fc84b904fe2764a71c49f09363722a70c63729c20a0c24f89d8a9c3088c6dd54df84fe36ea44ec53d113a4de2a6ec31b04411b962ba8b0a8db31b64372864ca9b70ffc1fd8562a9b319bc336852ea9af083410582ca834b499c0258708833f067c0d2802ca9ab17b43d381c90b8a2212a69c26f05a11dde1fc83fd09611dc63b887770c99069e1eb8603034e07caa68c63d0c621e02a67c3d7032607baa5dc603032a07c2815c603032a07ca0d1c3d7034607ba21bc48d052212c21b7c6a9086e11fa148c6732056108c06981e685170a441b7828aa95b160c68d53e58bfe4f94269549f8dfe1d3aa42c3bd0f89520e2f294828e13179438454459ede44ac12790e4861f498418747fb8bca1fea9ffc37906190b4e2ff843d09a50b3e1698389059d3f361da8fcca7a7041438c82d0a7970b54133828ca3db1ba4258507582fe03940f64d1b82e214c2669c5872641289e072814291ab06640e248778bb24912407c9250fa11fee0b787088fe3175c2fd87f10c411c261de92208e0f02a4a3b42158bae1fea074c0cd03c101665fc887700b203a410a83af07620eac68a88010e0e0dac6578d17171a188c2c68587037606d43808d07290a41d2383c87717f2016466980e8842b21dc5fc805901d208541b68cd285df0f4c3fc94c285db200431142bd8bae52ea10ac87717f2016410a80e923da061c5c68d15189634646578cd9074a200489887a706ca0baca4f8c80842b21dc5fc8059295a03a2075c5f70c3d03a615e93cb1896061c9e980e907da0d8c1b68d191a1e345c65787eb27fd03a668d818703961f9ca2283bf079e343c0fd81f91a322e345858a271456345c66c8c8129220e9c2e1826705aa08ac67f88d50da6244448c891f10d2220443293c7056e0bb41778289051a1c1c38480e901d600ec10a880ea99b1a7c11a5445830e0f949168363195e343c9ffc39f03f22e3468b8cd903c6170c17582131a0e518c3b4949ca7a74f1468a53cb989634549e987fd07da0db41d89131030e17949339221299602a40ad86c5195e320466c8cdb85aa51da484c26705ae2422669d4291a29328e0b28c758a02056215ec3af27a501665fc8059057a4f2a586c43d0f090af602c8bf9057a52dc9ff42bd9a32))) (q (ReplayFast.packedGroup 6 0x7440e98579254a119c22c8d928af300ec1308062869b00ec130834c8abf190c37f434d8af2369c01d8731069a364c2af8d768e7f16e42d784c88af300242bc8749069a364c6bb86a3007616e42d384b30e82127409a8cfd162a120c26381448af335dc1a68d93007636c439f855f9576127409a924a869b00ec0e881d3254a018e12a8d82807700ec74e834d1d1a018c1318d8a80c700ec74e834d1d1a018c10482591c79018e01d8e9d00c60d346e185790abe3a322bcc03b1d3a018c23182168abf15b40e881cd0b4e16d40e98093005a0fe431b8e9104b238f4112855f1c1214c40eb850f12ed157e1fd8e9507f23a442b685af03560c7c0bb8e2529b63aa429f850d14a50d36031803b1d3a370c0e881cd03a615e423188f51d5a0d34712855f11ee4fcc0db8e671c12075c4b6802d07f625e429f8e9492db08241218e3c91ef00ec74e80630af2118c0e780591b8623d4756834d0ada07440e98d8b03822434016863911ed24361fc83fb0909157e6e1803b1d3a018c2bc846311ea3ab41a6856d0b5e16d42b181cf086201621a6c1d1039e06c41a68d8b035200c4095853b0abe3a5433f806120ee021a47ac56d1d3a07442d785b503a6073c3c3890d12da06a42b083fb11e925b60d88d8b0692093c733490d8f0e15b474e81d10b5e16d40e98e250aca150448688f50ada0fe41fd8e911d2a1214035889d036e143c704490d83a2074c50f8a21005915e6031856d00763a742d785b512da399c9c48ead13ae38942b285790882114490e8e948af315040e785791b16024c02c4579921a07440e9825b1c7a4a940288e911c12410c936857893af15b40e885af0b6a073c1a481a927aa15824b6c243049e38f40238d8a80c7018c017803b1d3a370c4b689d71b1525b60318e9900763a740238e3d04b225b24ebc1d103a6096c1318e3d1d1a4a944808e9108c22aec097938e92db06f4746490d8caa195c74880551c792406030805f00ba3a5473393d51c4923de131825b1d1a392c71e406380763a740e881d300c623d60168209041623ce71e82431ccd018e6e185b90b4e0fe474884b3093a292201dcdc3001216e40e885a703a6018c01d802d07f20fec7488e95096612742218a1b11e63a6423e8d8b025e052c4a248f387f23a4432286650b4e16d42b688f30e9a1bdc3df8ea90a5e143451a48f38ada16bc2d38eb30c36183c51e403b80763a641c1839504120a843238063001219946e185b90b5e0e2c2d388f31d2212cc24e86fb0e9a1d1c7598ea50fc6293c3e68ead25621322479c2091c7a0e0c0e6839126f611dc70484230a463aa4194830503ae25b201dc063043a00243328383071623cc6c5803b1d2a11d4358874d07d500ee22588f31b16370c1048e3d0076018c47a889111ee2c1474848f7843a4e4247ac20b1cce01b434682091c7a07440e792db01324de42178e251d5a14ec0d4834d047e3a32479c2091c7a082c1208e66843b07440e9939c80c7018c748821d0012370c96c849d102219943578e990b5e169c3a68eb30c36226e3078d2c843b08746c580631d22370c00485b90b5e04bc22d889b08e23a5403088f30d1e1322479c665159e1f0244dc0090cca204435948358f9a3402408c5b90b5e1a3c34984c8843b0024031821d1d3211f47488665039e2f9474a870b88860162361c63b0dfd08767488047008a38241c183950542370c0e685a70b6a15b4287853125b2127422b86c3172233ec0568091161d018e004866500aa01240298e3d1b16018c704412d83a20e2c1c881cf035206d41ac40638b5e16d412b82411d1a399c9c4937d0d2a4e5c7568e25065a01744868e990aca15049cf832b11460d4c74a846d121d00261ca8383054e275c0968ea11b8600247488055009238f46c5806304b6090474e8e670cd211dc55c40638092362c0298e091d32015471e8285039a16bc2da825b04ae09040318e9d1d1a399c9c4937d0d2a3ab42b28e25272e15045aa8c5702be0da461940638092362c02a8e3d00a6169c2da84150a66096c1208e9d00c6399a004c12d1b863a844eb802f07060e5415385b9039a169c2da84010cb6128425c870b050a38f402380511b1638240048e990a62117c821850f11362e4441080ad010e2c3c030805f00b63a5473388371bd900260288e09008e362c200802f039a169c2da821d08b6102c44a889b104e208411086751d5214dc2898b91015a002210ec0471b160874408846108923a745f28e949023014470480471b1600bc20588951136209c410812b0013021c00493ec8e17169c2dc8401097204b46e18ea109420e0c1ca82a718a51b0e0e68b51008a075c7044271826a12745684217839e0162096c12d07060e5415389d7042e3b7c1388da3008e537c2d385b90972376c24e8c5284e304b41c18395054e275c00b801904e20984789427184a6395433585b9072a0e2c123825d1cfe3b1434a82370e161934361852b04e1085e02a80491caa046e1298da28173026c08d80b8825b0e0c1ca82a713ae04b410b82830b72169c40884b7093e04d447b4811842e0a0c0e68049008a2044707813103ae023c54e48118b4e16e402484b9050623d210bc5b90b4e35dc02480470972537c41a412d825a085c48082611bae1a3c6eb89d7002e00641c18395054e0e2c123825304ba36fc6dd88f3046e) (q (ReplayFast.packedGroup 6 0x3a7422a8e949537020454d4a4fa71215924bbd227155920ce419889b91361d1c01785b90b5e25dc2bc92cd106d25de2dc85af25a5226e3a3802f00f201bc2bc8837906e399c1308e7a906f091c1278e9c906716e42d784ce8af3362c1c183950af20a9c6bb8da3050616e42d384b7093e314a2bcc833005e15e46bd807b081120ce01785791af601e4413cd871b1609246cf4579805e209c6cb807f1b02362c0408d87055e0e2c0728395059615e2413c0e5106d15e60728119039e05040f58ab4823300bc2bc8dc3025604646c5806f1bd915e609b8131024a35dc0378db484e30164055c2710156111c22e8ef484e33b4476d84511dad02ae0558ef8842f18dc31c802c81571114783402f815620cc1058b051136209c017803b889a1164768402f904e226c419802f0d3608dc156803b04e204d438180ab04162c1411489771da2085c33f80670af125de0e981d11066082c4bb802d007600bc2958271026a16e42d380ab160a12cc24e8147128925de01d889b0e82002441980ab04162c1401780f304e204d46238976904f00ec44d8009106602ac1058b05005e03cc295827103a2074c1fd802d008e01144bb8abb112a209c12a8de91a1238024bbc047149d226e00488330b72169c055820b160a12cc01780f30a5600ec138839503a20e0c0e98edb093a0d541fd802d008e0a84728827d18a509c60178009113600ec419802f0a5602ac10585b903a216bc0e98271008e53ac016427184aa36ea017c0ab1066082c2dc81d10b5e074c017804712ed00be01d80ab10662c3c01785b90b4e082c58284b3072a0e0c1c582a10e7e2a6c1688b2d149e04141384a4f9db609547224977805a0d361fd84c8805f09d4017804729c900be1058b0512ee00bc22c8dd704fa3942017c20b160a25dc0e881d3069a293c1fd802d005e2cb409a827d093a3944a209280965b36ec12a8dd6961f16e40558833001216bc3328695161e13224bbc9771b912c463a686ae949f16e42d785a70b6a373c13e9478906720cc01d94e7149e002401d80ab1066539c40886650e7e2c3e23a86b2960b07440e983f9009200b2567c4431db5293e0048383072a20cc15080ab0cca20449df874725f64b624bbc27d1c8920de2dc8427260520ce0e981d1254a16e42d384b3041202ac023802d106600ec004883712ee36fa50cc09500b125de0e981d10412011c01683fb0b7216bc2648249113703cc6eb483783a607441048047005a08749528671106e39c402381cd0b4e16d444d83ef1dce089418c8e0f0a6e075c4bb82490a223b6c76b893788fa1aca44dc2451d6d20de09a849d0886251404a8a1a90670fec0558383039a0e2c6e78ed1093a25d40eb8e11036e0f92405c209008e00b21a6c4270e7d05163328747259d02ae01d834d028a02ac2048008842f3b8c10b8df0881316e42d783e781e6132210bc52b1ce1057634a86ae815716e40e881cd0b4e074c6eb8d9f1df200c409d844f07e6018410b83e704fa394410492a50966120c76d8b871432286c055802d00a238549ca9279100e057420443e79bae367c77c813b042e018422780310b7207440e685a703a6094c7288209254a12cc2418edb170e310450d802d00a2086470a8cab02be021c97a8408842f07440e9849d07ce3b6a0a2c34d007607440e982171b3e05141f3d2a50587094c728414580760d3410b81451e2e1ccc6cf813b1bae074c0e883fb0586082c016802f1db6116c24e83e7149e38b21f3d3d51479051601d834d042e367c09d8dd703a607441fd82c3041600b42dc81cd0b4e0f9c2598edb093a094c72880511c2a14ac0a281d715490f9e00486bd069a085c6eb81d303a20fec161820b005a1a8401d83950706169c33792a525fe0a84728820504fa0f9c37d86ff0e924ae479083fb0b5e169c1c885b50eca1dd420e846b1e0e186c3078c6287cf014c70a8d9f0276375c01781cd092e106c26381451bee2b4c54e893700b6026c05c815d1015085e00480f3001219940e981d107f60b0c105802d005e00ec2dc83950b5e0e2c2d385b5272612cc10b93d515362f949c482d10aca243c41b83e7027611042d785b50aca0e2c3f2889b1dc63b5c7768e290e6615044198b2d0e9a3bc244dc5af0b6a159444d8dd3093a2c5a44dc441071616bc3f2889b1bca3cd4719849d0e66293e02e84ed1e5e021a44dc441162e12746ef8db90e6615044198b2d0e9a1f346f343e78b5e16d42b285b90b4e12cc6bb8d931b0253bc6cd8dad093a150458842178012199416186a1042e1104527838307160f9a10bd3930076002410b8471159e2c143a68b0f0b72169c259825d0b4e16bc30d8eb71d9a3af424e889a961f09746e34b0585861a848848008959f16e42d393930966002401d8d771b4e364c399849d159e34ca56ac2a10df92b3e1c1838b0e9a0f9a55cc0ef0ac9293e3a686ac85872ae46c38d77149e0024332803b0b720e540e8838b0b4e16d40e9824529d2363c95282c317ca12cc6c98d7f0a62366c24e850f01e60b346d382b119052ae60048a4f0cca00ec2dc81d10b4e16d40e9813b048e0974a748dbf1cda4a941618be5096639c42988e051cee1274287814b161d293e1a6803b1b3e091c73d4a3d84ba3b024ebc38307160f924b6d28f0df123de129825d1c8523d624280588af3026c9d9434d869a) (ReplayFast.packedGroup 6 0x113c05a483b807e20ea5f2c5f517c92c461e28b109b6b17e49d34db18bf242ba6d6c5d527d531260208c489b4f19d4a6e4da38b92518a6cfc3b124c9366e22f937e9b270ee48554d8f80fe40da46bc06b11ad362e1e8942491a7073446946db875e078a330c6710db50c5618a8660898719cc2614bdb80aa2f6a15ec3b10579361e2f29484944711ec5114d83810248726c0c7a9039a0ef43e486ef0dba16ec27f864c9aef18240718807247e1a5c3d04d3f87a240aa684c5fd0b1a187a680d29f248e0a82655c1e5034a03725f2c3cb0fa12c462f89122852310742f18290961f1a742ae843e94df522c2594a3d87723f5a4a6c0cb1f9924066ea8dd30b7523de1c4837d0545229e1da81e2914312342f086f5096d20ce3fe927e905b17f440086209057181c412c103246520462b7924c900f18241ef87e08f1748cc02c4773859a0b4404e936c8e7f1cfc26747658bc6079239fd33100f6132236dc04d053a089a254c4a5095216ea35cc04b03b64e2c796466182a23cc2261c053098518b632894008c1f41bc2ff84750cd215a451185db09f213422bcc5db091a2522161c2c30af20984127904c8af34154123905085873d1c7a482491e9902e60e881d3017104b603f93cf0259026e93c809a825b156c096421d80ee06a20a6c06f1b0d048606786f682371bb406d411980424c1a05cc209009a00b2055c5af07160e442da87650f7e1f8204dc6550815018e0048031843a018c41b809b04e200bc040821d00c6026c138802f106e01e4018409b81363a7412d8e3c81370984161403180c616e42d7803109a5018e10e80ab0af2362c6cf827100c500c635e821d072216d441b869b0c1e2ca408c826104a63be46fb8e2d1ca20fcc03081210ce209c40178dd700420044018809b25fe08941118319063609d470a8765029a4f8415680f1105620b441288071142207405c862d0236021c24b8edb08824a7a08cc21d0c1e2c3c74a8e9d1202096c33f8e3d085a09c445381191b86208401880868c1f183c13182611d19183e51e8e9c843b183c332821d04e220cc9c6460f9022183c1c885b5043a09c401780110a72199411280210156082435786b30db61bb432687650ee60b1c21a84808c1f19942dc85af01e61acc23884c884e30134138421d8cca02ac2dc85af07162ae434a821d1b16360c1288d8f26fa186c6d880f31b4e183c3f1866117ca1322330cdad1b0216bc2da8565129a366a10ec0ab1572087471e88f70d2a186c731937d1c4219942d7838b0b6a03cc3078e590fc6397c39f8be50aca2534726461b8cca2c4210ec6950cca095c1298e8d01e6183c588821c8c1f0e541c593e1286e4e2210ec38b0b5e03cc3f18eb31d4a4df471282050d2a082c33283910b6a3ab410e8cab0d061f3474a856b1d521d941f985430eae19843c58a6f0d72193210eceb3071616bc3f08cab1d5a4df471286650b4e16d41fd808117ca34040178e990aca013c025821d0a82183c30d852f1a7d32ae756937d1c4a1a5433285af0b6a1abc9aa87471d4a1cfc2388e990aca25362a0894c957353a47338e3d0482362a4a6c7cd1ac5202e4a6880b157125366c7894d1b3d2ae6760825b1c85202e131880a929b09641318d829017367c12b8e5087cf066c0e142718ce20a7411140ab871602ac1c183e4843b38242878e90815716bc2da81cf037a06c468480ab04164e24582856507ce087490e8270843b024c10e922487cf06f42d781b10b6a4e242b285b920de0f9a055c1b1037a16bc2da80ab1016199423a8ab920dd202e68480ab07f6202c0de8d931956202c6bb8da303a216bc2d381d3039e187422b8059012600b430881cd039e25344bdc97b03ee26ca6d1c1cf012a365e22b80589b2734240de81cd0b5e169c0e78b050c3a23ce53a8409930607e44de40ab9a1207440e9840901564a9447940ab9a1206f41aa8d87081211fc0554d779aee3932655ccab1ce102ae0e7809700b201240554d87827e00ba567cacf1df135fe23a847d0ac135ee3328be4842f07440e982169aef3c1c1218e769a1316e42d792d491e7539c4798e9c995739141218eda965b0e541c181cd03a6036c06f804d0545046e224842c801316e42d7811b099600246ed8cab009e0fe45968e551a0239fc11e8ea09a0307440e9820b010200b2655cb2d0b4e16e4258811b0012376c6558149072a0e0c0e681d300860a8c0704cab965a00246ed8395070630ce1518c3282373a845968e550012376c1ca8383054630cc09f811a986716e40e685a703a6037c06c804f09612cb60048ddb0b7207442d381d3009a2cb473f8c33254a12c49898ea11a0204fc6554d018012376c0e9804d0b720744619820929da00b2619cc330b7216bc2658ea100de368c59682471cfd32ae1238da2988f03942654c3380ea368c5968c32984b06f41924b2d8b7216bc96880091bb6013410485b903a216bc0e9802d07f6132c0048ddb03a601342dc81d1041200b41fd85af0a561322004c0a9001237ec6238b2d184a368a62bc58f090d311e73f8079005d2cb60048dfb01522cb2405c1d103a6202a004cc471b4603942dc80a90b5e132c03a8008988f03942dc80a90b5e30cc966802e986739fc612c2471d412cb6037800891371a9c9348aba906720cc44d8b2c970f17441d487ba965b00bc03d873e961f))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c2dd552387860f2c679552184ce0e7c406551f875e2a8a3dec3a30f79498e1338c629c1b498c35e95089a5734ac6978c650da2359a695cd2b0d9a3832695cd2b18c1547630381cd24aa178c469848d24a23a92a8dc3bb0735546633886f6a6cf4d9c6a35517804a007c08a538b86f20ba49c582b6a2270f04889475d8eba1df2a8ac37f054d52c63b1850105f50c261758308a80f167ca03433f878a52c419f54ada95a33baa89c023002a036aa88c80327e14af695e8d68861b1d9c18647d58be21f52a87c431090d54361d18dc6a4bb49746d1550b8086036aa84c6310e49541e17b835aa75b0eb41f54ea99ad2325c6b292bd05be1c148dd437ba75a0dea1ecc3d91d515416349864ca60f1784374848d260d4ff61bf835a9e5b012c9fe8f2caa071d64a68879caa0321cc1bd52d1a5a231e41e28c9aa9ff099c63c42c589fa13ec17d40a3858a028a89bc3c10e0a17c489b54fd87020f92a7dc19327550cf61e28789067a2c424b6c66d12d90afe33882bea4a709a492994f9854653de02683758cd6089215fc04704490aee15f8375057553d633386af0c7a1df2a78c6951c0153be2e8815f240d53ae13494eaa9db18c43be54eb9fb21c8c92f54e9a99a50f43f254e783160bea0b0c05502c121164228873060d5396333877ca9c7099444054df854e0a8ca6ec04d0a51536e026804b064152f667794b99ad652b63c48d56a9170f3c419548590c20a3aa3dc01b00220372a3cc027003203623bcc3b70ef217743e444b98bb612e42d88536a0670ed4819546fa7da011c1904c4988823122819c16f20663f32a31c075012d34ae3698d2aa8c318240899289891a4a22a2ac26f018651ea75ec5ff1d79513ea5e82cea86f104494554258cda1be2a10c69f0f4141161379044902b083410582cc845f39241174745902a1d12a05c493129150064278338a7db0c849bf8222a7cb4d0c14747d58f121f5238ec71d0e4219329ecc6650d5e4efe31d86f8a767487403e82ca845f0b3ca69822f00594e76025804d064d4a8e17082e718c1487690e82d0a4d31a6c9cb4f358bb64a8a360d2691b0d028e05186c09e5f3cbc0918f34a72b13e429b85330b02491a9c7c5010b753a96303924f1d494e2e1148356a0674dfc8198320a6ff0c8433a8324a6db4d0c3de5349864619c45395339815249d2989c5e10dd21f223f1c3d30fc54c1e9f584b12607013c99e52fb87a61fdca6152f589363122969c5db09614b461e083c919e54b3e303923ea59b0f4491652b184b24512947c3c707923062052c5b7014a124c81e52819eee3d8412c8f7ea4db16cc2d285308fc71fdc3f15269863a1c22932d33100224c52926c19128d942be85790f328423e3a857d0af049e096c86c5227a87a453a912c8f111c9487639093970595448e0cb946e86270e3c18982a29faf0a740f34f999f32453c12090fc86230ecc1888fd6a15f3d8c1218f74a1570f441f44eed8d223bb43ce507785b60b9c64a50558b560304053505184ba09841239154a09b09147bc50439caa51b281bc80307d93f6639192b70d3e38227ebc2950735046e08d82a09e9b07cc03b923282f30ecc0bc80d103bd3d1e488891f16213cd67a4812f1fb136467988d9104be3682798cd8d1d1e098c74f4f2f9e92047479e4f218ef60c8a78bd2c726620a9a789c4311e0f17fc2644ef9871e0a8277ac92316211f7e35792e10d221f7a778c06f012e004c08a4eed8c6a1aba750c60703e63a849194ee78d2e155c3ce4ee3a87a53343ef4edf80e6142276dc2d105961a6c76bc073272d3b468d0919d0e52467a11cc663008208e2766c5f1159d3acea1e8eb29d93173424f87ba9d8b4f84a1e928504665304760c07d27c93af6a1a85629d6f5334942823300fa159a759d28529821332483c60907be241a756c2f3029e0c82741ce8319e13aa63cb87e49d4b39549194195832a070a750c18b1ca93a6637682a49d2b10c42404ddf8ef2377a748d39309691f8e38a87e29d1b1ba43e34e838456326273fc06f00ee070273dc1b503e539de21884cc9ce3066421c85669cdb16842d884b88f2b083c3ca4b8b870e2e2a733c59f289d398e0c8940a9cbf01bc04b4e598d9e099c1444e55821e4ce23f1c6050fc539462c184f92691393648987ba9c9304449ec4e118b120712086c10d1c21391610c8173064d390e3f394809c6708441904e2d84324c523d1d33100221e8a714c07d046d3896304923e9c431dec1924e1d8bb6379a70dc41109692db60cf81f2920f241c03c8b6c9c2b11cc2654e11820e00b2707c167005929ce191832500a2088a538ca7114e61932706c6cf189d1e56179802c8f231e543c84e09859a38041684dfba44237ec0f24e05809a14e2700c079272d37ee02580dc9bef0794910804b0f4537c631a86310f410d361fe834c9bdb013c2124de980e608ca6f3c4110961379605182729bbf10442c785349bb70c441cd4dd78c120f7c3f24dd38b921b3c3dd47918f221932247c26d091d346e2c78d1a9b9f1044a3f4dc98b6212c26e3c6cd2971370e5ed8223008e1222386c70d0e2219326dfc5ff099d08e627282389b772534a3047c188861f026bbcd3f1aed2fce22e8bf2852319cc1484acf87925152537c48d14dd20462f588108c5b19ec316403b80762b3a6dcc4f929592e2e1da8b8a816b) (ReplayFast.packedGroup 6 0x64a6381cf0c0e132490d864d05ea0eac1e880a4aabf556c828555d83f22b1aaadc1fb2ab307f45a443b5876a131425f922d07a20f3c39f9557a0a23cf609c8133027a3cf2828cac71f3b07e45564f77a0a23e74124825f1eed3e768288f7f048a3e727bec5e10961157e31a855e876b01ec1da816f03be48b41e883cf26613daeaab8f7d047a3daaaabc253048e4382aaac5e30961554e585955189aa2c5aaa7c421002e1932aa6c0950291552e064802caa5f12349699393099154ae31c86470dfd53fe338907286bf0bcc1af46c38c621b0aa75c5c30b8a17045cd54c78026004408a53cf8c0a375c1ef93cf03e552fe0e381c502ce06a2a5dc5c30b8a16fc5d354a786fa1f92a46cb8d289b13545cc4e0f8096383a8fdc3b323f54a06337841c9bdb19bc6f65105808a383a86dc1b7036203b272fc075008e025a3c8c7910fc9376e0238e5e862f0c5c6ed4f65a20a436c7b2824304b64a0286dd10504c609349404f659eca093c86d5105a20a513411f8257250151368aa82411f39441688290e304963db2a02c17302ce395288fd11f280a090c12d8f7ca80b3dac12790e0a23f447c7dd824122c14f069e0913f228a098c7ba53c1a7823e3c1268f86a783093c125917aa73b450c7c6824121e13a46748874ea6ff10fc31e8504a6cf0bcc9b3455d8aba3f729b3c16702b14d4e33580eea5a3071c0df855b0b25458e15982af22c54686a6d939d26a619b4333874e856b0ad48d052bd8c7a18c43bd4f218412083c79052b387ba53aa954cc0d0ade301a3b2c0cd0ec93c8632586391e41400e801828521e1452621f84c89d8b0f049e04ea98b8617042df8d2489a716c42694e21864a1d64678d37f1c41318627184dd19fd304e2f5854497a7040ca5d4ac1803a00440be48798be6060c0f64863891a033c95448618c9218dc3c0485fa91a218456747458206495a2e5ccc50b960f4c94185cb07a64eb42e59287192e217c1d88d6505ba1d1242fcac10b951d162e58605257e1c0caa49545104a2d1c60a83c71ad2318c1d187a525650ae616a82b88b97172c66247078e8a249a2e5cd6b0b960ebc5b187071d522cc2383cc1310f2172c1d79545104a5244898952925a20fb41b18863039617d438382dd10bd1c1e61582e30e0d218e5e582e317a5217e42f8c6118c51c1e63c8c2b190a084c36888630e121c1c9334863985632143688c990dfa1fa489c485fa9fe30f466f8213073e1b44144885f10c6247c4398acf0fd233c46c387090ece51325e9cbcb17a62fa45fe8213073e21bc13386d1298d31861e282e3073e1e9ca954c13879a4a0c2e548798f4e172c1d78b63165e2094a488c132262072c1e58c9510f233b41758c611d53032c0ef928307120a84153805128093186a978c61073e0b5413394a90d8a520c6954879875e41ea2e5c5cb198921be1718705297d0ae613382b88b9735ac5da8d652a92551441294a7075a0fb49f883eb07123aa464b8cef05d64b441b183a10e0a0b7411587d51aae30542ff8ec5229221e42ab884110de23fc2e582112a760c1c06381d71ff1172e1d082a305421bc405492e1215e172c0d893669d534af46778c9705ba1c1475454a79aca5524aa28825168e529c63183b122620b8caa58c96a94f4af4a538c62a703084c171907890f321a443c9380aa971c141d087a725a24ace13392b319dd219e38283a510cd52965ed94a5268e12d2a63d4c7051155261b583eca94f084c17190fd294e2f6ca529347096a34aa999d2e10d1e4ccaaa3cacf24b6371a412c60707a22092aa2cb631661550e92d87baaa830baca905529a68e42840ef4b63aa520ebc5608b62aa7f19d43be4db98bbe36e2957d2af06a10466a8b81190c990876951821ca9ff53fc61e553d82da077aa94cb632a52038aa9dc529044a19c43e15537836207caa94c3d327594a8e011801d0229046608c802702294866263847ea3770ec456047df8ec20bea071d47525462d8c1e994c301c6182492b81f30a560fb40d88d770c6a1f7c11090aea20705fc0f64b6396c635aa3eac3c50f121f5498e93c0a0ef0e842e5c5cb22052d8e5b183b120f646ec9f8921920ee51d46c394830db6069438487fb0cda0fb429481b729a208d435790aea91f08cc6f4807d037d46ee5b1948f24ce02a46c3870902b6520c36287fb0ece0fb41b192a323763312a47d21928eb2ed4913c1f718292d1e0e481cb168d48665b183b1154546ee631821323751c1e0ad8706a3770e7ca474ea9a37608ac9134b7f8bc605b4a944b639ad20fb475493f11aca54ec1b58b63245641dc90c9475192d2d8e3f48b6316fe1c1416d9536aa773aa4a9cc3ad154551d63f48705045651d426f8bfcaa6f08ac60a947581ce4f1c15dd2370575486626f8cde9d53359475483ed06da4af46b492a318c651d436d8701198a1b3c1098d470ed244f4a529218a8eb51d4a9b4b7f96fe07dc5f4553797be07dc5b95475842651d45da4b6397a607dc5b14ea99aca35a463186cf257a4a8c0fa8ea9236d44de1339136aa6b060c19e5533833201bc0e24b6d85d60d942fa83c90f12060c9e0884f909e07b2301c60316d923461e888d0aa630f143ea552f84263182a96d0d7294a1f0aa95c70504ce4aca754ce0d1d5154a606981e0810710f404155278bbe2522926ce55249a00b2a92c50102b2)) (q (ReplayFast.packedGroup 6 0x1e4a79504f879607b2822d56909994106ab0846108aa460a7ebc235046618c48204f7d843e08840088631272d0c460e683110b4a3f5a790c36b29f5377e0bb8dde9a37177c68d4879878621e278bc3af215534262e98d088217042c8224e0f872a018c3628383054d36062f28d809b7f17d484e4a298bae28a23b9c8150ee530461dc941a8c53110c3144c0f80fe525a5ebc6370d65294e7b5939c9443156cab94a1d9f4611647dd42b5856a413c83382b120a50ad68b182b5228502961b680a48aeb12347be42f386fa0d6a052c2f31e2e0292291c74b1eed02960a480a489331264510856f143912662b9857514a50d7e0b3835e886f08ac8a642f3814a0eac3fe836d104a052c0b18149013a03fc1799241038e52fc79084371c1d0bce1d580a502960db41f2838729b6052407f80e5077e0e2404e80a902c6209442a87fd0fee1f9c3058499292212349a285231e420bcc2ff8589069a132470792d085e7164c5eb874d095a120c17983fb1c1d2f5e246874f08ee11c499184b08a4705dc2c18523037e0c8419286c502fe08443b38c111b7e2d2c5e88bed181e308c5eb83a51622099ca424dbfa5ba24644328b4907522f545e78267051d304660881ed109a244c96e904c89330eac052814b06da0f941c394db093205bc4a693ec89330eac052814b06da0f941c394db029203fc07283bf013a058c41288550ffa1fdc3f380e11b7e3c8424c829d0dce4d24190877b0c92383a24cd26525264f04790874f24361acc5fd858909314f06790876727820c9224ccc11015212640bf81bf2783383c9b4c98722a307e44e04499a9d64da424c904d977e07e460f44998f4a41348a889111236205c5a481c9075207647cd8c01093223342858c06a2a3490c5a4504d83f207b4426891325ba2e6424d8f9ba09a45441238f9aa09b09748265369a2ea4da4600849b228e45f41258f90a6d31e7c0fc81ed109a244c5cc849b228e00348be92dd06662e0a8bacf892282092c8ba52659e4218f431f8e0f19e136fe052814907560db41f283870ffa03941df88250fee1f9c0bb85830b1e06fc192817f0ece36fc608c5ed0bde17ac6084dbf80b213549328dbf1222212c0f68c00a4cb2e6c0fc8c029b7f490ca4648538ce61092052cdbf10a61c643a580a506da49140b1957727e9148e0bb92d30a460c928bcc5ed0bde2b2a6dfd1792abd214e1b68dbf014a214c93284cc9b7f4f04052860b2aea1a4c41e847106da06fc0b9817702ce164c9b48dbea86704a47974dbf87f636fc21e9432aaf316b42db84ceaaeb1d2c26655678bfe158a79dc13b026a3cea9e0c36d038e059c0b981c5248245e405287f72aea559c38c83ab0ffa061c79095772af217fc0cc93c12866132aabcc1c5297e01f47bb5577a50a3ddaab3c36d038e059c0b981c5248245e40529566aaeb0db40e3816702e607149209179014a1d2cab3c4cd07f601fc1d587fd030e3c84ab394be89a716a4269557380fe10faab8c01b00220362ab7c6a10c9955b60278420aad751ec0f255699b7e10fa6f6c4ad1bd9559e0169565892a36faab1d2950ac13d2e094813b1e9555868c3844923293f5e1d983191fad4c1e8d08fa3260e3eeaaabcf8f1f12111c7c555538c6210faa4fc5b10b4614ca9a4c38706fa0c8a932ca9b1eed45e6052857a9e63008c00a80dc9e2f1d2c2958f769d2308249a44e2d87660a8c71682a6906317943e440a586da02943a581630d7e3dda18bd0af062e3a7c6c6824f1cd504260848f30814b0db40529411106136462d685b70991029642a80a490a70eac98540a5814a4b34a63836d07560f941c3817727d920c60528163259a0db441881770b0608740df4831814a0db492044378bfe0d320cfcf6b22f1043e99187768213364412e82611d85029621b83b3014a4994084949f0222214a084c8310dda12343038109021e0f440f9834d0992067c06a8e9090a720c4376848d298e3c5c429807b26454f061ff86490c7e1e742b05265a59a527c03d932300f2044421b92650e9a4f02932c36d065e4914932549f886e527c1b69410a93f10dc0b183b31e2e1d34a6093c186da3dda0cfc90f0d26067c9b4c6390d653186630955284330ecc10c8e4506260c828d0d1a123be11248f75349841a0a8a989d1a11f464c1e2238faea343115423091d2a2f345e47c6825721e129ce33886fe8dd32acc25a435f8a020d7a21bc0a50c161ba421b8a7306da0eac91691a107a2555a7bbcf7727811ba63fe86e894e70db4922816f25a24c8a374c0a506da29ca21bc3b70bc24c1c98986e9086d29ce1d58a72a58f1794933809d195529ce1f2838714e61d3c9639348a343468499e52c78cda4da437f4a73a4361acc539863d0ef5486e333866b0645214e3a684b1076b19a421140a5876a0294963921b09061d3c4188852a4374b1c1d980a5076a4c8c3a6921b259a48b41c483e1079e0a9c78b809d01b601dc24684b108ee0712189c3b306254b1e052921b267a3cf491683d120a10bce9f681bf05e606a290dc3b526464912052c3b5002202941d98219293e120c243804f00a60a841c7838924364b1aa4fc0a504320ecc1da80110e9a0a94151804b009e0e3c1c492c70902486e19086071cf502961da80a50906104c20b805300aa1ff4a4f86430ef60db419340a5876a1aa43558855002e) (q (ReplayFast.packedGroup 6 0x1ca433a86d48c5318a432c4829a4f220a236ac72b0e061b142d285b31d261d3c755849b19fa11cc36a8e9a8e531cac38186c507f6558442e87af0f5a08243268e930e9e126c2198cfc8c5b011c11182750ca221744498dcb093e18b491287289127011c11182750cf6194442e849b0e5223bc414c8e3216118ae39586c51dba126c3158e9e8f8314bc2868d228c573b74381956110ba16942d9874f19fa11cc784862b0cea3c6c36ac52f0cbf1434690462b90ba558467e8703071a08243658dc31cfa497c1588c86840f19e434786910d2a3bfc7818e750d761d5c10388d88c5349e477b44f3855a0ac454d8d88823b1ebc3d48a7280cf1b343678c5280072294ab087af0f5a082444e80030cd61a3c32680190a72089401e8397070a0a9c03380f189362922033c0190b4a3a8c474852b1d02091c6d2813f248a4c5201ec7af0f521d1c37b4003914a000c24d849d007a3c541388dd8807b22744528003093a197a001c89d2ac2109c42e8003120600f478a88d71d3e14ac39d8e7d19fa091423f8483037a3b0a01ed5610006240c44e88a5084e217446b852b09e62aec448889525b622c4099930509da1cd47404003913a00f400182711bb204742798db6800700f4393889d114a109c42e87c11e2a3a7c6ec80031bf214ac73e8247048a3684761813f2ade376a001c65b00ce04a42768629115e22b400188ef24f24b6c41494bf01e218ac16a86d48f83227401e865f884e16dc2d684cb09e7109c29584a1009a197c735826104be36242798e6e8cbf0134213824f049209346c68e8f09e701bc09f9576894337141248dc0823b109c2db85ad188d00f6393889d114a109c42e85b70b5a00f4a97811d1e2a39f432d889309410476452885d0f8100f64528727023a00f444e885d0ce21d243e08e9f1e4604d42798df90a5639f2279c8a52ac221742d287a90f5616cc12382451b423b0c1f78e4b0cbe3c6c29b8e170816144c44a8d271a4a22c43f584f28f8319fc32a889a823b019c08e87c09bd737e46f782491bd537d62db85ad2a5d240e3d787a92a312296ab084270f5e1ea44528edd0cd637d44818ee09beb227447486c5114a3b7433587af072e1eb41c282090d1e193400c8223054e229476e866b04121eb43d7868f0c9a006411282230a5639ccab083970b4a3a4c1238d95027e491471648e9884e235e2db932c914b217433f88d71bea55a445288e91d26217412f82610e823ae46ca83ef29d61a9a46bc67f10ba3a4c12f826104921d0475c8d951ce601bc1f7938929d63bbc35388e125b610a446b853d1c5606cc76c5577812e55be0de847eaad3019c9ed552f8a56132a9c3c68f1b214bfe3a58d9092033c2c1388900a5df4bfc6c848578f563c5442b800c8cbf195432f8f1a894300f425049038dee1d1c6c8489d884e3642005c53d001622723b5c53d1d11101e3d687ab0d3e0d2c3ce40078caa1d5c35388e324f2240c9c3840d080e1dac0038da49def238c3164e4b80a2392a42ec4411dee4bbc94f885d089e110c6ca485d9dee1104977929f10ba366422d8ed4a5df4bbc22085ad2ac22f6ca798ab30d1e1ad4376952eaac316dc2d284b304e212c2977d2ef1dee2174abb8da0a5df3bdc42e92eea68b55a46cc84471b294b2e3d487ab10053bde77b806f0b5a21742db84ca9def0e141c992cb1dee56040b052cb90ba55bc9654ef78882011c04b885d072e0e149658bdb253e4d1435a8ef708c6112c77d4ef79dee113478452cba596115c2218ef6a5973b542258ed890bb110442e958d2b0e2d941c683932b2255840d981bd25963ae41268e72ab23110442e958d2b0e2d941c28393041219dc0b086cb2b02118cac88e78ab034d74ac05591849a092474784632b1f06f474d4b659cbe53841cb8385071a082476e8bdb0cee0584a798569253e2534365869902ee033c9a28e7d1e32385c6ec8e9f059a0ac439981d716c9563642e94e108ce3b74ac5d4e1041219dc36595899cfa091c74f47298d761ca436a5587841221746ca86772b071b2c6c494e12b063682ac2cd892b0709246c655818372309242ec4592b0118be1038757066e18bc42e822cab03538422d8da108ae3c24ab7c1bd29f55386104866b2a094b2e9dd94e11b05236e01b92ca8d971ebc3d683fb2add001e365800711b555fe3a0872f1d4d55f63d687ab0d3e1e6aabdc7ad0f561a742ac879aa70f19542309386aa7f1eb43d4831b2a7d55de2278efaaa0b1ebc3d683fb2a091286250840aaad311542308ed4aac3118c22c8ed8a9f70e141c683e4a9e71ebc3d6820907f219dc32646598cb2143424d840688933bec76e84491b4153ae32a86531dd14b461d892d09fe309fc7f854dda9ba2ce43698b14a9bb1b443678b18a9b70ebc0ef54bf8886126c32d842d0002102aa4bc5d512091e461ea8790a91b07cc02c54858bfa0f440f9526b891a49aaa0dc31b29b94c0611f914e91db1a3498048dd894200f447688dca7832d8c5994b09a7822c2426a8b14a783138c26e8cfc95832b04578539da73a3dbc7cf823f1f014e769ce8257049643929ced1070482455a9a4c899081d4c7e27084e716014b7603982368c070f4430152d18ffe1f12918c5d30afe48c2932c3d31005486e1d68186a2c7171455650ab87621ff4746509d8f4e099c98f8ace8a33368c3b48518a0cf) (ReplayFast.packedGroup 6 0x4a605a8003001611ec74f811d0cee0fe43d787ad1d8609149778e7c801702d408e803d000653cc0b08bdb10ba0e341c9929f156604a40058efd1df63a5c75d86ed0d1e1a4434a8eff1e060d6473a87330666335a005c1770a0e0bf41c285ad072616cc192935d040e1a4435a85610dda215c70c800b1e15081e7618e9f1c2e3c241228e7d0d3e002c78f412980062acc94f80b50cee16cc1f78e4b037a4f3208ec003080211bc5b240b5800602d408e81292b16000ca798efb0d2a3a5c1238e748253047405a81290412000c33b86cb0d46081a08ec003016a19dc10495831b3102d621387af00060fe43d6867725de00f400194f3062e0c6408e8ea31d3e09c43478dc5016a3a9a08ec00329e60c5c18c831f0d1e047218fc03d048e3a047428271016a370218cc427270e368218bc6a30006081e0b082072b0900f600194f30cee16dc2d68209007a0c5c18c8da11b1a0d3c264869b063d0d3e6c68da10d960c7a18cc00317b61b141cb8385054e0d3c18c800329e6058402a83f90b6e16b41c985b30412132c390806f027e027408a92a5280a398c0ac434f80062f6c3628397070a0a9c6c8831980062f6c2378e5f019e4a7a18bc003063253ca084c4dd1a6500f601e80850d8a000ca7983172b164e1c2438108863353849c34317807a021436286a3062e042600186770b6e16942d9929f156612dc084941b1c964f3218bc6a3007a021400194f30866121a09dce4b0a6500f600194f302761a6c01e847702c2081c00194f302761a6c01e84772b11081e042839707320e340848261062d04ee001803d08d6364201ec0030b6e1b1494f8bdb0b4a12dc067885d02722c2a003c6a11b21000e1048003040e1b2c327803d29c2001c42e83191dba3a7c01b849b081604ec39d924a8633082400182070d96193c9dd803d29c2001c042885d0e6a0c6446d927911c60984084834b1d6219f43534319800e09847494207800e000ca709589049e0984735411d848e39f201ec03d0006538400382091d3e3a8c12786710d9639aa01ec00329c20fec00395610f5a082413082471e2a39f4481811d0d4251aa001c007000600f477d812984c23a5a01ec00700063b5401b956110ba0824335803d1dfa196c24d840b112a23c41038275063204a477f43198e564e8a103c0031daa00f477e849b000e00dc42e865b0816224433583f10f5e1eb410490990a7200643268695040e39d4780824b06363aea003d56100060824003866b29c23b5401e8efd09363644094c7af0f5a1a3c524864c807b000ca708ed50cd6558442e87af0f5a1eac1048271120600f46e8874d1dfe12747828a490c9a1a4435488351e05001e00380031df63a5c0948df51b2104a61248e74800f082400381290632369433886cb2b090c7e1248d8886330fec3d787ad041201d41a784a106320c7c2768f0b1e4a1a6432686751e5214342798ea304923a0454d825f1d8e4fcc9ea8629001a38bc2a087191a8113ce3a08ea289db0fec3d787ad041219c4365864d0d3213b2250c3fb0f5e1eb41048ee11dca19c434c864c869f08241a78ee10ce21b2c315434f8cf61cbc42e865506321a9c471927915760d3c2db85ad0b4a16cc480434f90ba19ec39786550d4e238c93c8abb11ca22c403a804707f65584104834f04e219c436584a0869f0e142d28ddd11262c9c6fe431f8b4a16cc936831f0a5d0c6642e85ad071a11cc09ac1b3291904a600383fb2ac221743d783970f5a0e341048f151dba368413886711bb21b2c3268e9f093a39f434c81351e320b341588c7b012a2b8a003c3fb2ac221743d787ad0b4a16cc104800702520d3c76e8f1909361a6432686751e360c64784852f0a1a3c242d685a50c3a184468f43198b5a0e3418c434f90ba16b41c684f31dca0c641a7862b9ce60924749434f84121eb43d783fb0d32193433a8ed91dd21cd4328807510ba4eec196862b27aa4e247158eef0cfa1d5c2a0834e8c573a4c12f8eb889e70e341c984f3277618ac316d3f9036606f41ad462b841213cc3658675093618ac7558f330a56082436586751bfe3c3cab085ad071a169430e92330c222ff412f81eb1d964f54718462b841213cc36586750b661694297849b0e6a1b14ab0862b0e9e197c786462b8c5a144c2868e13036e18aa316ca9b0e323482315ce9b04be3afa314c5ad0b664f5452744f389360fecab0885d0f5e1eb42d285b3041213b434c864d0cea13cc74386290f8239e2314ce870b4a16cc23981b91c0e14dc41144f38d0209241268eab1d1e563c414865889db3a141248ea6863311cc263878a8253001c42e8da11b52365439a849b063242c447288b12b0a14ac6c68d7d025213b218ccda10d0219f46c48daf01024e2408440078c5236343148d9509360fc46d0867b0ca21cac38186c507f6558442e8397071a1ea41c985b309e623743a78c871af234d444d82cd009a042403d93d527121dcca9f81591b5e36ac18c80070ed232ca314c72b0e061b141fd956110ba0e142d28209008e01d431586510daa1d3c394849b11ba33f4239889b112618b46ea86750c52378a44dc703072e0e341688a9b190e0acc6f5472980ea1cac38183fb072e0e141c685a50e52224c1688a9b049239ca449c13f013a4c54016816524411ca63628397070a0a9c6e5849f0506314236ad56110ba)))) (q (q (ReplayFast.packedGroup 6 0x1754031862881af033448680cd14f21eac32887d901ae26944818b090e8a282402c40d781ae033453c86510fb223bc08986cb126a20949b446cb94f21eac46b890316121d142c78058822729e431f86370226240c584874511d20162089ca7907f224c469040d7819a29e432887db11de191431b86f90dee035c4f2882502261b2a4f2c3ad13e6033c1f288db837a052a328ca790c8a18dc46d86510df2035c37b48db819a29e431f863707f60fe446d8825137613843578a4e8ca303343e583fd07f2555432848db99ae29e246bc6450c6e1be42f388db11ae2a244f286d1149934864ab8cfd83fa261a66bc6491aee24ba655c1bb0a6d322e3578482950b271c0fd8958941318fc31b88e9812a1abc50442398b0e41ec9b9411383fa255a066ca8511d218fc322872507f60ff406681130bf2175433a84cb0d8a0b24031924f027a000c1fd83f91d2e390474982391cd5044e06684e714f10336474863f0c8a1c944ab811307f60ff41fc810527ea132c25985f9019a321e9b48a7891d318fc322872511de0fec1fe88e90bf2132c0828591145a255c26c84e5148531ee79e895696cb000c15148e991d22d9453c863f0c8a1c94089890307f60fe4527ca4f00b12d9653c8b0989c2135452148618c8a18dc1de93d10df621843e44449a68a1122571c003072e0e1415140d787fa0fe42f180d70965044e1fd83fd0c0e044c265495192ba07ec4e549358c8a18dc1fe83f928f212cc25a85e10df1240e481895109ba290a497c935125e07ec4b1493583f224d2518c3af07c9289631f863707f60fe4357847e94130fec1fc8482921b0f4c3f9927e9207136c4814499a23e243424c49b1936226b44cf856f09ee14624ddc9bb03f2260249ac1fd126927ce30283fb00420ff401392e7099125064a0895109c628924a0c4e709c22502365c6cb130127a658484db263d11861fd83f923b63edc23091f690c349140f1886093ab201c91f8ae2934b07342f1924e8d830fe41ff85db0a6d18ae1fd83fd0c0a18aa293c7fd1b0e1d9ca4186eb215617941de86370c92009c384840d1956056c41983ed2a3e4f141df83cd06c61b0429387770cb627544f48a31141227cc4d2839f04ce1e9c17581cb20911d963b293d116c9311e2f283bd29063a3462347c387761bac3e148a58bc22292623c6eb195530961fe83f90bc603342594bfd8c6e19243be87810bba2fde3fe86eb29952f5ea80830696cb1beca414b27877a079a571c63f0c921e843ce8a7387be40aa527c095090503a62f180e8943743e487382471ee127661c38cf092f30db41f64971812a071a4a2ca1b09b62892481c4e71289240619481bb0645196e1fd83f90cb522961fe83f923d919f647788a50cfa188a478c99312c625e4a57897091df2294474c63f0c6e1aba471c7f90c4523860e685d90c51236e004924e91af235c52186d313c1235e36686cf13b122963bb83fb07f211fc516489d84aa08f48b045258a4a464a44dc5f70ac522564e081fb12ad224e8cb90ef050a4002446c38907c91f061e792ec8eef1f043bb845707f60fe4225846323a9217638a879c90af167c910483f8a863f823e0c4410c7e18dc1fd87c1107e1acc8f7483f87f61f041fc883588b2474a3e0c4410c7e18dc35987c090530eb49e247c187f21f02411c27d20411f06226844323bd1dde220876d8c7e2f5a3b5d1a108a611a422f91d48e5318042dd4721888a11447d246d588ba3ec2365c4e70ca624ba34dc3db246519f63a5834c8ceb17543bb434d8bf20d3232fc5f90b75196e04a84808cb3186430b924e8ca70fec1fe86070206132a328ca9707f60ff452484db0c0a2a14315c715099118a63d585fb249d14e67cd917482334f7c08c440f8a26103a292d1a30a8642f2279cabb08b220fa276c67d08ba22321a2c34527dd1286318863b0df510361d7913088173d2c829811f1f190fbe8209556869f0e9c36785c30f750c7e6068571180d0c66039813f03622fdc50c43118a6250fc299424d8d4a306a103c1f9177104ee09d820708c6432c0f59060840f43240f5905e8277112c22690648253174c30e411d87da0f941d88802816b1af4a8486f6807b35943528d0e8017010420640078bae4b42001c00302c20e141c980b5007a001c9ae85251849001e001800b025253cc09d8007023904ee094800b000653cc34d811c825300f405a80030cee16942d983ef027500f605a80030cee0fe43d787ad0ad24bbc0018677016a15a46c880030cee02d4972800b007a3a6c1248e78807b000c33b800b007a081c1888e4b023b0c64126403d8b5a000c33b80b50ad24b942d994f30d2e1584163800b007a19e40b082fd17b60fe442e87ad041204a41f7824d0e1a0472103c0030cee002c3d687a90a221dec103424d9d1e093473543198492097c73743119c16092470342079d560924743412982523ca475586ed023904a632981290e82047435386ed11c23bf4740800d25b601b49bc41299d2e39ac758806d0eae4de4988876c823b1d046a082490ed639d2005c0b5007a000ca7981610cee2f6c1fc85ad071a16942d9811d001611ec23c8f151df63c241388dd902520fbc72583111e3614cc70b82c70a221bb410383190d2e3c7c2b0853d03ae2e7a18cce7d1d3e0e5c1c682cd1e321ccc18bc2b11915081e3d787ad25dd) (q (ReplayFast.packedGroup 6 0xd362fd87dc868b195427940278b4a16b431040219d4e094c6d44019869a29e41fd81f9130e0d1401080270c8a18dc00c43fb87f627021ffc3a903b10066065949127a21bdc013863700320cbc152836d04490ff637b82a487f720941a243f98c120bc21a2c957069a29e467e834d14f20084013922b1205043e1e6810e819b17b4567403b879e497a010c027069a29e431f863700420064324862b068a0fe401d83fb0f3a4a4c1fe83d11a7e48b40668bfd044a112433e817b1a410ff61a68a7907f222521fdd21b004d00ee01383ad007618fc01083cf24be061c9cb43f9804e0eb401d863f030e0fe41e782691c110fe61a68a790c5618fc3248027075a061c3ce83450c6e008400c83f907fe4a4c1fd83d11a7e0f9491680cd044a2ff41fe859f089219f4655852e889345c489d823d23790ff631f863707f207cca9b8e7b035a196c29a86b309310fee013803b07f611249918d92868b009c01d86eb0ffa1d42178c7f3257d06163f59480821f0d9c17840f1830a03c41288255047a4552078c8d7047e4ac206bc3c9213900ae08282ce804f18fc31b83fb0056008400c864907f2009c078810f01ae524404a84810b12163c1fe90ab0c561dec3cd8223095e11241a2940d1e42033433a867d952228143b48a5e8ceb45c489d82411fa512be1d587d9120111261a68c8687fb043c50480d7821e03c431f863707f60fe406b89350bc60ebc9108a250372322a06bc03b07f203c41fd80d728f220ba06bc10f069a29e407890ab07f20ffc2f183af1a36491491089570c56035c0ad803b07f60ff454885c31e264f7c0fd89b0868b0f4401d863f02020b44a3682cf07022ca41f2410f945a03c4087834d14f200ec1fd894109c252449ef89ba821f03c401d83fb021e03c437f86c5069a29e4516867d00c61ddc31580f1215619d401d863f0c6e00841fe8649095e493c82285ff027e0d14052874d0b261e6c3be84490d8203340dd81af079a4ff40c346ff80760fec1fc882e8cfb19f4078803b07f600641fc802701b220ba33ec0f1145a0ff461283af0bc61ddc01d863f07f60084013922127be411408a81bb26150d1601d863f0c6e1acc3a940f1869a29e407883450eda236a293c6db01c10d16584894485830b041a240f187f60fe401d84cd264623c49399359003223845f883af020a0ff426486051e2619f4322863f0c6e00ac0108649004e2184293940d0f361bfc0c381bb019a0034078853890c32fc41a68861037640da478c8e10032009c07088ef812a052a470c3fb00760ff426486072646006401380dd069a29e4939892e91b700ec32286370ea61d3c3fe86fe8cfb0fec1a68a7900760ff42649323099a181c32d892f075e37da33ac03b07f6364232cc0031c9e391c2868e5c88c30e5c5b2444987f211842278443089a3e921f7c44d08ce3e821a6c03b0699033650a8a970f1229aa01dc03b019a29e433e8591145900ee33a83ef019a29e42ec81cd0cfa00ec1fd83f90e9619641c284490372488233ac0cd14f2526c1f7c0cd14f20fbc2ea803b0cea1d2448243ef8076033453c88010c7e0fec01083f9004e23bc9f893ad07a20f3494988e1022a236c09f88f10eaa120c14e805928760fbc498c253047a09547bf48f1819a29e433e863f0c6e164435948db8042009c01d80cd14f220049f893ad07a2238408a83ed11b619f2477c8ef0c8a18dc00c802701c21bfc478803b019a29e4400867d07da06f463d48f18076033453c88010cfa18fc31b814b126e1d52477c03b019a085453c48e98fce4ef2470c3fb07fa4be246bd13f048645ea452c49d20491f6e3a583ea8ca70f44419423986d65042066c7db0ca6270406684d500b21f6c11c858f0cb508e630a82390e064f1c491891303f2033426a80590fb600ec31583fb07f2025432d858909061d2c3a3814b0292039445294832a9223c2452ca912902261c06589dd2902368c4bc89cc819b185411c80cd00761c0c32489a9278e07e449189751226149c1d781e3149a28d46d189f506da48b40b789d88fb7255c26e80cd14911f661c3922c8ca3167c2b54629a1fa44cc12490e88c1b0b841098fe88227089415140cd80760ff41fc88a5022612c49699555096a03344c38d210c1a00ec315859f03f218a4054870307f6194432993f5135a266c09f83c90fa6248c4219077133e1b2e05289788d37040434d4651879e215432889c7135a267c92e90768ca304049194629904a272a089c113019b00ec45280cd047300ec3158a96822708e4089803b0dda1b14452862b0e0618a461285e312a22a1432889231226170c3dd83a3074e49144e646518bda00ec38193c70fa60f2438c899a8c53264c4c6896712c6170c1d382efaa864f1a11cc11300761d2437686c5114a547c01d862b0e06264c4c689670bda1fac2e183a70e321eec4b58911079250ba089c03b0e921b14452862b0e0645440898239170e18340fe8911123e0bbc4ae87d307da0f141b5893e85df194c8a8423983fa194c4ac4113914a18ac06bca97019b1fac548403b819a1eac47780d70bf600ec0e7865913a900ee01d86290ba61eac32c87f1022619d42fd88e10c92164402c83d305de1f8411c83ad0ca2260454489e11486296410189fe8ca3135c524403b8c7e18dc1fd83f90b221ab401d80588227191431b86c50dee) (ReplayFast.packedGroup 6 0x14be380933b0a6113b6276852f18621b3461b452f8da61b3c65944ed996e30ec3688cca80430084a7d44cb8b0e41ba217c66506510b4600182d11c8237141428ea2881f1a5476b43298e9a1be2020c06108a63faa010c02100823a7c1948041081d0d4e1a98e6a881f39ac001835384863902194c04100420d4c2d6838d1d3e103c194878b08ce06f46c643298b5a0e3426386bf06520d24a46440f8a563a6c23185b70b5a103c2654353804201046c88353081f16b41c693d529190d4e1c683931d3e0ca423384630d42363474d95790c5a3802194ce9f089a3a5a020c7ad071a16943d485b300820d4c02483290cde511c0db81bd0a6648b43be432986a60ca42d6838d2a6d0ca6194805880d70954035432986a616dc2d692d5004201041a98329009204d42db85ad071a16941c985b3036206dc04b8159037a54dc1fd84b7095e04fca6b813b13320b544ca43fb8b4a16cca50432987f604d43d683850b5a1eac2d981b1037a103c21784ed065255e4a2c8565030e23fa276c4631cf110be2d685b327e615946c1440f870a061c11e93bb1cf90ca61cb838d098e1d3c16683292afe103a194c5ad071a04fc194440f8b6e169425b82d118a230b41588f25093e37821fdc0031ca60fec23181bd1c9d0fee2d6838d036252321a9c02100060d4c12a83fa86a7394c1308d8485a3000c16883531cad0b4613f827d1bb904d60018397070a0a8492384608083008400181351ca6010416883fb84a63682168c397070a000c1508e5307f601ae11e8e7c8083008409a8edd0082116c22b8da1037a3c22020c021000604d4729804100d6094c6d081bd0006394c1298da1047a39f40db8e1700e6082c76e8397071a16942d98f090a62143c62182e304fa0b542078dd918fa1d2421782d0881f3c243d785a50f5216cc37c942529b23c6c2868d048633000c1cb85b7070a16943d484ec826b0c6409a840e89db12cc56a442f8032010c1c985b3013a436a09ac4590e82000c12a82491c7606dc9f98e031cc213b472785ad071a04d2207c00304c209546c244078006092412a8e3a87f7006402183930b66082c0db8073156e06c40ac9452865354dc99840418042010476e8319800609547234041804201042d285b709620c640018397070a0a8c01086371ca50c662d285b70962000c1cb8385054611640018255093631041418dbd04c20b841248d8516020c6471d40418006395c12a8f148043006403580030f5e0e5c3d683850b5a0e34010820b0d2a4df4203864d0d6a186c9aa864f0cd21d2c151832920ce0104a4685a50b6e12c42078ee1085e4d641fd849f1b9510be0018e4704a63652207c5a50b6e12c422d8457081e3c2c0de8da4881f000c2db85ad09360fec6c2827f28e204f456843fb80064d64629827f06a70a0c6de4041800639047538ea31d263aac758820500821aec24d83f10d061d5c467889925ea103c22d8e0b036e3632194c06b0d6a1d2cabc402180d61ebc1cb838d0f560ca40108693098e1d2c165872480431a4c2db85a50b6610bc9c9861b26aa14bc25880211d363a8c7498eab0936115c2868cfa80430e5c1c682cd0d261acc3278003070a0a8c2d285b7272612c40108075208a4d641a9800307f6396c11e8e8487f716cc2d2852f00060fec158823d0cb2395c723849b19050fee7408e731b82115c46e43538006393c11e8e7880430e5c1c682cd07f600841a9845708b636721a9c3530b66169429780031c7619641588c7c8043000c0108e5a885f55ec41e869300060e5c1c293930c364d5435982a30c9e10bc31f8e5b1c76395c7308e231c8e397415886870d7601a41f8862e8c7f16942db84b1047a3a04739863784fe126c629442f8b4a16dc2588393071a0d847358ea31d623a4c713849b066e33821fdce73048e3652194c32900d50d4e11e82531b110cae0018e6b1c8209046c64329a5fe1ad2035c0031cca0ca4782865b1e4618fc70f806b1de6198c1958f11088a20ec44892db06a63a2c03688ed26f214ec33e8f3886a719141948f050cb63c8c1958f110c7e387c0018e6500d63bcc33184451076224496d83531b66143c2d985a50a624df421793f31c6a0fec68143538006399412083531d16101c79c432b80d6196c79186450006399433a8db304823a2c9be863680d7196c7918645000639940358bfb0d2a3a2c12081bd1b6501ae00c83291e0a196c79186450cd203bc79c86890c7e387c0018e650f5e1eb42d685b31e22158429e86c100d6287c451864d06561a54745824100da36cc0d88e35066e4e7a360cf110652112c782467d8f5a1eac348879a885f16b42d9867c80d723b42178e8b00d64df471a467da6fa101c2b54675837a191232dc0030cb63992194c0031cca0ca4791865b84aa3ad2194c63f1c3e000c73283850b4a0e4c2d9869326aa3cdc19483050cb63bcc29b85131975196e00c8e1f0006399479b830507260e1419487af0f5a16942d9866917f6193478885330a2227da322cecf0006191473246498c621e6a31fc0031cca18fc767864584a23ad231fc019000639943d787ad036e36cc12d82411e463a2c105937d0d2a193433486379de616b41c6845b291918ae27c857f0a5d13ce05c82a28517084c14544af803202fcaa5449980320314a1540b9803202e401744498202533a1fdc5431e71))) (q (ReplayFast.packedGroup 6 0xf4c0cf83a704920f3c0e58a0113de099c142c7a5077e0e341c582eb111624ac588857914cd03ae13080eb04921d9c32386410c72192c470828514ea18ac546864b0c821e7452286d3001a2a4c508878914cd0a1612486db0811098612485d30bbe23ca09dc1f9130503ae1248dcf0492192c320879d151a1e941d38a450b9a1b4c0068a01152626f450889ef03960bac3c482671102299c48885810f7606143f380eb14e9038e07187a9070a0fac323813b085e046209dc0e30f5204ec31c864b0efa278c1c283eb04c209243f380210b6e169400b802505a2379c29342618f52191c1048e5d1d5609fc794842f04aa3c6a0cfc7eb152504ee071838507ca04ec32086390d661abc07185ad0f5616cc105864b06ce1e740cf89e3152628443c48a6704c235fc1954261870a082c10682d513de1f6c166419f841608247588e61047a3a2209dc0e30233082c104806b06a63a7a035c20b0412101c0358e5281c7038c4c38017004a007c106820f07620e6c01780e1133e082c1048ab900c60ec436287c70fe642ac00f802f0b7216bc32386410416083409f82cb0e4a133a071c19f065212c41d783ab036e0f8c4f181190d8a191c32086390c9606f43be8261049214d49c8813b11c202544a986230eaa038c14281fd1311098631c864b0efa1b1432080170412009413080d9012a1acc3aa85ab0d9e169c4fe45ab940e169e10989b0827712c41d5863906520f8c0cf83af0706278c08c86410cb219049c88639037a1b1400b87550c4604ec2ed8423012a2a0453a895303fa259209dc6390c961df41b581bd036206dc362813b096e2a0453a85ab12ca1b3c0fc9537138504ee32093910c72005c3258209004a036409f809528da108c29985a909f21e84032827f126e14943c5813b0ae626ca258c329033e04643628639002e083400f864b041e00941cd85b50b4e07342dc802f133e0384258836d036e1df40de8095279a108a194c9e3033e0f941d78119151a1b4c104820b01e219049c886390d661b1400b8025012a036425a8a44850b1b4c3678a3e84c30984142828321f109867fb827f2011067e08c819f04c20eac19486390416192c104877d13310ca6105820913c60ca47cc827f1ee6091c87443298f662a32130c3eb033f0834107819f073608241058ab8833f0f8c1d5820b0c96082407894e50412082c4cc80f10c8218e435986af285229d4308819f0b1e09261248a8c833f082c104819e84931e0c500411980c6495408c824907c6191c31c820b041203c4194939c84930eac50083ed06d6278c32386390416083410482131422092487a90af21b21be43a3822b13490926105820d04120b8c16a8a8113de0b341308f6f1ec21d1c1248f6c84c3082c104824704c2438c3a390e49333286c4cc914b04823e524d4c1010595046608c86410c72254c4d4806324aa04644d683e31376271c4f149cba10e42241249096938f06f41058209042618a43118a750c263fca4e0d37521c126c61058209136243e2314c20b041218a24ddc3ab140126c6897824921cd26b64a9820b041203c432086391353025435949a5859a27ba3c1c76914b504660319255075e005c012811701b204f408c8133200d046692a83af002e009408b80d90c8e18e437c952b026608247f4811724aa0ebc1d586470c8218e41058017041a00a4325930f1e7a269416681190cb212fc7ff84b30bb605f43c18fdb2012144c18289f6934b082c7fc82091fd21d1c4d0c2432009267e00b801f004a073406c802e8063083410783ad1d2200c41cd499b87a20ec492a499984a608f47c1411b875a005c1068209004a046c74849958baa4ec24c9c17f06792636323863924560ee437b8e9092cb26243678964930f07343d483bd24a9260638b87e492eb3cbca198f3a92d753745688ad90d9a2b7237ac6f51005259e9dd803a88c31c847d0439780060e5c23082a10e921dca06dc01b0022036a4b1c5ff08621e124aec3d129912566081946c92af0f6c08081ee92a318241ef925710c2123492847e18e464c9a331c6630fc125161d785d920fa2514910478f8f261e3c3264945a90a00646c5494187a2547238fc4312acd1c6e2fd87f907a61f8214dc71f0e36193214ac29505360e6a49fc33506624532199d0bf066642d249bc9df042627e249ac093011a00b2497c44d09d24bcc9ed4019813a012c00c4697a46607961be81e48d0f2f6ca7f84b48cc71a5c93d86bd0d0d002e331850f0015240e35e86990c99240627b85eb0a8d23fe2ea862091e306340cb84ae89271814249871b099d23b60278ded084a19cc3e4401980323caa3c8c0190f21180e00c860291c30064aa7479580321e5246ec0192209236e00c924c91af006473148a38032410a117c019045d1c7600c871c8e1b0064386489980323a8244ac0191c91218600c8e54821b0064086477380321dca41dc01914791f7600c946a8ef700646c0477780324a4236cc0190db11dc600c877082d700640b547758032514a3b6c0191b751bfe00c89a08d830064986468980321dd2343c0192571193600c864c805b0064016467d8f66144c6924675889a512cab4465b90062d8a32cc04900ea11bc21f85690af21082322c1f715dd03b600c81b3009203b231fc4f70a33172428c46378092107a317c50906b608ca316d25b17c9) (q (ReplayFast.packedGroup 6 0x2c1aa4019801600623eec00b12691e4600588f08f1f002c481429b80160a6a3c5c00b0f1d1dee00589508eef002c4a240ed801603b224cc00b093112be00584ae8eeb002c3c846038016180a3b8c00b2a091c7600588dc8e1b002c46d46d98016235a344c00b11451936005871c8c97002c386464780162262320c00b102918e600588948963002c430410d80160432217c00b0fb90b46005877a841b002c582420b80161dda104c00b0db105ae00587708237002c0b5411980161dd2018c00b107500b600586888053002c326401f805a002e1058209023203c400586470c72046c018801f041a3a4406780290e9a1bda018c37d070a00c208dc11b0416082408c80f10016007c1d688e90e9a3a4208dc119003e082c10480f10c8218e408d86ae8233002c320801f075a046400583e1006109d635290f2849338742d89436833f167c0f940258bb21872005c19f004a002a0cfc00b0962007a04cc2531f09005e1238f72801718e4105864b0412007c1d68e910d8a018c3c5800b07da0db40cf877d002e26649618248802f06f4311400b803e09d41058209002e0b447cc81b72116082c1048f9905a210bc8a790fd0c8218e43599391088211f423a9191234a466c005868d11224b6c04c81b12181261e1e4923a93071634094420d841a08249dc801e930351144c0916704823f024c0c25b04863e024bed165225209047df480d85d620324bdd2fd0b75259627c857f0ac9257e9dd956292a717843e4485790ae07ca49fc2f718e924e602281ab005a054c2b248318c861bea290c4950a4113ee27d926a8a530ef441841f186d61e7a0f2c1f103de167c0f2431b863614a249bc1d10eea383a495c161096924060ad81d88f8f0f243e341db83b63cb2117c3d5045d23ce4a68c1091d300a44c648e18ade240214ac00305291c8622987208b730b642dc40cd8fda0332437c3dd1301219e2fa904e891f1b842474847800639021a7c7ef069d0dce1b9938a902b073c75247db876228a23e3c2d910cd1eee1cf9136845f205411747a187ba3f6210cc1730431198e1e0886e8b730e9c72c4397812a163c24443558af20d540e981d1087a12bc016841b25b10cae30082f187620f4c035412189f2160438f406b8fe6198c178401793c6005c014c4b10049005e03589e302420eb400b802913de44c41e783970b71048603589e3075a048419589ed05ce24e2035c06b13c512c61dd84b0841f033c74c406b875a3a4436280630f761e843a6820b041a083c104806b0b4f169c1cd47a1875a1e841f583cd1422190431c820b041208ac21790e90d66094c04a8f848f770eb401281210f430b6c4a9478b841a083c3d583d307351e0e3d4951a8ecb0f741cd470787a64c62090c6470c72083410482a102423a4237cc591259118ae17595348c5351643c245af8b22188a217c20b0c5210bc8a78243235d10be11e825522d5009632086390416082401286af085e169e1f080f0885f1ea4018c031003d00961d883eb0b5e48d41e983b1004a10bc2d3862b1392263c0fc93bd14f918ae1e983cd0c8e19043928a11041627bc382822b22dd16be1d88025085e26dc4be86470c8218e432581f90b5d169e54085a70fce1fb48dd8a928b5f4ef453845a791d229d2012c0250c8e18e43b24025804a254a258c6eb1d2100962d38117004a10bc258862b0b5e25ea315c7fd188d12c62d3842f0962261c31581fb09ce26da315c117079e545c323864107a61c9431c864b13d626cc5388a7d01ce0b7c38290568b730f3c01845af83fa07ec4af45ab8b0a4b222d3c7ff0962149e2eb935b224d06562c381948963260c0fb89bd085f073c3d4899a881306c40de8564880f1c1c9e341199d22186c08c43538fd62c42195c3ad041600ec1e78e91006203cc08c42af8252174c88e40eb8bda1f4a071c5e5164d007e00f836d0c96038c1e983cd0c821e74075801f079e0df4107820906420abc195433386a6101c19990b8880f0cdc49f913e86a745fc49f90be8657082c10489ef045643648a6913f066a095c85a81ab1ee90abe07183cf055e27ba0cfca8d033e29d2075c0eb01c50b46105820921fa4c048c040eb879a284200fc0e3079e0f3431c864b041203ac00f87b10efa0b444e789f113ce0b54194c21321f10b4600f80e301d60f3c4f786390c961ec43be820b0456452c157c2d513c509863f48ace803f038c00f83d11379007e130895301c6098415783cf003e00941e8811501d6039c16d86390c9641640fb87810db6260a157c0e3079e27ba130c0e306fa0984a598a8c84c329d40fc86390c962a344c185e50db61e0413087c8850b099c96f413b908e4432075c76701d6001c07183d106fa04ec3e485e511e504ee3b380eb000e038c1e889bd14ea07ec4a9813b04c3191c31c8d8729221ff437d40eb81c6278c075952b151a03ac1e983cd079e0f444de81cb14220e9c3d282490c9619043ce8767077e082c00f802914022a4c4f782eb04ce5484142884d033e29d413081a914ce060c3c48879216e0abc85f42618bb60e341c584f90c5617dc25440eb87a60f341e783d101d62a0454683a7137a28440e58a01152627bc17587e90bea035a075c3d107a60f341e7826104920efc1c6838b01d62a344de832914ea28441688a92865320046d88dad28fe17e428e84aa85a3) (ReplayFast.packedGroup 6 0x2ec4df86d9033d151e07d881b11522a3c4a5894f07e20fdc93387090b9a056c46d85170a8e22ca454c0fb1296253c40d83f107ea298447492670e12173405488db0a8e22a425184db0d8a25443fe94828a8f17cc0e583f707e60fd445d88cd11e2151a4a7c5bf0b8228ca478c3f107e623c24a5c81b0be6072c0d383f107ee0fcc1fa8a7b14aa28ec93387090b9a171c46d815b0a2e22cc45d88cd0a8e23c676981eb00f637ca40dc5f303960fdc1fa87a511e249144a685bd119a206c4b489110f0e05fc0c1810f12f2282c72189d091e31ec43d285f30396203c75489690306252c4788a0292972de4506480f834e295447889fa81f7524440740f581f603d249dd4cf034603d607a801e901f203c36d893b1296251c4d5494b8b3a24ec4a588c716fe253c30a892c929f25144ce494b938a251e5bf894587a2191a49dc59d151e072c2f588c703f6251c478893a927b0f6c08681ee925b17244d848f18f4a0fc41fb83f50b921da4478480f892e1b6c2ce85eb127a1e9c4a2880f12592516384815b039629744a1c3f107ee0fd42df898e927b1b6c384815b0b3a17ac24b83f107ee0fcc4a185bf0a2e22cc45d8547128a24b40fd8183127925164768a94927b256c49e836b1b3d250e4a38a6311da07ec4d5480f8e12499c0d280c31319068e07d81a286ef17ac1fb83f31826206c4098377101d12c6258926a927329843f58a6292671b4c251492d934e5244855893309ce26e2258c4fd096124a62ee82f091db1824035488782364eba2e6c3bd0bca23b407180530986109433785288ad301d4aa98568833f0f440cf8bf08b3b069c53b454da6ee499c384801924ad069e2a681a70b9216743ff8a8e8b3b069c2de8904834f16743fc8a9510021ffc3f385cd14d215342e681a7110e269451548878be21e9c2a681a714562a3c54189b109ca135c5018955148e52444968989103624a40bf8787021e284a2cec1a714562414311856d0b3a17544a285d9110e175c311856d12962944525871b0fc61e943c389391036250c2f98960929717544a285d9110e175c311856d09ae136454a871b07a61f8c3c38a87129e20ac3d289b90be6206a4a2c5cd14da28dc26b87e314c916762ec85d5110e17342ce85f10bea28dc4d784d9129516764a2817f130a15341fb83f107ea1e9c2ce88b70a2e057c4b9881b0f0e153428385cd1336043c50149738b9a29a24a2c5cd131229a2443c1c912e61364496454d8a9a297454a85d32791206e1fb83f3103515362a686db14b915362a68984909b17e430f454d8a9a1f2c52e884d0ba616349e181c90f4e0fdc1fa87e70ffe200454785d10752221c48d9329128915362e6948525e205fc52e8a69142634242f8854d0fce204c4928b10929720944a549898f4e17c44b44961904a269a49cc4d909ca29022e6c5870b9923a636d8a328b9b17dc01285cc909b24e44df45cd8b9a4ca40d3898503ee0bb44e18d3f1311173699485cd109a238c52881a709ae28ba426c62310021fe454545cd8b9a188c4008a828b9b17dc99485cd125a213230fc5d70ffe187a426d329034e21344aa8825131121363d385f511d2248c42683cb0bea17dc96486230b421f9c3e893c70f0e1c0c2b29075282924b60e481cb125a20944b045cd8b7a187c3ff85cd1316173c52549c383ee34fc4dc496987ee0fcc4b449c18ada4ca24ded257098e4f3a4ddc7e7292d25962fb8964936f12344a484f903a607444db8199087a4f8a4dbc20b003e106c29849b3809e48f24d8c3f107ee368c4d6c76925d526962b88a68903723a440d499f8e122a3a4cdca5d14d217c43e587a7034e0fc41fb83f307ea1e7c50987890a8a22f445a88850a2e0724775815b130a0d04a0c4991883e10740089552931f1f3c28b498d82ca1c32494c7a707ee0fd42f88929162126264d184d7134d25fe218890a8bd3168438f41a7834e255441285e892d323a445e85468b17246445584a2834f267ca598a8f022e25a40e483a90bd217f42c585910c46517c98b87e7100216842d18989133617c454184df146e069c9a68f1303ea3b9a2c5c5e90bfa162c52e496f90024eb22f4c5e9137d25a62f489bf0eee26122f4c5e90bae1be22a6c3f707e61e242a6470f88621c3c78949398bea2a522f4c59105da2a3c2c893290bf224e44c785e9133e1e942c881cb07ee0fd430e858b0b7a17644668885131a244449189a507460ea44b7897f132221545678968934b26246e38a56933f164447145e98b22188c3fc85910bd218742d185a10be617d43118a6d08624d34789890b0ac604140cd936e931f24e42c885f92592162c31185bd0bb2263c2fa87f91337294454584df12b5263e3d281cb07ee0fd44668911131a263c49684df12fd263e1d481f71b8e253a4c6ca3312e60ea44c4c7a507ee0fd42e488cd122225124a8ca5702e225fa4a2ca831b8e291a4a0c7970acd050e04a814292731644a2b49378922082a2e6c5d10b9a25ca49ac6cd170d240e3fc861e91e345b42ce46598d3a196244ec89d13810ade1e0822b05b60ada474c3f507ee221246ec07b121d236e0b2849891af33146a387691ad1228e1d7894091330ef4963406b87a60ec42f0806a912b17241b2886185d6481a41dc5f927ad002e0058938902b002c49b406b801601aa178c00b05e10cae005832a86ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c66fd809f07360c5444f85290c6a20c23b0c0310ffe190459588d91aad190601885e50f520f442cecbf1034a181c62286408b2f4c0ca3f4249803a10fa083ce1b1c3a0924ab8893681a3034400f40319ac2167459585970ec2167459583ad27ba061c4a183cf12de00c44aa8131026e041c4a881f705ce302a083c3cf12de0eb4a08885504d24f740c3879f0bfa362ca428e7b2a6e041c0d68f430db2035402787d30a6a23a47e9495585ce253a018d41110aa1b6c893803111d21c040db8125026e04447a8494f9abe483c6744761965616742cb8d570ec22cac4a181f5129d25461738bac928716744a18b2a929f07ec0fe8b44929707f45d7494385b6324a3b0cd57116e251446c8b2a86a30d443b09420821b0f6c13483b9116e215c49e810d0db2415491948578316059442b459d8b3a358249cc6352825237e03881a88b3b167449c88de8b3b07d42ce48cf9cf60fb23e9d0a529bd16762ce88cf0baa4bdc46f87d3127324e459547d38b3a233c2ea81cf0bfa0f44a428f4d101e062c3e9892d0042123499485bb0b1a14149bf8557107524b62c8945e919f237c595892d1272167440088df03aa2cac1e894852a723424a6180df119e23a43808623027206cc7a0493983ee3032496cd5d125a2caa46fc59d11be24e45d7893b90ee420c89383f716fe48ac061934702ca007c2ea85f926521be431c8785037606e435a80811ec924e65d7859d11be07d4a5b86db10ee0fdc3e988e9224e05940b683af07ee420c43b85d90db607341e785f90c721be41a080210d6a24e406e826f01420e6c2dd87630a0924e636d870128221f048d5918d037606dc6c1805908ba4c4a46fc59d1272237c4078baf224e059484188770db617542fc9357091a1be43e9873f0042155c7e74939975e167459593571aba24b626f8d2891bf1ddc5d7459d9aae2cac0fd8c0d03ea16721f8c7ab0c1213ec1f8459d8b3a355a2efc88f0b8f4d0c46f459d965607f45d78b2b03f6303459581fb125a16742e389470bbe2caa2cec3d10b3a200c941459d87a218249bb8f4d03161674499c0d324e91676595859d0bbf324c2ef8d28925b233460648f1a4b6368a3bdc5e30f561dea474ccc10ed2350a3afc7ab091a4adc302875f0b75171e3f185c691b307ec60648cf919e02c40578b54919f31340568b92919b0f4445b8646917305bc0e148b782da0344a6d40d981b2206a459c159003d22a63148db481d303a446748a381d22362442c51d24d50d0e1e783ad04d20d0ca08481b9b5a511c94d428d84ce0b5c146480f8ff2525a403c3a71ba51f4e6ae87e91ac51f3e20085148e1f0434a2a460385d63b122efc90918bd171e3f58d628b3b1fbc6ae459785c2317a2cac2db05c230a21fcc3df0f52073c1d883f90fe635dc05193a1100d162ea60823300fa51b2278c4f10735151e2f28bf68a8b175441644b187a21ea430388a3113248ca219c7f9250d0fde400840c87eb1264a9e40e981d216740fe81f9137e20944aa43f387621fcc3e241a78b06069a1f8c41908360a6c25893a6834f176c4db40e9834e03a453b437789f2258c246943700324b121b8c69106e21aba168c43909010a463d481cd0bca12342dd850109fe0ef4218843b087a0b4414880d301c649c40b7866d0f01034e06180d3003d0dc633386650a51079621e9566830b10cc10440e98c2203a20b8c7d10fa61e1c381870e81eb099c4c340e981ea26141bb859d02e229a407481e503f62552074c3f1075e1fac1b885c307ea0fdc2f687a70396221449193c70e06233448880e92442077c2d180cb148e061426a8f1313a50fc60ad85c30bda1e9c1fb83f529220dc40f481cb119a151c48888e9030a0fc46dc859487e3524426180531ca2524421282c713b619bc06582a486e3170c1f883f529220dc4a6d80a9019603141f94371a922170c1f883f506e202a402580cb07e702ec30189a7132e1b4c2c5818486e352444b092730bbe056c3f585ed0f4e0fcc41289ab0a8a151c26a88b706e2016448b84311d9237320b8c985133e03d453483770f4e16742f6815b130a05c469f859594ba26fc0e589428a8f0fdc1fa85c90f9e15161f883f70b92145a21ac0e30bca4e54294437781ea0ddc4c2432b8bca0caa07dc5e501f50dde5348a950b3a07940fd895505e2524454184db148d0bc61e987f72505079669f89be81f7181417840f5930a03ec07a859d12aa137452340f58db603ec2a380f524ce1c242e681a5017605940f28377086a22a44d544358e12499c46d808902b602a41f883f707ea145c45c88ab0a8a269c25184db09aa1b144dc89a301fe520c21a9575090515163849267017606944c643778e1205940ad81a5034e0fc41fb83f314aa26d428b854d127622cc53f8a0f117617c43c4854483cb069c4a78a550b8e28ea07ac1a701ea16f42ca85971d5249144078a7a81eb069c1f883f707e6206c0ad816d02ca07944e28a7b14c203d449d851724ae285c4598a9911761e2460941e5903605940b6815b07e20fdc1fa87a506ee145c45988b9117622ac0f280a9019623c44d38933132d23c605d88a981ea1b64a3641e582de05940b681a7115226d44fd81e5125a06b43f38f16915305940b683f311c205fc4df81e581ea07921bbc1a714aa26ac07a893b24ae283449c8a630f120dda40dd4db018a) (ReplayFast.packedGroup 6 0xbba159c2eb16da0acc3ea4a3d81ca052251dc8dd099d28de4009538946b1d443a98d7b264528ce1c0826f1bf528be94092b50ea928b62c28e948ef30eec3e4877929bd0aa616382a886270c4ca6f4a2ba3be479c2a090c288c34c1c3b58460945312243498480901b0e8c4064a258d9e0d3c9a18a14943f200c2064a1b84de007a2cdc59b0a911aa64889449122d14b61d885dd29961f1437186d70ede1aa4016436786ce14b2494c6051251285e12991288b3b1ea42f2859c942b0b8c1454a13923e2842505c7110ea51c4e08093b312ad1a6e07f8a0a8687255c34d85ad02020f6c0e787c1251a0d0c03e8713272d28465888bea941f084c17186cf21e92836171821321e9282e045814894132f343698c1c940f03dc07e801e940b3334a408c389407084c5e74a01820a1c64a2749ff828e052402180e085730f0415c49d385b2261a15cc22b05711f0e1d4896882e30f140b844d38456084c874416b8f5217fc4e9875b0b7605ac325843b09a51bae3fe83b10f861bac153941b054527ee2ff84311e2639dc99189fa93fb135402c49fb8b620394881878293f31b448e849f78da635ca4fac1fb156127ce1e487a72a8127c605880af16b51aa632586a893df0e2441949ed8fc62f024f5cb4129022b7a4c4c3a907462d0a3d7c6cd0da22f4208dc7a9131212542ee81cd0f5e10ec21e802d02351aa6354875292d31fa4aa3458183a25492084c10912d10dde2c0837687eb00541fa478f8aae1e3a4f1c9e31d6d26260e6952687e3073c1f848b986da22e2258c825096113ee3d684fa8df3176437c456988de15a23c9ccff09c234ca34bc17915a110d62ff8988876f1e9c34b416b876e05ac3e2411b823610d234bc26702770e940e482eb0275089e63486cd18dd038e91983890f261a5a028c22700a2013407149d38bfe274c90b478fa66a1e3a4f3c3cf04d20794ab3896724391d2613487491c11276603189d91c1d25461e2895093cb15840cd8eec93c72a6c9f083490acd27864db85ff15364f841a4856a93bf0124212495187922b823efc7df12a11ebe3d7940a93bb4a7c68082a28a63176c20c853093b71eb42178ae28e3f0f7438f46bd8d7a1a3c3a387248e9308943a482a28deb1bb437a49d98d8a2cb24eac20b038d274e3d485dd129125060cd89408e531eac39449d185ce0b6c64e49cf8b3e4dc24e6c38f02b21b024e4c487090219a497046b78c6a1ada4e3c36d29ed069e2ff81a6927f10c49fa41a1834224fa44ec89d21e2450c121919c938b53e415349c38092214a4dfc269075a505c93742018c6208022d9c5b50b65259e2638966937342a415249b7a50a5304a1e8233299a3b024dac2a70ce20a822d9c5b329620e6a2dbc5b71e26008238fc5890e3d1ef6a4e87bc86df0dbc21749b188fe012424349af932e18e24d5c5a11b91269e26e8b9887b30f6460f49a595660a924d1c4dd1a75267e0249438933b138459b499b897a15524cbc1d1271d263e024805303811d963d582690ec9079e1dc801f01a2079a4c6c3b901a21b040f3c16d03cd262e94f86691ec92626a1a856a930b0be463a49738332063c4b946df8dbe40ec29443d987b2301a084c4e70211121621c848492e70344933400f8b42003a4aacaef1b462c82370cb21167a1da457740298de61b84014494386ea0584242486f9fba559a3c9c5a3014d1e0e7ee856a8e2f134cab346f181820f760cc86f081a3030406841e38b1239c20bcc3dd03f2078c0bc8aac87bb34fc56381e383f607f469f8b4902f305e40f187e727e1078e0bc860b03c64fc411c83dd04722154a0883cf116e09a40e6870924ce1e0c0b281ad037652d4060801f0d4310f42b343dda566200a1ecc76917c5078e4a18547167a05e44a183d9167e05e442a83b91286078c69f83d9164245e456383dd1222368c57743dd879608e4a0883cf04d2212c48f8be5278e1e1c38193270076382407286a103da05fc2b381bb26462fc21ecc2690c020f7438b886f07b21e4c70446f1831e007a309c0c1054105e64aa86130fce0ee469f86db116e41ec4b981790816179438487fb0f8a520ca9d94d107da1bc411a81bb036e1abc88f440b967a1fbc59b41799a7e25544b983b90fce41ec45b86db0c2607ec0bc89850bca1c2493393630f8a0594060950307da007c0dd81b7035a159c03d840a930b307c3f78c1a92e7151c414896303f61fae59f87eb1679258e61087eb183d25561dc86db116e255491589630a8e1b6c2e6870902ca499c06088b7003e27a42c487dd05a1258e4a18963245625a68598b1692c71b6c4a18b2115d2250c4148b3f12862cf469f8943158e0f1c2f7922b15de368c488891f12c2554402c49618b1205c24adc18f02ca070a0bcc179114e0ee44aad2450ff605bc1b6835f1f9a16842cf80c1003e06640df80750ad61f64710489f8b12227a4a8c6c10735250e0fd922b1a7e24de26e8c0091ab07ec610489f803e1f7446a47ed8fda2d043f78b3a8fdb1fac3f68b388ec30f445184099813243a215dc22b05ba1c1415d80cc8c8300c43ff8b2b0b2a252c6ab459580620ec459585e50c82491493987090152056c3b094cb20f61b1444f948b17ee24142ca893703f632fc62e947719cd24de5f38bc928ee2f7244fc031165619043b08527113d23661f685f90376187a44fc8d916c5)) (q (ReplayFast.packedGroup 6 0x12cc0478055037e071c19083910aa5101e00c81c485d3099c16c85c7069d069e4888919110221941748e33051d020e0418406820717fc0818399034d29f606788ef041d29ee047801e94f31b3c1d38a3e8927033c15240f58e0a03d2055c5ff0f521784055849294ef17fc5864a75819e23ba538cc7314db1ba45ea81f903f62d9c574894d140b48b41c3836d2065274e5888c7692b32d9c0fe8ae891a712bc0a5482b8c7a53b23bdc70504ce274a3b1ca0519691ba641286e88e231e2465346e98dd24b34577470d8ec60bea374d2cd0dd207f45ba46e9a59a251c26e8cb4833f06c40db819e8c970ebc469877a8b6f03c45818f768147495c30483df1bca028c9118dd689730fc425c42d785ae0b7c63344198ade2e921fac20927ad0dde3c48afa824315e401083770241040e2bc82090b6d038e0818607105625641be818b032212641fa80e30e19083e06786ed0dd2083a104c711091a13ec325820908324b4a535c0cd19ea2c445d64a6797a6040c3038959031606443c284af274e050ca2c4a6380864cf23e7c7670f9d29762e285bf174929560bf88bf8f122c4445f8810949b2c945888af49257033c376892b041d282ea4889530dfa43d24eac58313a90bfe2e887a5073e02cc50594811222246c440881705fd28763c881ef095d282e36980b327ca52024f7c58307cd254e1d795289167023c0db88b285134db414449399006172a187cda30ed2057c18748a18742099c44782130d9e4b8a43ac86309f600a2422c9390a091f364328919111d1de60c1940110f11dbe0c695068487090c7b8912f049e439a329c56b143918be1bf815884b7005400881a8848718bc121825b1f0518be8b482411f89095e317865304ae09647e046539f3e096c8e7462fa20e44ac1318f6e8ad7115c23184651f4902465e5821317bd022e048808b003d101e135801e877718bc1ab42a9820a19341674219a5020aa2016c02d0cc6086219fc08905a3162416843238bfe0f742b54219805a194c10c83ed06da172a10cc953080e0db4016922d070e0f4442a83bb030e0c8c1978219010633bc6b28c97182a355c38282dd04560cfa041c35f0106022408c4083817a0d7c1ee89b701060462191c3bb0f7e39141918325053a059c135801f01122952375c07d0389101e01683bb030e101c371c269079e04143e0921d00e60522203c6e301521f9c4a984071aca209401683bb030e254c5268cc5192e30541d08705290e299c491826510861bac83b8d468dd717743bc4407904a1f9c01683bb030e359414e86c519de331464b8c1505d61c1416e83652a6a101c6ab86a3007a26dc04a90ae8dc735944778d2d09ae343a331c7fd07da27bc3754653819e2282016c02d0cc614b63fe897887af51bc0df42b98e3200aa09dd237057100b66318cc502761774a3e8663073e194c3fe83b107da42ac4199131121a532c0c38b47292a0d8c1df86c5176a0f5c3d3802d05d6325c69682670166084c3c6402d8ffa1774a6586d707621f14016876f0dc631e410982d521fa14b43258a0b21ee03bc3e690fa87af0e7c6798c1919361e2c175826704260b5471f888285ef03dca6941ef85ee05a4a16413b8cc607bc3fe83b107da42ac4199131121a061c1b183bf198a2ed41eb8c970f4e099c6778d47027634b21ebc39f19e6352c69882eb0426211213bc997095d07be33185e5077a1c24933815b01521ff41f694cb2262061c1b186c5198a325c1cf8cef05d6298c43a88652795068e13b8bd6833b0f5c0d181ef033a051a331cd6518c6198c91a87e707624c2c0c3885505c6254c662821319de0f1442a8cc505d60e7c3d38363079e20940828c1510d640e40e581eb2a6a427c6ab81b1031e06640a0921d095e099469686d12951254e4868d6a90d74d1c58181408cc7318c64b886b06da0fb43f383b107ca0f440b18d9f1ad633bc60a8663246e521a435cc63192e3314412839f14d60dac486826705b20d8c1d88a6d05d608ac43586631832220c52e89b71cd121ae109839f10d62304438828906121b14368876712a634b2536ca6b06d633ba535c3b11b3e061c1f283ed07a21f9c6318c9704ce35ac3828cc5073e299a534c0950b1e071a533c7a7182a33bc0e593c7079652aa52dc9f31245217e13382d910bd1e2e64d822b19e50fe61fc9256833b06742574729883612ca249c48d132e17fc49087850f1e10f452d40ab8c0217843d4848d274e1e144cb8493087a12bc25b8a6f05361e2c27f80ab0e51299630281052511021e220808694c7084c1834a5b895e4faa028c3bd0bca524c02844818b1212024c3c987011e296a530c0951c212116886815f1089297e10581c094bb52e43cf8eae91e709a4479444984d21122493c14104d603fc00f433f8bea0f240c187892a620cfc49383792491289e082954c930f20ac4ac83890316064436c811928a1217e42f89870152289a52dc9590206062c0c8811902811c4e13282cc889311241ed871294b30ee452bc76d116e032c0ef826b02ca007c52ac0ff02812946044801e949f02a47e6408381fe020a526ca491769292e0b38173003d2926933870911b6291e0449308880b1794922947d290610146c3426b84d65142522c3a905dd10c621893230b552146588885110f1222608c88890295290e7a394809483155c2824a3f8e0a) (q (ReplayFast.packedGroup 6 0x40ba20cc82508324b3c0fe8d3f16560f4459f860703e605fc45f8afa8833106441280f70a2e4b3c1e8860703e605fc26e8ab1117e2a8228bc3d1173a181c96781f314aa2dea20ccd3f175d07a61748bc081ef299c0f481fd1642299c0f481fd01ee29cc59584f70ade0fe4374815f0a322cf207bc1e903fa299c07b8b2103fa15bc69f8b2a81ef07a40fe8a6701ee2c820bbcae5259e2c9457a8a5b149903de07b81e903fa072453390ab1a7e2cac27b81f50dd2057c28c89eb16822bac967817715f903de0f481fd0392299c02a80f701d62bb45928b1f1a7e2cac0fa92cf15ca1eec57a40f783d207f40e48a67083234fc59584f703ea4b3c374815f0a3227ac59c8b4115d61eec07b4419a59e145a0f4ca6703d2106455384e70fc62e8a20cc1e914ce1f8c9bb817f24ae03945398e2511da00c40fa86e90aea368c4888869117620443c38dd70e061cdc5558a9d153e2a8416c83c1268107a60f48ba91a7e2e7c20c8b531a7e2e7c1e885ed00aa2dbc30381f5259e07cc5b08b7d02fe2c443c48923124a27cc409859a83d3299c0f492cf1a7e42ac01883d117821ba430381f302fe0ba440888bd1026244c4928da30a5a2e0a0f4cd3f175e4b3c69f8a670a2e07d437481e90aea368c488891f14d62c445af45759776139c55741e99562139c0f445179a7e0f440e780550f5217841d881f50c0e251424692510b76004c282870d0c8640f2245c15f1246210c45a94d520ee145c24580a9080212ca2b9c56f0c7d05de4f98ef480ab0bf442a86e900aa0eac1b6922d030e0e1c0bb405580aa16f49228a5c8a5b2ec45888bc285d31e245c0405585fa1ba402a41e9977a07f459d40eb96a607f4569405585fa215402a853b14da0eac0f480eb25f6061c3cf8bcf05aa30845f5822b0f123acc8a640eb83d2306c0f480eb0a5a2f3c17e885514da0ba427080a911de0162296c9f502de536c92285a30b3e231c453836d05fa182c42a80550f4614ec5bc8729117206fc70a859281d70bf437480eb03d21fec60f40eb85fa1ba40f480eb0a5a307a075c1e901d61fac60f40eb83d20db44fa82fd10aa01542b98a6d135e0eac2ba80ea8ae714ec2b6857325522864920457583d2306c2ba81e909b6300460384e11bbe0162075c60b10063074611907b0e0a03ac5f6457585fa215402a84f70bd629b41d581e91692308460d83a509b62b3c38284e11802248c02c88b5012a217c362857493eb07a42a949af85fa1ba44d749eb96ba07f456e49af979e07a69a881e892c707e45ad494d814e04ec07e8901895e519c00f41e9940a0eac0f4836d10aa48b40c38387129a24040bbc2fd00aa14ec0bb83d704b64fb24a6c2fd00aa07e43f6490183f22e923f6cbc10ed62e023e7c1d109fa02aa2bac5e10f921f3c2ba47eb86da367a3b5c183117d1cde2738bb88e632bfc0fe8b84844f089c62a472da7764e5c34a84868d3f4eec34f93968e533f344638f3128f606a213dd1bf1faa091c8b9424fa2963e5412791aa81ef07f457e40bf84f62e1a053c26f01ee124405f80a68d3f1a7c2b347219db6052236ac5ff091a26ba230d30708c21dac39086d48d2f113c8f744d189a246922e3c07d272d134650b8fbe8827286c90e440b9da2102c396873123f9102e902873723fd022e209808b096a4f6424140bb8bb6123407f80f9095e1ca400f40ab8f5618142684083980a0d3c5e340558dd2015404180bb0a5a00c44a680aa81772814055cc0d03f22eba041c0550dd230340fc8083175e182c4bc926506da28c2041cc0d03f21fec5d74055875629c4374805506da102c97d85c7015614b44bc816307ca0e2c1c680830fce02ec0fc83c717820f245ad85ef0b820e9ca4086d312220bbc425891f0e062f943c389fb13f90f260fc8bbe815707ec97d86970fd607e4052869702de3f3405483ab06da4bec0fc81fb02f20f243d383c703961fb40558ada8fdb07ec59e43c9878e072c4fa8adf02de3f3413380a907911a5e0fc87fb0149171e97d836d075629c437486970a5a25e40b183e5077e020c4b1836d01762d246108bcf0f4e07241b685c10756099c05983a5183e52042e3891a8d2f1ba40bc8bcf14e21ba497d869712c6307c4848ac68d2f1fec2a9440b893207e4205836d0176136c5dc440b893207ec0fc83c703960db41d58179081624043fd816f1f9a1fb4054869716762ce456c87a701551a5e0fd86969203136c555440b814a0db46cf840b02f20f1c0e583ab02de3f34054869716722b643d280ab84ce02aa34bc179167a0ba456d45c7902e2404055449989b6306a055c0ab29010f265a089eb0f4a02ae1d386d3034d02960fd8aac81070d7c052808f0112020a02aca71015607e40fd805507922e641b680bb162d0f260fd81f906be0f244bc813b014a03fc07c8a7a8793231c556405583f607e49a8805517320db43fd80bb0791015602a836d0c1640da02ac055118e07ec7ce43c9962a2c645528697149e0ba209dc149028e022425740bb86be05bc7e680bb018a12641ee8089037d02ae37485c718020db41af83ab01562942075c3c9027603aa528c36d0c164d4481b805587560db43d480548b8f30044638553aab22b1a1c8cac903fa2d2a190c08f14a102ae4bc83e5071202940478089003e12bca284055891a0d7c2f080ab01fe03e4257801f1496) (ReplayFast.packedGroup 6 0x525410982e321e216245c686b504e90d3e0a1806b8116028c035949105a2035e2cd8c0080d7022c05180d70c0201ac24c8c0081af028c045834f0932035a1a7c36b0336298460d84e117f1035e02a80a317c60e7c1d88c0118422d246038c1b17d617842f681c902be0bac06b8bd52616525450182e30a364e02045c0a300aa022c2e0870f069e1cc42f7885f05e22de445388bb09aa0164aa680e5117a23a46a18095029602a4aa680e5290224644558911123e212c36981cb0c121664251850b1ac633ac4338be5066a510a45ed4811222212c0e5887910ae339245dcd611a9e35d43b58cf6914f229ca40891109aa212c02c954d01ca330443c8ca6914f32f46618cd10ed632a242fc0550e1e022c39881f916ea17bc0e585c1177e2e945d7885789ee1822398c34f0e1e022c05180550ef60bc45bc8c1f2902244448f83f398422844606434f8e1e022c24b80550dfa0d3c1f9870112a61cc46b788119a9a1b4c3f6c7690f77084c89a47318e1e0d3c1f9808b0da2015410982e314150fce045805507e51826a4089110f4a2314304470f8116028c02a83b10f76522c3fe93c51066061c1f6952d077e1c3c268c709037606dc268470f80aa1c3c1db81f90e610ede5a48c0718422f541db8bea8e1f2f8c0fc870e8f77028c045834f0932136c6ae80fb1ae235343b58b7919e90fce26d8cc8869f0d3c10384db01150d3e04580a30931022e051808b29220d3c1788b79180234a41f98d22869f022ca48834f1a5201543dd94911a46524469c8d330ae6056ca6d87eb815228923ddd49119690d3e04580a329220d3c5bc87eb0f76348a3f5d4911a511eee07d949107e734ec3b58ce0869f5244600408b814601541f9808b0ef6050c1e481f90bde2e645d28da31222212c48f834f06d655241e681870fee0dfc5e08dbf07961f4407287870ede04ea1a7c7310f9627b20a1c0550915022e1f980a300aa1dec0fc83f300aa028c3bd848b07921eec1b58b9917722e945d784e1069e15cc5c6891102b6025445d81bf02fe065c0c6879111c2050c21380f90116007a3ddc3c903f21e941cf81cb17322ee43988b81069e0f0c17589111102099c5328b668ef72f8c6038c0d1692307c39bc15f0ae50fce05183f321562e640fc8c0087e70ec402a83f309161cdc1e98d9f0fe60dac91a952d1dc607e4269cb8109a62d9a39bc1f9030e1cc65d287ed175d122e0fc8b7487e729741d880a300aa30045f18c07181a306c5a485e1091630841e98d9f0fe60fcc1b58da7246a2fac5018ee317aa1ca611590e8891713dc2458ecd16222f5490a8bea8e1f2ddc5b78b710ed62daa36cc7191e0d0c261cf8213061118fe9dd90ae8c5f028c60f4609935a52022cdc4d517f10b46384926711b60224a3e85cd05a1164e3678d328a971b3c69e452d96221d9c8da430986ca0c2228dc1bb21e1145e3b48da325d2146a041c055069e1ee4041876917c1104607c80ff0176082c208858f09fa4a2a1fcc1c5037e163c0be43f185d60d94a0e42c5929a07be0c681ee8537028c56342098292051c0448a1d1401064e11d878f2869041e109911681d34d2407440e3814601545f140a380aa038c412810701461b6c3f1894501be064c4f481750126015a0c9c107104a1f8c07180a30b1e27a202bc4150a6a435c02b40aba54e25da051c10707be18243d580e3039e01542ed83f91c4a51841f880ab09f61f8c4a280a3058a05d46bb839b07c6064c29a81c712da010c7364193820e073c30480e309f651846bb83df0f56015471285db01560b14051839b07c6241c24683f10b1e26f426485db00aa0a6ca3f86650b6d06160c994e6820f209407181070db634fc4a58b2a820f041c36d80e2820f041c0c2859309ba07f45a84185830a07f42964185820e269c4128aac820f166c0fe8b5b0b3607f40c285172156166c071882509c61ba41cf8107259e170c1e885db0bd6073c17486110c0e123410484c9128a07cc213841b02fe51fc2a586c51c9a22f2083c1cf020e181c10441858c5e166a083c1cf171e181c24684fb09920614083462f83fa2f022cdc52d0b27209456d452d904a2cfc3748825155a14b40e488251622248c4f9857583ea2ba2296d2cf15f5041e2c781068a2f038c36d85170bd6209429683d10c0e07d496792330e6203940fe8acd15f21dec570452d8a2e17ac41283d10c0e07d4967923315422e145a78cf516be039407ac2e501e9145e28b81c9104a07d437483a103fa0bac2f58b3f15d22cdc06b8ada8a2f209439b8aac896301545ba441989fa4f3217fcc8904ce314a0bbc26701ef072417f40eb86ca1f52071c0eb01ee251c071817681ef038c25880f708322c8428b8d4f1a46242462c4517896207d407b841901d6038c59085170a5a309c6418c8d29022444967891f13a5145e6a98c5b1a4e242464744b181c603ac25880f70832145c296cd3f0b29145e37492cf0a2e137469c8da31222247c5888ce08a2f2bec58889231226368c59e43db96fe0f6c0c5870f0db10f6e1ed893d03e6059442b85a90c5d12c607b80e313462cfa20cc4b101d503de4a380ea81c7038c075c0eb104a03dc0bbc7e3021103ae07b882501be015420c80eb0a2e07240fe8aed1a7e2cac0fa81768a2f2e445d48aa7016234fc2738b9f174607d45b08909174e4b3c3fe82e90f3e)))) (q (q (ReplayFast.packedGroup 6 0x2e641048b6704ce0b5406283f103de2e02104c1050411093603586db096101560b8805700d61b6c02a83b10ffa522c486818707da54b41b1834f16e905c602b81f900d61b6c5dc806b0db613845c640d780d61b6c5df40c38d4a411a02bc05700d61b6c14d405780d6015406180950b1e55340a5820706d60e9402b861114a5030e06187e301ad040e1b589ee81af028c03586db1692072406b80c3014601545f1806b020605c461083f317d6280449189f317a905c60f780c480af087c9a390a100ad03ee1268bf8818701ac36d80a30186154a071c7dd2472007a062c0bb0275030e0518c1b018a030c071806b0db6028c60f82e3169222845ea40c5818a24a403540c58146306c06180c481a7118402c40c380aa030c082886a8187038c03580a30185031606280e300d61b6c05180d3183e2d243e38bd481a72d345ec8c2305b22282062c06b0bba0ec407180a300aa525460d80c394060b8c061858f0c2243c2061cbf90d6a0934879408b8da22832035c06b18b2034c061806b0116258c5bc82f12922314c6368c3f09aa1dac62580c518bd030e06180d3811601ac0fd8ada818701ac63380c3292201ac26d8c528187022c0fc806b16b5020e041930a8117028c5e7806b8146022c60381fb00d62c84045c0a300aa030c07d808b01a60cfc18682ff0916368c488891f03f60ebc0518b7917d605c49e28c2082e317b42c48170861b0cfc02a806b01462bbc186839f0ed22b1c0e58da3122e21cc48887a507922ba413383c711020bac1c843c9873e0ebc9858b7906c6522457d40d381f601ac051805500620f24203848b05fe15cc0fd815b09ba034a245c1fb183d101e1e480fb00d600c42b785eb00aa16fc0518b3d15de15cc0ad8bf10bc62b1c0e58857162d0f2607d806b0062015405183c903f61dea1e4c0a300aa2bbc144857302be2ab2045c08b03f601ac59b83c9080e01ac19f81090fd649d2203c05500d62bba1e4c08b03f60c321cec1650ebd0c3607d806b1679022e0518c1b01460cfc186805517c603ec38083af2a52022c51293390df90c3607d862e8537028c2a940fb80d6028c02a83b101f61ff4855829b24ce103483d947b04660c340fd805500a22f8c5018bd50e522faa186caef24ce1ff41d8870920f6520c36280a902b610345748cdb15f50a6e14d81fb053601ac7ce429b81f60a6c05190ab126d03ee05180fb061a07ec60d430d89ce03ea143c2870d8a0de4186852885ff07ec5f140fb80d62cdc17f80fb05fe015403580c301462b1c57780510c220e74595858904260b8c878439d967e1dac1c8cb7915f50a6e035829a8187028c02c84e30185034e9b08c00818701ac585806b067e028c02a8391073a2b1c57786e5075e2cf44aa891118c2247c2f18b7f24ea030c3f19221167e056c0b28be50a3215cc069878709ea2cac1dbc43d06450e76035899c872301ac26a899d21562c5a19fc2ff0146556a17fc06b01464142168cac916821dac57e4289872207ec0fc8aae84f709ec80182831fe109ee8908823233d09d620381c6840f0254203897082870254aa6814b013a0384025804f03823a5412d408b84ea307a041c381094501ae30881430fc6081c03580550e02020ca4886fd12a6022c13d88111a6509ee36784db0fda348a13acc1b1406301c36787692269022e02a8cc909b632d2041c0550146022c1038275010607e42e18bb9076e13841b5819b14c22e32041c3a70b86306c5a48a030106301c367815f122e1da4171887327fe0a22103c1430fc601ac10394911ade136c69c4207814601ac826414387921e94045827b02865244062839d073e0b440e58b790146081c1e589fd19c2348c1758da31222220450082fe818b02542c4954d0296027406283dd0382236c19f8439084a1aac24343c980d6050c0458b79292234e402a895309aa345c04a85892a9a294c1d2c0790e590e76168806b0286524404585ef00aa333c65a87630796244426a891f12c232ba168c14316f25244035808b0146307c60094811222247c6108beb0bda13541e2896117f1050e03594bb04f6022c05182d106d6066c1e68187275629841bf839d07020d6c3c383a502860f240fc877f178218b43dc4143814601ac13d82d1079a022c0cd836b275629840c3838102860e96a5d80550e022f8c02c8c1f00aa2d246038a0304061da40af8c010a2e529422193d31536446a168c06b01460b441d283c9297607e41dbc39f0efe2e0418492610f710e96051806b02860b4213dc06b0116028c02a860b04f652441d78a1f0dfa200c83d8953074a0edc10991390da6164a1dbc60b10060edc04a85891d6e25f21dbc60b10061ad4109913300b21a946b743a58c16200c37e80a300aa13b4904858900b21384664427b80d6182c401954900aa01ac3058803074a122c38083b7042609ea1dbc1f90efe0f2213dd13d1efa2c0c13d43a580d6182c40180a32a920b4602a8b4917c60e9460f821328e60c3c603406b814601541d8806b2156522c3fe93c51066061c1f6952d077e0d8c268827505a207e41a7c39f09a62e045b38bc104520bac13382d50f4e220a168c3b7180109d62458be280d701ac045949105a209d426d84d51a2909d6a488792840f34ec26a8d1880d701ac103808b00d60d3c0fc827509b62e62251c105225909d602a85e10762) (q (ReplayFast.packedGroup 6 0x47ac0904179891a17e42dd817594821cfa090c055296e35a2088c0550b9503769b18174819b0154066812101ba1f8c08840dd875e07343d492670e1206943fe80dd1b0e41ec04f831507360f4c9ab8055166a306464d878b19e6039c14d412180aa20a42a38111a6ae35b2066c2fd02221b6c066812102f205ec6a9417980aa1b6c0ba87db1a95033602a86db05fa05e437e80cd02f635b46118c6f194234f46b990830da2039c37c87a306820164201905a82f7015437e86db296e34ac6978c171932319438088d701ce02c481487a320d905e636d82fd02ea1f6c08e41758fe61012090c055163a2c8c3f88b24822304443849363023a1ffc46c411d80aa35aa088c109296e35d2084c0551ad1033602a8b41296e2cca02ac05503ea042202ac0cd03fa185408e805502f22cac09083ad030e042437483d107ca0d8c088895115d22bec11583530f120cea088c61502220332084c1090199048606681210c2a04740fc81d50dd2154a090c0cd024207d40844121819a07f430a811d00aa042409095390ffa2cf2090c10903fa048430a811d166e185402a811d02f22cac9678ae905fe2bea090c615022304740fe84b8821307f430a811d2ab903ae1b2862a819b03ac08481f50c2a015406680eb02120eb408e87b102f200c437484d1030e05d45b38b8102224c741a9411183d211245c041098c2a047426a84d281d7123c30a8055245603ac0fd893681d7185402a922b023a03343d88179006205d45bc810901d62c6c55e876b15e5042630a805502f6047459040eb8c2a01540668b790c2204743d88179006217ac2e184f7024203ac0848923116a244c088876715de0db45c5922c8223145424d87b481d713dc6d180eb1222072c50941098c2a015408e87b102f200c40ba839106a62cfa075c7a51b461da435440cd821203340758bbf06a20332075c4e3091e122a066c10909ba05d430a860b019a044402a9511022e0a2469f803117762da4374870501d64b3c5c14111891e07ec2738c1c819b042426e81112ab607d45dc86e90c2a015408b817916ce2ebc0668925259e21f45c082e9089104460848111034a251424c41098c2a042416884e102120d4630a835085a3138c24784b102ea185402a86db02f22c8c2ca8b7905a1138e30a854700a9138608e8aae821304242694277820a17fc0a1848d04ee051a084c1110211118623088f4821312c408444dd89a20484247817511a9136e067926e8733123499743558f122faa090c615023a12e205dc12103a20e6405d835489a305d45e044b982ea2cfa247c615119a0152088c6152456015202bc3ad256e1c8c088803b13b2015c3b2417582ea185402a82392565044613483ad0f5618143f092b70e46044401d848f0f421dd495786f309e505d648684db09a2233430a811d12b2136c3f184d10dd2185408e8e25128a4ddc0bf8d3f006212e42738615023a458c59e83a3155a2bec39b82eb078208ac1b28b21067221ec489950d0f722e1c58b87670d8a03540ba44b9966e07f45dc417582ea12e226dc4d109b61f8c26e449983f6126226ec615023a48ac08444db8c2a0474aaf44d583f6154a269c615023a2ab2268c61500a912c630a811c894707a45d7437786ee2cfa24cc4e709ba2ffa224c3650c0507869a390a103c110463d387a51ae9101ea68935487e70f74651801e87e30bac133821304560d9471c837a87930e8c16a821304ce1e941e082eb06ca52a43d9837a85e70dfc17943a5904a0162178c1c3038a022410541419226210c1d48b8703b21b14054832e823b04745138140857702a40a54141828207e408e809500aa261c5ea921b2a9a2fac07282f1245a1b2c1e98c1b05763082178c11d00aa02941868015067e23bc054898714ea300434d921b0282171417883a5105212621d2cbeb05d60e84606809518420fcc491884320ee0764603815b14d20e941b18992823b05040fc83c9023a1d145fc42f18dd22f8a08ec3c900aa04742248058823b0f2468c805507920bc464080591a2a1c1490d8cd90c161ba469f83d105d6342c08e83630fa90f260a081f905e220942708c1a85e30f241788058879305040fc8055130e0d3c26a8c0086a3198c02a414180aa29640a0420f8dda218c107414180aa0504414835100aa050404a814b018e02f4186833f0626261caa680e517822d245b38baf24361b2c5c08b6d16e90e962c78a5e86a32e3402a8141289a0d3e376886314f90a6e175836505350c4e1348719020a4f4c1ea944e828301541d68a57177201541d68a5709b60c4c02a921b17022e645b380cf11de2e3435a82dd04561a948a294c11bd2050219dc2eb06750cfe280871e86270154187d21b0dc50c36477869b02310bfe38280eb85d603aa178c98700a90b8e3f48a7885370f0c3bc429187420c3a10cc341043109ae1c78312849b17244304057aafa015a104c7ef2575081e2ed87ce82e30ebc985414381fe29da08dca7118e1035e0ab870c814b02f413540a38bfe1e0a035c11b0521002e0dc800a80af0e3c1a8405580ae015405181f9179d015e02a806b0db62d6a02ac05703f201ac052806b00aa163c36d80a3012a55340a5820706d610440a140a5814a015a02ac05703f2015402b806b014b1b6c052405580ae07e40b88055049a035c02b806b0db6028c3d2839f13fa) (ReplayFast.packedGroup 6 0x16541dc801b01d6059403c80d10d8249cc00781ad282e0cba03cc01b00ae4dac2ca401b80aa006c03c86db0e02235c02b85950b1207e45bc88b71a7e0ee41198097051206ec0da922103be1684060933101a2273419183f305f210ec21789c500aa093c161812516610a2602a801b116e015c2ca8589012e01e436d870111ae07e45bc8233077228c41f68389050f09347bb401b80aa01e436d870111ae015c2ca858903f222dc00d4257833206e403a92210b421942126c74d1389006e00d8b790bfe10f44db83b70b4216c45f881bb03720fb429184c883f322dc91580570b2a34fc36d81e680f3015c2ca89730e12499c0b280d10d42015c2ca92670e12059406881e30a8e07e40dd897300f21ad406088b70bfe10f44db83b70b62132499a822501e101e602b859506ba2a6c03c843483f3015445b922b00ae165469f86db06560f4c414870111ae2de40f3858903c603749a641e780aa107c01e86b523ca0164221845b23ea518c7e241e1887202344a1416d91e22f92075c8b7077248840ef86f1001d03761dc85a10a0226342d940cd887a0234240405780ae21540664057819a015c49d80cd00ae0ebc06e912702ca05b484183f701d617640f38df703c251ec37e84ed0df20f3c35a809704ae0dac20941e7819a015c893941103764c82075c0eb0fce526c02b40c39ade345c0618c6a81d7015c06687770db6449ca5b815b01ba2de407581e728e62fac1268c0683cf1b6c066805716f21ddca5b80dd01d6449c0ad81f90e02420c05483f70bb20a1c0f081e7051235346728b2105ca1b3ca3b428984260e8c29d879f0ed217246d1913b03da24641bb8cf510ca0b84367828a850f0334915941106c618ac67a8afb04c3137c67041f999f222546a840eb983e33dc0758d7483cf316427b85190ae21be462540dda24e0f3c3ff93e72931015e02a8cc500aa033402b948b0db61c0446b853b16f20ebc9e2879f02f246f409e817a80af015406e87b10db61c0446b83af00ae54a40fd817b05c20ca206ec05501ba1f9caa240dd80aa015c5bc80cd079e03740f383db0bc649d45f880a902b605ec0fd819f0cb605ec1cf853b02f204745f28923118221c41708213050e0a2a0f3c055021a10149e0410da596200c0fc870881bb015c06686db0a76073406e85e3073a2fc206ec055075e54a436d80dd18ca1bf469588d70e021eea02bcb79019a0ebc1e786db0a760734134922b116e0434a0893f1137e4b2c1cd80570182043413488030bca1c242e68165062a06ec0db877303ce14a407986390596020423041fd80aa33ba0fdc05518c5067e02a8c14819b03340cf887718e6067c43b80cd0eee52dc0fd8aef17c6333c0fe9357199107f636d8cbb0b92137c1718cb5245630e20fdc19f10ee033466681fb033d07b67a387b8833f015464b80cd03da0f440cf41ed819a2de409081ed02f601541b683ed0fce305402a80e719de21446b541ed819a0f4c0cfd22d0243015466240cd819a1ddc09041318e022662090c055192e0154090813102f61ec406682fd0a761b6c38088d7259e1e7c0bc8761237a067c09b8fd282631f8c02a81210f620bf449c805502420e8c3d887a5019a0bf4712817b16c61f9c32586db0e02235c09888cd1a561bf43db8f271222498c889413180aa2d8c3f38cdf1212233461e412182421ddc0664121819a048402a8d69119a251c38483bd0bca37dc1e887fd28da06b41f4412180aa048406683d1026207b20fcd267077a17940e6883083db167432d413180aa15346b44121819a1ddc0bd40cd819a4d5c09040cd8242015436d82fd019a1ec438088d7075e14ec0bd8b7903da4f143cf8179026107b629d87e30f3e05e48de4131824a04c409b9071205a07e47e9417980aa52f2090c1ed02f21b6c06681211a9a449c0ad84f703fa26ec4e0851883fb34cc37c84d91a2907e6037933083db05e406681ed156a2b1436d94b7157e2b2c2f882610fd223c20f6cae902f20334a5b86db0be607b49158b37167e2c8456d85c905c507b61d18b37167e25a458b417980aa305402a8c970db605ec0668055078e039c2f981cb16c61f9c1d187b10f4a35946a3865b05be368c1e98911123a212c434887903da33bc0bf836b06e6222c1338c632456137c69640f580aa325a066c0cd01ea05e49ab810882f30ebc93387090ffa151c054815b290641ec362817926ae01545738c2b18f20b84a3b41798e120ebc3fe907b1b0e0c543d481cd24ce520c14b839b077e42ac2a3947b04664d5c02a870902ca0ebc3fe907b0a76499c855854728f606a4a4186c502b602a40bc8ac317962fa416d947682f31ff46c387672156151c2f283af1bee0bf40d2821f20f6072c0bc80e700aa1f2c29d94ad0f3e40d48258183042630f20bcc05515ae2bdc1cf83f081eb03340fc81fd02f2327c0fc81fd292e03340fc81fd02f2307c0fe87e7019a07e40bc922b0be22cf40738d6f01ea31aa0bcc5e317e2059493a86db0f9614ec0e687a902f107f60fc80cd00aa0bf40888c9700aa48ac3f38c1500aa17c40bd80e71aca03d463141f983fa07e40fd81211add07f60fc8b3d03f71ffc29341f982f60154696805509be35920f4c0551a8d05ee02a8b3082431be42728058819b03340908d7524ea178c5f881650db614ec0e687a9215605e408e4121875e))) (q (ReplayFast.packedGroup 6 0x83c63a81690372179cab385bb097a0c6414891871b2e4672148c76d005a486c08887e706560cec291839f073a0e44664836505210cee205873b0e66115c8f4432b86560b741a8431986321d041a8874108c60ad41db431980b211642319184841f0e1c1f24207814a0c84280808f07ba022440a876d005200b40a38135040e000c15f800b18ea2734a8a400b8a02002a103c0a50642140404783dd011220543b68029005a0a941a7866f18ea0c64005c169001606e42f3855d2acd04d611283fc80530294067813514ea083c9148089011e0c8401486350c7a0be428182250d620a54103833b07ba31d400593fb0a1203c219dc48d014a48a419080290a061eb40678e0f14ea083c04781350c6a089410385bb01120be414a86430c7a10fc99183ad0e0e0f92103c3210a06022417c82950c7a18d4358808f0b3e4a6421181ef01db4e5c078402994ea033c07680291cce081a076c0a524520c84047808914ea04d4067802d0c62089419d9299084605a427e834f01da1df4299434f86fe3be219dd229011e04d431882250112033c05285a1075a0a841c7838907ca0a560d888b2840f033c7078875005205ce0678493096904d6067814b014a033c0a380ff020a05cc1d98e0f2922299c246802d012a023c190834f0b7e1e541af86c5026a081ca2384b3105e16842de8703028a4d9c0d9818d03623ab419282950ece25e41e987e709620fa427984b90676113441a433b86e2101424c8a45067512e68f7870b23bd081e05283210b7e081c37a8978826b02941908095019e051c70784c50972176c27e9299026a49aa25cc0a5019e051c07f809506420d7c21f863d02e6023c3ca83b3091a00b42b484b30b424d9c0d88cf087d3139c1f484e90b86138a258c4dd09aa12c425c83b909a20ea451f44f38ae20dc4202833b09e6170e1d481ec82e702940b981670642249a2e0c09501120c841af94588b7f033c25a886311de124e55984928b4f022411b459d88f60124211405580aa1e2a016c0550059166e02a88d68b330154497404180aa01022c9c0550ce900f602a803c8b0b01545b1457d80aa2d1a2bbc0552a4515ce02a8d2a8adf0154947456b80aa3a0a2a9c05517e5153602a8ce68a8f015464c44eb80aa13aa293c055165d148e02a8d668a370154696451980aa28e228bc0551625145602a85768a1701542be44f580aa3292279c05519a913be02a8d1e89d3015467144e780aa3522271c0551a95138602a8c5c89bb015460444d580aa2eaa269c0551aad134602a8d54897301546ac44b180aa356a24cc05517e9123e02a8bde8917015461a448580aa32c2240c0551971118602a8cbe88930154663443d80aa2b5a21cc05518c910d602a8c4e884b01545ab441380aa2eda202c05517110fce02a8b9487e301545b943e980aa2e821edc05515510f1e02a84ee877f015427443bd80aa32121dcc05519210ede02a8c94873f01545d9439d80aa35121c8c05519d90dce02a8d6486e30154688436f80aa34c21a9c05519350d4602a8d0c86770154689432b80aa31fa194c591038906060c0867f21bd0c8e893880285ff027409f950a823f161408f42e98cca4fda168c5f50f850a061be828081d701d421f407980f203aa161c05528e90aee02a9226853701545da428b9b0607e625f855483cf4b2408293f5282a55340a4808928b1079604a82ba82d7025435a4137811e049608c814a823f17dca2f40eb9f2a047c82c40dd988e2264050816a81a7194c2b5846708b6477a068c0552a89024602a8090819b0154687401b916e015c2ca83b9003609a41e78b790b6626fc06083dd13ce006c9f887e728222de41dc83cf04d222dc91580570b2a34fc36d81cd0b0e16240dd80eb00421c2491088030736168c06682fb003a48744b386d8819b18d431e87488037015c2ca8cd3003502de8fa91e5088a480200dc8b72456015c2ca86db003604940f380b7083e2de435b822501a2033406983ec81a3015c2ca809701a205940c781c0819b02dc36d80570b2a03340f3922b05122de400d86b7024a3adc45b841f01ba034e07781991a7e10f40f285a117e206dc06940dd916e2de435b8225077228c41c4824d01e103360f38125003622dc02b85950db60ee40e687a90a8e25cc38492670dbe0dc40b280c1003e0334a818eb70d6e52d42948d87044a0a5c2d340cd86d61e640e295330e4a01d438b40b780aa079c092801b116e48ac02b85950db60ee45bc95031d6e1adc212822503f2235c14480b7275a0e1c1c482a1018203341f940b7851622dc1dc83e1026e03740688165031e02dc4e6836f054503461dc86c101a20a82145c8b70772256c518889f0712184a144c055127107e62a3870924ce0dc40b280c101a21f7424241e780aa049400d88b72456015c2ca8d3f0db60cac075870111ae015c2ca87970c020f4ca7487ab116e0ee40e681370fbe0786011833e83bf049c82c413783c202344cc412580aa006c45b922b00ae165469f86db0b1203ac092854716f21c0446b94cd0d6e089407780f1037a090a092c05500ae165436d8589024a1c0446b81f8824b015c2ca85890d6a006c3849267037604942948b790cc253340784125a4561b6c02b85950036162469f88b701d62de4a8140eb80aa0cac414870111ae079a03cc137024a3d4200dc8b700ae) (q (ReplayFast.packedGroup 6 0x20a202d481129a34ca128c25104aa470a1edc4490d9e33221adccc90426319a1acc5d5091a197a164d30b06fe0f541ac82c907b60d6c0a4819b0366079a1f9c3f3080a43d412f912a880b096412891a687b74c2c1d6816307aa0dfc1ac82c910d60d6c1ed814887e745f48e78255220d0f6e0cd82a100c902c6058851701660f6a058c0b1015a0fca1fec5d312910fc6991890487df00b40bd40998132453a1f4c3a10392099c0568881108241da1dec02d02110ede3578a290d690ece1cf844d1f750e7e1ce846308963ec21cec46708ca1a5a1cbc5a111cd0e569a585ab08450e4684281d71ff90e3e29e853f21a90d3e1a7845907dd0e3624f849b1ff63fb411f900c8707471424e900e86eb15549bf43719a3a33743c48d2686a32724991434f869e116c2218fb0869f3e9422791d483ff168c0ff433f8b46502219dc1f717710cae2fd8902863f17dc2c3861e86331ffc6b74315a36e1cd48d74313809e0d1a186d46f038d0be639d91b885e34a044d2418f887200b421e4169831e05a463a4275827e09d2167ced70dd64e5a165ccc90892201c24042bf87e207dc24742b3812207dc212821307e10a9e0fe836502410a860fd821302410a7e0cf803505350a760fa82c2852f12342fc92970f1e133a143c5d50b2e36b2136d57128b24a5a135c631277d09362ea947e844f306c60f86cd1801084611382110da2152a108c9f71a6d083e5a886cf173506863d78bc50d9e300a0a0ca0917fd04de5ac89f9172d04664b582bd0a2e10f4368852681732ae408c8011017100be01780b9072a0e0c03186c51865046655c8375106e209a06ec315207613c2063c3af0bca1ff493d86d70f8a19b406390ab039a015c93380dd0b29031e2f2802d17e206eca0140b7904a05ea01acd3f0069028e0998f3e806b2094014c0570b29002e334866f0ea9000e05280b7000606641ee818f026d000e05b83ad006a0f941c380a5000631d419081be800700b40148a59014a02dc01a82f10bce0eb41f2838907a60fb4401838d07164c2c90d80030292052c07f811914961404051932b050d000e01a80b714c20eb41f2802d0bfe0e341c58a59005202940448321001606e438e8ebd0876000a05bc3ad006a0f941e9838707da1f9c52c930b24362094014802d02f21e7c759829b033e042407a851b09a607f408e85cf075208ac5f281ed22b2248c3b3836502824e640904035818e00d44c380b724360db43f181f11d660d8c0bc819f01ea134c0fe8121023a08ac159914c824b4af49aa40cba02a424451581d709a902de189803586da02dc016803527c2486c088943d024902de016945d051100d61b68987018e00a4052802d034200d41d680950112023c19081b7036206f4065813f016e0b3c15040b7807a1ad413689cd026a13f431887010b36093420f843f016e0caa065c03d0d6a083c4e684fd0e02032a107c03d0d6a1f4c4ee85350197166c126920121a641ac065832a834304143e0403586da068410782110069093e39d87330e82482a108c37305ba03d201ac24f04d6084401a822484d70e5c0b090ae849f00b4380859b049d083e0d0836d130e031c014802d243604446f8880307c218143f2820f007a08440b0867100b209ac7c7845b230d09ae1358f7f1f8215ac14882dd04560e42148c3b70d9a0ef2135c24708b6456a108c03d215e24c487182471ed9083e014802d2a9a0c3426380150906315c0b08853042106861b680a5005a1ad40d086690cce19ac34d820f0b362662107c58f041614d20d0c36d005a4b849c68111024b200c30284ba819707ac18f40c7818e06640d8818f0249031e10785ff005200b40a5814904d6031c065810501fe049440a835f0a020a440dd858318ea0684380859b0bce0e4c2c080a309824cac14e874f06ea0a5a14ec29d13310a46107814901fe09ac0928501102a052c0658029005a0704ab3829f0876276a135c20f00520294016814b0292031c065810501fe007c40a835f067e14041488ae3053e31d44e681c1052e0dfc2c181a104d627147eb859b049a00f47e2824722d10a7e28081690376179c43742978a0231d44e6837f05450a461078149020a052c14b829f053a031c05280ff003e0cfc923850106be2f4c014802d13c21ad402c80d30b061f4c108c59b0485083e5e985ff0052029401680950112023c19081b7037a0d7c2808c7503422734ab3856506fe0be434f843b13ba083c35a8211057e00f43e9853500b2166c44e845723c9084604a80a506420d7c04481b70342023c28089cd0bfe06f42b28c7506fe0be4ab3843b041e1ad401489dd0d3e0e1c3b6802d04d60a8c1538535042204fc2f382cb0b0212f4148824d807a166c8d5420f885e271442e874e80070294190808f07ba083c0528321011e0f7401680290eda0bc42f380030a02022440a81b92ace0c6457185bb097a1d443a783ad111a093218cc3130b4e1b9c15f86b301e10b3e15f82a680070294190808f07ba000c0dc820f98ea081e1bf820e8007029404783dd06421404ab3800324364eea001c02d0052029404783dd05e20c84280956703861db42f386b5011220540788003044a16ec0058633097a0b3c10342f18b060bc2103c5a70d6a081c078813f014a0c84280808f07ba022440a876d130e00a40168211000653dc15f81610532) (ReplayFast.packedGroup 6 0x1fa402c85fd006a52145c6817f247e34fc66c8d0b0be21e245888923124a244c409893519fe517c2b6858d0a9213dc6834257874a2c2a104c0cd0bf601641ef87f9119e188a0aecfe30a82409a079c7412421035639e91a68183000c0fd40af875a494c079866502b90156382811c80070a4496782b90522095c14881f505b60b4415c820900060a4469f864107a2073c060817b05661f9c1d689450c0e00540f9923302fe03940fe82eb06ca035419e836f06a6104c02a80af0b9e0f041d0833910f621fc421886d03b241dc15b815b09c609942c784150a6a49b481f42db852208243fb83730572000c0bd89450126035426f851a85a725140498f3c81ab035479e42d185660482164c1f502350ae615c8290858b04e409e8f968573000c69f817b259e07d42c580f505b60ae41b988290f3e05e421b81fc85730b6c39386b5007a07f4115914485674b34148c0c100060b0c0bd425781262512118c2910a8d030600188b70db608241d6801b00ae1fec0b78fcd248a2de41b685950182168c1af83dd003e22e40df825700de388417a931b05a508261048230852b505c1404209822e0824a9c82c28463000c0bd420992f2006a0c1c3ab06cd05ce666859b04620f642fc8295199e060c3f3880119920acc65a85d5125a4e6c65784e50dc252445ba83a902e631cc1049385020a0224314944e82e732ec2e482e30e0a30e417786c502e50ace11883d90b36333426b84df195e1b8437c8095270a2dd41688c728307166c14a8ccf04620f6465d8ccd292e188c65a85870b2223a4657840309ae0884a149549145e06d40f88ca70e22060c863429591c61fe43f18591292e332465784d7196908c62cd8231196a17f44968caf0a8a332441284e515dd08c62cd882515de08c426c8cae8463164417684df1991089e40085ae844333246b787691a99084687a87b321f1031e08481e706e6084433181fb0442031c058811701be1ff41d8952d05c23fa455182b2818f1ff406383ec84431fec3fe94c307a20b0a108c10921560dca058c1170161079e1f78108816327c4058843482bb057401d41e581120a520cec39f073a0ecc7d7416d9ae2483c67a4103801a1cac17c40c380560f3c082872080570f3c164802b0fce0fb41f5834b0421022e3bf8bbe805700ac219820900560f3ca6490ff05921e1c0b18103011609bc0b68c1f1aea2f9449188432a9208e40c38801070208c4a328d4f0442057483b81e5018505b601581030412022c1d090ff0ba205b40ce82270572057c603858d03cd09be31a8648833b0674118d3a5005508461c09464833b05b40b182c9079e00aca64810304121e1c1b5941107ca0e04a3282310f3618d4110826f033907be31390f2833b1c9c1de842e82db0824164802b21fe1e1c0b6802b21fe0b243c3819d1222247c1478d7117ca306a0cec19d047207bc2028c66833b0674015408b811600ac1088bb9051f0daca1442118056022c10483cf29922efc164878721fe2d245e08be51246244c6d18ba50746371c1628b988207022c104802b079e53241648787020608445df8bc117ca248c4898da326962e92108c103051e00ac1e794c905921e1c1088d7517ca248c421921b0e4e082401583cf2992058c63583071a721754a5285ab0d6a030a183d10d2696353a108c103051e1c9c01585f7079e5324164878702c60c1c4918be504720dac2c3819b038a517c5818210860f00ac489888f170e1b149a582091b4610bc26d8c5882070a3c045820900560f3ca6490ff02c6307c5a489890ba2089c15c815b02be040c6034227879e00aca6490ff183e1c9c4478b87179e1b1426d82268573246c40b81d901524fea147c02b041243fc1648787269605b61b583ed28520c646b88c1b02da3532137c02b059204142fc938526524fe43c2408b8056420c054912702b60f3c518836311e652441fb94c902c6022c1478d6e811723cc1e7802b29920fdca4886fd075e058ca94820921fe0b243c3808b060e08443168378841300ac1e794c921fe0b243c38163041209bc15c8cc916ea2f8ca4883af11e654a4a5b8763077b18b410842b9841200ac0b183f716e909be10483cf02c61f9c9418b7484130dac01583cf299243fc164816328220fb4a1487e70ff22f8c61c8ccf19921e1c5f29427199902662c888ef012a09d40a4402baa92058c0908099033e0b243c3816304120ae4495802b077a09bc0fd42b98a360ef43f3843b24360a2204cc2b904120b241e7809929fa10e221dc911123e1f9c01582c90f0e0f3c0c38381087204745f2819e8873255c94a89a88573082416483cf14620d2c15c4289a90207ea104c02b02c600b4144408384120dca015d54905921f5c041834b0055020e16487d701050f6e1ed848a869307ec367837286871d2c401426f8fce04745f289231226368ca4081e9058a146a045cccd0e4e52441d788f32a5234e437e808b18d5067640092c28203469c39591a8813304041a48343033a09bc4ff401781323e6411e801686930f54080946d069226a21bcd50d141e314a108c6fd199e08445068c6c860f2f8c5e781a114190a3e21c8cc91a66319c369948106b6245c48c887310ca0c1c1bc828e88730e8c1d38c38885f54346d18d22884b087c9a380470295102e415935485930dac164409183d6024489242c98592))))) (q (q (q (ReplayFast.packedGroup 6 0x10ba09ac03d01f60c7c2fb827d0d6a0db40db912706d606c40de836319922ee467a8d6f05d604d40ae93e3113635342d094ef0fce4ed20aeccc900ea2c3c99481d11a662fbc38082211a9a057c1599092826b449c5dc836d19920c7c2fb836b26ca159c38082211a9a4eec0af89ca81f700f40de932904fa1ad41b681b7007a449c0d8948506d606f40ae834b0e3603ec09a838103ae0bdc19d4135837a06c401e836b06da09f40ae834b01f6022404786b528b210fc2fc80cd282a18c431d82011056260c09f8225026a0404110835b225d03ee38d948506c603ec1c48453199235c467a86230fce18aa1c4c4531ab90d2e47181f086770e5c0e883b323cd0bde4a782f91a51075e9019095094630340eb9065027e407a0aec27d036e00f489381b1290a06f442682f707c61fe40f8815d05f70bec188c453166d057601886b5070201d472f8097087e010c31889b90156057480f42fb81f6114c19d42f7837a188c01e42958676306a13ec03d037a0bb2136c1b1037a17a4964422b8bee11bc1cb856283cb15047ef41d18092107c083c5d3062103bea2c80f92829032e13d843504f903167fc89a11fd102461c4837d052900f61b5800f837a09b40bd8095005a000c1b68b03001e00f4380859b0542134c0f48445224900f6007826d02f60db40018095037a06dc01e8535293e032c062809114464e449e6868f0b521322062c1b7037a14d4044808f012a10fc3188421279a13f406240cb836e06f429a8089011e025411992691dae0f3c31882f7084210641904091960622741c78b03086a46548af823d222d00f6007826d02f60db40018b03005a022404a81bd1056102c76b843f113a00f409f8065071e10d48ca823d22bd00f6001836d160609b40bd802d10563b5c04a840b037a22740078859011210fc36d808f036206dc01e86730a3e10841c7875d03ca029c1c0854d09aa0ee41158390807b00f41c080cb09c211842098106807b114421d82a12215003e136817b007a0c849af826d02f600f419081d3037a02240d8869f1a7e0db40018b03005a023c04a81b7027e12bc04f800f042a0bec077856703a21a4c27c93550b360ecc868809120d10bee0de826d02f60254001836d160602240d8869f036e023c01e832103a612bc04f800f042a03bc0de826d02f60254001836d160602240d8869f036e023c01e832103a612bc04f800f042a00b42b381d10d2613e49aa859b2222463411e915c81df1ad407787e30d6d085644e838f08c5003e1fd8341084219cc27c85330c6a18c400782fb0f3a0f4c1cd87e307c6044201ec26d02f602540d881b718ea14041bf838707d600f435a87f7042a074201ec501007a07462ff8408807b09b40bd81b7036231d40de80890d3e0e1c1b6837f07d6261498d800316062274016809508be0dcc01e880303a204041d9866f08b907462808601113a31d41c981d10696118e1d9845c88bf261428087f70f3a1a74ab3445da2b6461c11e910e85c743c471e8847071e10d41d990f321de183c876426d80060b8c1b680031606045c136845d08be010c99e891488bf000c58181331fd111761b681b70db61c24380859b21f109b61b6826c88831104353445b888213aa22cc4412945115e220851488ab1104285442d888210b2214c441085110ae220842a877f11041df405988be0162229c6a500b1114622e8058889f136402c444d89ca0162225c45b00b1112622c8058888f119402c44458ae20162221c45500b110f622980588877114402c4439889e016221bc44d00b110d62258058882b111c02c4413888a0162202c44300b1100e234805887ef119c02c438f88c601621c0c38f07010006226800083df51040f741198d8a04621efc26914650e7e23b839e86871f5c1a142a785fa0a9a178c34105e10c66400831883031a8c0c043c1827e298a174c74705d10ef6334859c876f0e8c3de406b8bfe01aa1a6c7f506990ece22b8058850b0ea43d28285111d020e0418372874b149429f853d217d0e3e1c790cf0a86480a1cfc58d25690e7685d85250a8246621cac269075a0f3c1cd4381a19647bc2a091f6834307441ac4141834205021bcca0506f10a7e0ea829e86f34b3416143678e9e040459b424f829205ea080c24f06ce04021bbc62507290dbe3e685b886cf1cbc39a91b086cb0ae4263875286a71a4c0fcc1f9087d0d3e0a9815503810d2e2b286590ac50cf61db80d381a6122402c43079fba07e49bf42f989ae01620c9c1930c9a08ea15bc47d0d69026e01682b68107020c3f3872702220f4ca6140838e4e1f9c2c2817b005a020c0844001877e1664457800101350bd60dc83270b350b8e17081fa85b735443b48cce85070ddc595427d912609f47f7827f203509f613e828322310676243819d00b1002e005842285a30e0c24d900c8573120c1a78058856f4b340bd87fb05850ace2018058850f067c1b1826d050e07dc14d428780061f64819426d80060a8212bc51d1355085635b80ee84130a1c9f5826d1b690336a59802c80b303341048d1500b24d5c5c64059841234540668215189628dc02c421584123454066821519fe151402c4215842a345c06682091a2a200412b8bf907a220b42e98d070406530c657425783ee095a10ac2091a2a08540664209819a082468b895d00b108261048d19019a) (ReplayFast.packedGroup 6 0xb5c64e82e5185d00666da80391b61001622383b31f11000602b8005000200640e2400580ae3d8c00090f1088e006484f800520f2015c7b1803300da43bc02e800121e200dc23690ed0a1e00fa01bc05700da43bc00c909f000200dc03088ea806f015c7b1800520f201b48778019213e00048788459118620e40208e36800b015c01b806d21de018402b8f63000243c401b90f3080601b48778019213e23ac22c88c3119620e4410800480830cb431f400580ae3d8c00090f121e6100c02e8139010e42bc002808127764e2419688eb031100de00090f100ae3d8c223806d21de015c7b18019213e017400090f108da43b401b812321f2199c0208507007f00fc22a4041863a015c7b18019213e017400090f10f021d644758459007f232c4108139010d006600080571ec600fc87680191fd204bc24e814b02f60cfc93e8b168033015c7b1803f21da0104879811f0272015c7b18037000243c402c808700b6017c81c90d900324df40e3411f800243c402b8f63007e43b402c804121e6207440f88b11192115428790790032049c0a4845b02f6125c24d92c9282a175c17490f4807f015c7b1800121e2111c02b8f63008243cc236803f21dd010602b8f63000243c435190af04c64a5487590fb27aa0104877406d80ae00fc7b14057845a01b423790ef08f643cc33f8057000243c422c82b7118501b6116809500da3fa40218057045a047c48a806f0362068432083ec834302740f0801e823f015c116817b1656047c2d585d905fe24fa036d0ed00ae08b4099849d00da05ec595811f162d01b604a822c80af08b404a853b00ca01bc116800121e2211c71e805721de11d423784c721e643b487b81ef0caa154c33d8345088241e47f488e5008a0274458801f02a63f741df81dd092e542a02bc00121e214fc84f853b00ca08b442381ab20f2015c036839703423fa4099940e83430bfc04e81a10fb901b6116853b00da0192116c00105c502162fb8f3480db025402b817b02663fa400183c080c349dc857403f800243c421e8085000243c4030803f045a14ec29f909f252a4364857824b0d2243ac13e92ab20f243e401981390a22021c036881e84fb000487881ad213e14fc116c061000243c422c88c325b610aa01fc001007e43c2091c50d1b36225c036c8c908a900fe02090fa800309f42c8827d000243bc2398f63007e43cc4238e3d215e098c875806d2072048c127406da7762a6c29582c10c4e0dcc1f18752800308b4876803f084e0ae417a806500023fa4021813f0372000c9ac93612679000601f90f3093a01b42958627000101b601f90f31576224496d867f04fa4364036842c85eb162413e42b7a5b610a2116c27d08f23d8c23590ef00c200fc879867f056e06ec83c8139006608b215bcf6321e6098c875427d807e43cc15b90ed086e0fdc8778f6327f206cc0de81b926ba43ec84f90eb20f243e41938335060609f42b4858702410ade01f844921e509f62c6858303fa08466c1835c807f00fc87782111ec611f413e840521da16341de427d84223d8c17a827d056d0bd61088f6308fa00fc877840521da4ea486c935d21f24dec83c90eb064e0c0c0d9909f06624eac27a4211807e43bc21c8591007e43bc21c847721da00dc0308085027205ec0a48211045b021c402881884231a1434690f70a564362074c85b045900fe23882f509961a4c23888471c7a00fc19d906f0c1e153c87680e906960844a0393550d6606e487c85370cca41e487a8513093613ba1a5c0e908e20dcc17c851a81d30cec837854f007e1a4c23888471c7a24842bc83990422178465680e8867711c417a403f88e200fc17acf6308964e4c876403f88e2237471e807b0d26211c1a9803f0af217849aa80e9837a0bd487c403f908e38f430790ed067643ec23884c721ee1a0c34993550d6606e487c864f0cca41e43ab90f50a2600fc35d849b0a3203a219dc69308e24fe47b1844b17f643b2108c74b21fa11c43a387270d264d5410880c686033f1421c91f485ef501c48242db9c1a4faa093c139024e3d1214ac5d900ae4ed42ca426d958e113c60041d7860205ca0e8c6992ae500e63348038836306dc0d8803d290a449c0ae8095044e074414a8b3683a300f40de862303ae057404a836d036e00f489381b1290a0dac0de83630fce1ffc3fc864103e207445ba864517c50746893948504da2d245638c2117d6307c173878905d653bc8d190bf180e14fc0e8919884db449c136862b178207dc59f426d970207dc57d41d7807a09b40ae41d188de23e20aec03d04fa1ad407d813508a60c7c1b681b7037a06c419d870111c617dc893948503a20bdc0ae8bc105b635440af909683a31c0465d81732402425c28791e50092075a0aec1bd0362238c18f841106da06dc19d87010bee449ca42836b05ee0e8c3f481d116922e945c0877f03960f2c2fa8da305d6484c0ae891107c20f8ca7185b285ef307c17b8bbe8677174c91884f90a5e259217bc7011a9e057c84a909703ee14343709091011e075ea2f841e83a30c7c1b6836b036e4d2c38081d119ca057c3b4909683a306f40d887e926960e840e488e3063e10441b6948506d60d8c1e282eb29de301c2fa815d0b424ed41f083e30b6609944408911265210ba0aec1bd0fd24d2c2fb84090f0e1f4499489231226)) (q (ReplayFast.packedGroup 6 0x484056805d0a3605dc0fd40ad879a003c0bd802b06d6291c1f2837f015a03e4480818d077502b60a387910775021e007817b005603d400183af2a52048404381fa81371d543a981490296131c1b2819d1bda163c9234081947a52ba035c90f00220d1a02ec00f03cd01568a082411f1101461da803580920d1200dc0b7001f003c01a801b259e34fc3f181790f3e0b1201ac00f00ba1f8c00d92cf1a7e0f4432381790f3e010c96b401b8586045c0288035075e04e402a805d0db6006c2cd87012616077c7ca806f02664cc4804401b8272014402e86db01a1003e04d82fd0b0a017404081390db6006c0358b790b361c041e98f95001e28c2040c29b01024b3c15d40818b0a03743f98003022e02b406f80b1053601740fb819f1a7e020206ec003022e02b406f80b100ba1bf42b99006815b02b406e809b0536000c0fd80e703d204740fe87a705d60f141f4829d01e902b614d80030b0a020c1b987f3015a0b0a073d2cf058503762c280830536000c04d82fd06e607dc06e87f3033e02b608480ad03f503762ed80032596200c0cf83b1039e0f440fa89450c0e07cc27d8013083606141cd82730dba487a056c1f5024e03d204dc0550136020c1b98003091602b414d82bf024e0b22056c09b0f62000c1ed848b00ba020c09c86db0596246443280ad02360f3c51880d1807a166c3808f94815b000c24583a7022e242414680ad0909026e0f7812080d7045c068805110050156001837880a3179400d87b1022e24140688727018d006e08b801b0ffe077200dc117003601542f287a9075e06946fb86d50051006e3ff87fd06e6045c01a801b0f7e078416f809b01ce014400080550fe617943d483af039a1c249338df702861b6c0148b7900d64cc4246875b2a0603743c0806f03c60f84333828704bd006e08b87ff013617941d787c9003600d408b80550fe617941d792671bee4cc424684ad00f601bc15c86bd1e0e00a2073c7ff0136084202ac7ff0ffa0dcc08b810d03c20b7c156852901361fcc36d829f11f65344073872500aa415a086c7ff01361fcc3fe85e5022e0734014800303262de408641938f521bbc1cc84ff032504361d784a11bf60434ab283cf267d084608b801a828717fc01440c18baa24143f3848d0bf2050c2d580c1095d062633789de82a30b1c152866f27ed04ae20e82b8823304641b5800503360ca4a628edf275504660028589033604643cb894106d6084208cc8032a9100b617c8141166d0016016934b02c600b42c39329000a066c1b581c507ce2b0457885d906620ebcab54005805a161c2ff819b13060e5c99494c5113608b40158a9b023206c400280d326a63dac22383b31ece08f47bc41198bfe00b42c3819b0056058c5238025130607141f3808f02fa05441e683ba805b00b40d8819b079a04640bd8b791a7e0b0a016c36b079a06240b1834b0b06166c380802d02f601741b583cd03363e540df859b0e0205ec02e800307ca076c0959008805b000c1b5834b0b0617fc0cd802d02c6275c0c381bf0e02166c1c282f30ab215440a5805909561ae21a5c19b06d6071208cc089005604640c34349888e10d41d98fa0851f47241de91c083ab05fc3f18b3e82ff05ec3e5817f166e20040ea942906da188c2c3858d03760a0c3cf86e10e02426c577815f164107560bf8b37051e05ea0bfc3a9162e173c36687e91b8e244448f817f05de075458b85cf07521fa436682ef1a7e2b1a0eac7e916563b340ea417f82fe1c140eac575158d05fe3828703162e0ea43f48dc712322194488891f10961b343e581d517ca05fc141816306d62ba4577941115b602ac50a417f97ca1e1c0bd8587069205fc43380e528290d26a62817a85833ee416083f723f20ed41a2c04f02950cee1528ada815b05ec05480ad24ea0a6a19cc17f27660ce4072884e866b0ecc1c79186866321dc00d432d8e9e34ca08cc37f0775003608c86fd00190c9e4bf921908610c761d2839c85eb4a74220425fa2ee3e1c221917a841f04fc26384b50e9e040469982f50892462409a825f041d0bd645291e285d30ba4224840523e50ba68f1843723ad0506226844f1a6504de0a0813680af0eb402b414183ee0502172c34902110b8e7c88f491eb207ac0a042e1888e10e488591d3060a06ec84742db85b6101421c8fa685b7475c2258fb285b30fdc13192b523f90b5e7de843923e10b462ea82db1b5a206c1358011087e20ea160c2c1080a10e47d642c19f72112c8ee42b787aa360c6079336856b112c7e0427d8bee4eec4af889a84c7112c22391e08497071c40480d280b301648ec84391f5101662258058841f0e0c24f82d0826f04dc5ad86d1041d08b61a0863702950016002918508963e32108ca9b06b907be04d810883c303d40ee852929060f3c3f9809b0db62de40148a310e12540c08681bb035a0594350893283bb026c00d418987620f9206cc023002a0362097c07b06a5049e056812681e71cec079408785aa021a093c26705b2177a08fd29914de4b940a540c18042265a043c213000102063cf8179201501b6aba90ac80c30ad464e405f80be407c80c84132029017e02f9013082a405a02fc43b08a2404202ec2e10181016e7d584051f6d01662028fb480af1b0415140418bf200fca2c9080807f17e43c28fe725f100de9fc82108067) (q (ReplayFast.packedGroup 6 0x86e19f800084270a5c000421186320002106c9830001082e4718000840b16bc0004203886200020feca2d000107ee37c800083e725bc00041ef886600020f6c81b000107a6176800083cf187c00041e3907600020f0d2970001077ea2f800083bb4b0c00041d9932a00020cac19500010736157800083971c6c00041c9a92e00020d3c8ff000104a60948000834b449c0004007800e00020d1cdb50001067e6d8800083274e6c000418f861600020c6d4290001061615e800082f74f240004179a1ba00020bbc7db000105bea18800082d750540004169921600020b3d34b0001057e312800082b74b040004143a4fa00020a0c5f7000104ee30b8000826315fc00041278b1a0002090c5870001047e2fc8000823b174c000411b8b220002088c5fd00010436400800082131ffc00040fd8ff2000207bc623000103d6310800081e7187400040e78c32000206ec5d9000103462eb8000818f175400040c18002517c04a8983076608b41c791d5017f00043119423264902ee0668200816f03cc18a40b1888e47f2057d3290001021e0548075010d029e000848d0182029a054c001004e4ca4041929b010e04fc05440ad8002009c2fc85d5020a09dc45440a9a8b236d2053c001269617542d5927d096e00d4a2340878002175494c813f252d020e00085d50bf2020c94b813f029a221408f4083800217e403a8569041a2212040c081089611247e34081a3ce0fdc7d5405d9aea1e2467b4055800212342ea85f905a20824ab88e0d04d6452201ecdad00010036141800c8077022c0b94027800200843f38026805b4b24000401b864e0002007c9050001000e0a0802d162d000600d800f007a0fbc000922d02de0f4c19189788003003c1f7803d003605eca4880030dfa15cc36d83af00021c042cd91b3241a54a412a913480370a6c00d857d000600f40418373001e05ec1f7810903f600ec015816301ea0a841b7403b807a000c00783ef05ca01541b688550075015600d819f03fa0f0c01e8083000607ec1b9800f07de0424447891107521e9409082eb050a220407a8265007a003c1f7817b00aa516c4014055807a044201dc001007a003c1f7803b046a08cc318826b0022088c1f9403b800200f41b9800f02f603c47bb809529fe114c8b391a7048a473a000c03d001e05ec02a86b5005600ec02a80010d2a058c5bc836b046e38a400e801107f10156000840f29e2003c1274001800200ee01e800f02d605ea00bc3cd245e061a000c03d06e6003c0bd8001002e00ec02e814b019e1cec02a8f81047a02ca01dc03d06e60b74053803b1f0208f47b7866b25c21ccc7e5403b814e00f400783ef0ae60204134803d075a02bc01d82a304364b82040c03d001e0fbc1184017800200f41b9825d04a6091c00b873b014e455c872800306da426200bc001048e094c01e8373001e05ec02e814b019e1cec02a90e4800300f4007817b07de02040008087092e052c0678055002e09041729146802f015400b8f9080ab00f400783ef27b1005e0078f750002081401e8083002e1ad41b983ef0cba1cac7c993b706864b844cc8f970cd21d5c34580551892224445186c70d92063a043c0a7010200040548241010e451a054c0a7010e3e42053c03d001e0fbc04ec2012211021e01e801b001e0fbc14885728103003c0bd814b0006381202ec14b019e381201ec0a70e2a021c3f3897900ba021c00d819f0aee072c0fe80a70e061f9c39380c7001e05ec09082eb01520a6c2e883ed000600f41b181fb084a05240a583c904261afc04e80f5000244c407e837f015a082c0588767023a0204269858302d214d40278a0681673dbc12390e481630e8c3d2837b04f20eda056c00f07de166c09840a9810e048402e801b033e072c0fe87e70e4e031c20680f500060f240fd40a780ba1f8c043801b033e15dc0e581fd001e05ec3f387510d8a1d4c39380c70f4a25e41f68003024200f40fd814902960e8c17594f101520f2410980f50f1a0f3c38940878fc602b4393805d018e021c2e883a903921e94007817b00360fbc0cf811d03fa146c001857703f602cc05b812105d602ec4918be5278e05e438180bf03b221044248881123a0994133924301ea166c053894d225a03f410580b0817f01740fe812105d607ec39380c70f4a003c0bd80a902961a1c1508001054e068a05dc5d103921e944218913101a02fc1ff40b780ba021c056851b03fa047439380c70ba20ea4007817b07560db49168387016e0d7c0b384d30a5a0c9205bca47027603e448040b380ba021c00180ad0a3607f408e8727018e17441d4800f02f6056c05983ab06da48b41c383d7061a0c940d98767148e07b4469835f09a502ce00d819f001e05ec090815f03d202cc05d84d281670bac2e883a903da0c0ca9a40b189fa160c0b493cd0a621d72056c72700ba031c04385d1075207243d2801b033e04740fe80030aee17d40fd80b30da6520452182ef1236134c381881707fe056c056812105d6080c07b817703d2099407a8583079e44b473f82cd04521a7c1538338815b000c0fd83ab10aa0db407a8267034d021e14d805d0db6003c1f780870b36000c0bd94910e4e031c0fe81fb0242146c144891710e60c22043c003140901760b1805d0fce552202ec7e30036003c0bd802b01ea15bc00180870536) (ReplayFast.packedGroup 6 0x153c6d28009046d04de6d286a3001204dc6c1929f130104de094851d046d04be0938121025300f411b804f084618d431882490a09044e0938121132102a603a80a8820b10dc1fb8fb680b7016c225843923b503fe3808221035503e6559866b057103867c58fb304fe3da2052c11f014a04a40ef822c817304740638340814b02940f486b4814b009406940a1893611248d3404b809613340a480750276133c0a380a10086007c11d8091014a038409081b9036610fc0ac9367139a18c41bf8112814b012c266814927f206e40a9404b827603e408280a5009602e426485b101fe0c840de81b30d6a23f49b3948f0b6d03fe093822d03f102e607387e7004203fc7ee814d0242360c1c5922d017103fe02580a501f203fc07380910fce00842da8b0f025e065414581010c6234cc09b80150842054c070814b041e06f4839838c82a704ec0738323294e488209bc0e70fce00842da80ff097e049c1ba404b814a06e407c80ff0296012c00f816501c1029607c80ff01ce02443f38021102a04dc00f8201014a40c40a98fdd03f1029604880ff026e029407c801f0122080409b88150276039c3f380210242049c0df841f042223dc35a81010572360c7ee8b0f02ae02043f2836102d9084635a814b05320a4c07387e700420ae47ee815707c20e6a100c13f050206f492c4137802a2222052c0ff102a03e407387e70042007c0aa8fdd03661ad415c812705e1024604880a5026e04ec08482010d6a28840d982b90cde4fa437b41f98d6a0ae2048c74d014a04dc0488127036606d494082b903a7360c7bb41b7a31e11248d640a5821a02920d5c1ab089210148fa41aba3b210dc8f2419ba30e10dc8c141899eb611247ae40a5826e02940939280814b062409b813b27d2000c0d580cd0dee19c405281190572066c0a384cd286a010c15c8a47037a06e437f80f08337062409b813b27d2000c06686f70ce204640cd41ab831204dc0018119057204ec9f486fd0df619c40cd8245028e12540218a4901c1066e15c80bb020a06f42d380f0831306240848200832b01ec0fc4189884e04dc07386c50fce00840018063032a06240a4419581fe07e20c4c00501d504de08686b5026e034c04e809100ea10fc1338200826f4a7c3379247133e062409b810907c626e437e41378e9a04da0c4d0a7133e071a0c0c3e3021226e209bc0d301864a0208cc74d0d69041e3a680f6813b027412640bf869202fc7d184051f5d03be83788dd0291030e08e802c8183490495e40bf8872112c8e940bd844e02d40498005084e04840a082230416158c0cd814101e6088c23f815f0d6e158205ac005084e04840a08223041627942b140b383a60aaa04fc13712d501ce09080ae8037063417d40058242050403980f70446001400d84750ac2158c0cd809f04163bb204fc74b04050016090821b00e6024412e8141036200140c6800280e7059c02480730cee08a2039c3bd02820484002809f009206c405a9117220202cc04b807328d102ce0a08121000a027c1de80b5222e4454024853b03be08ac04882230452270c0d5819b2232257c3278735223641fc0c080b2816b05040908005013e10040d8853b016a471c1478657017a077c11580910446270c0d5819b2396257c39a91cd211a454c34080b2817b10040a08121000a027c0d8828f071e471a05ac3bd02820484002809f0092096405e809700e602d205ec259077a05040908005013e08ac111819b12be02d611f915e8167144417a8456813f012403a846f012d02761c784350766475204ac0b304a608f47c04091824203dc0c980d1018e02540c981670122023c09080d30242088c0a080910356158c119869d036e064c06380d1031a082c37e941102321adc851879c8037048400d4091824202440d881950326031c0b381890282001407b80d1012a063410586fd282202d400d8ef102d502563a6809c812304840c980c702ce0244940950f0122059c0c9866f018e4a0409080f704460504236874d271a1582048c12101ee064c06380d101a61d3433282011d2a1ab2047c0532541018612d81a9083e0d3c0834025823e001605f81df036202540478089031a079c1f680fd0446001405d86fd087e496418780a507ba1e3c190936702d604fc0484005843606c41f680fd031a02fc0478005065e49641878275017a23dc26793350b820892002c1df012a0834116802503620fb40b7818d017e023c04480c104ea0384077809f012a00149dd81b107da03f410880c3020244b403040c3812a00149dd81b107da03f40614211866a0844061c0c3266a41cc10a4211820244b463382d5193903061168147041e131c0808d3318ce1b4c10840bf8182077c04a820d045a02fc126c24d23a610dc8ef424d880a11248f740c1812a10d40604001849a000213cc331000109de13e8000845708ac0004273852a0002113c2270001006600c8000820f041c00040d981b20002042c085000109ae17b800080830104000403f807e0002036c06d0001099e426800084cb0cac00040ef81de000212fc39f00010826104800084bb2c1c0004255869a0002127c80f0001091e6698000848b4be4000424187fa000211bc3590001026604c8000846b0fc40004233a98a0002118c31f00010096012800084530ddc00041ff83fe0002111c3970001)))) (q (q (ReplayFast.packedGroup 6 0x640da804b007206cc008848d00a1016679e836680a32acc20e8631272e3d92025c0190366049c063841f083a004431881b5272e262a01cc019004e06d40d981271566202c7b2807d272e18f431892fd084616ec088825a806b00640d981271566013c2118631036a171c7b2402b803206cc093814b009e108c31a92fd068205240138077042e08da00cc1b3036a0ae42ad81d280172ab40bf8b3c800f001c0c6811b0d6a00ac00381270236002c044801915664b9431880ec8033001c0c6800b036606e400380190242046c01a8039027e12d4025819b05d21cec699849f202a10dc808404b8236048400c8007001606e40d980350072360c0758631040241cc0784039823604840938019000e00ac00581b9036600d4044803900a2516413580cd0095014608b819b05d21cec028890d26a203fa028c79f02da41748f3859323b500e6090811b010d00d601a814704e2019401c80a904a2066a01cc091017607fc0758244806b04fc01a809107d900d60a185b109220c8410381588017001c00c811b0242002c08d8127000e00ac0a480350c6238047bb4035806a108a015c007031a046c35a80070032061c1e6802b06fe014401c808903660eea028c3ed01fa061c0938121023608b401a842304de0bcc0d98791029500e6090811b00170ae46c18538800f049c08d800b045a06f40a4814b03760064090836d06d60024086836501de271c2038059000e05cc1708f67060a3d4a004c127023608b40a481210d6a0ae403d84c7087e056c05d869d001205b4040400b837a052c0a481270236033c064836d06d6087c01c84ad076a26cc2118185001218c4700800b0442090a005c10d001500e60de814b0192033c1b6821f0242093c0f8836b0032046c01c810d039100e635a82b90102360c0b6845308b900662008051000201ac08d8121024e01440348449080a100400c82e9057246540de80a0803301ac08d8121024e0144034844b080a100404280830296006439d8d33014606ec7aa8039080203e40269353063653dc359805b00b20da4347851304aa0dc201cc0a30376046c20280510242049c034806b0106112c20080e118a6033401c812523f5028e035811b00a204840938069010a1004041801901431cec0c68d328107046c04140858236004c041c1bd02dd01ae08d8121024e01440348405093612741598013203606cc09f90cd28da418c0f58c0680d3112420080ef1b06291c0009459087e1d3c080863d0c6234cc15480a109360acc8b383172415014608d8449089610040138121022e1b140318051092e031c035814b0292020c0778d8300f6516421f8fdd1f1e3dfc2578fc30cf21a7415881550e6602040c483c7066e01a407488ac8107046c035805108020ae408c81c880d7014408d84010242021a028c11b0892101409381210122014417c849d0566020c0448d4d010a01ac0ff9019027e0912042d06f28b21d4a041c11b012210040908149010603bc03d843f06ca02ea041c40102360ae435a811b0802024415c80758e8e08d2028c11b012211242258401024201d40a5814900a203bc00c811b080a112c33282710d663da434a823d1ef501d608d8091037a0fb2035c145046901467c783651f921d0c69940398292046c0048013093600e415c84c700020cb201cc11b0026126c004844b080a048401c80ef058207fc12e8d33030a063402881bb1ea90146380867d00b100e608d806a80330064202844b1f1500667c484392305002608d872700121ad400987350e7604047c7843927064652004c0390032002408d808305d2040403a945900a21f9c07380211335020e393811b0d6900e600c83bd0072014605b874301a900e608d86370fce008401c40198236006431b80510b5a00843f381a680a3006408d86370073029c04140198236507c080873b0e721cd474f9187016e3a7420280e7232a01d44cd94588027021400c82db00264ad41da804f0079004e01c8439002500e6009808500320b6c0048efd088e0b5c28e823704bd004e042801905b600247d98da5086a0b5c009803903ba014201cc13b00a2052c01a851d09560d1a009c01905b6021400980a31fa200e40f140a3802600647d9843505ae369404282db0012028c3f38013018e399c07a40a3809e0ed412b82368027006416d80851f6610d416b937b068e4ad40278f3f0022004c7ab88870146503a042c019010a3ecc21b8fc0810b0fdc21c91f28033021400c8449056902c606e80c701b5021600c84010002021408e80b107663ef407380e5027a3e42072c01907663ef441e8f5f01ca3d3c26387510d69039607281eb28da301c1598149162d02c62258018810b003c035c10d0d69006600481370032021403580c7023e123401e8001009e04bc0cf80b1076a2524a118a3a825f04bc000406b826e01ac042cf151dc219a43b8406b80d600641318121003204dc8f188dd20b6243c008801d04c620f4862868901de07ac136406b823e006409b8009010a01ac120844702260b62035c009132201ac08e85bb088e14748fe4085897e006409b81130162029494f8347009e0a944ba8adb088e09ea00cc1371f4e3f043348019083a108408e8011121e04c401640198cd23694004848d007a08dc02784230a3a021446e8018826f0fdc7d38137071e3ef209bc113026e) (q (ReplayFast.packedGroup 6 0x6c41f68641005a017c1e6818706fe303a00bc005001a00940d883ed0c8204240148011002e02441978023005a4b3c0c3837f005e00cc8918096804700140068025005202aa00bc0c3002e04cc0068005004a06c41f68641021200a4008802320e61bf401692cf02c61c040178035201e40a40eb8ff4806b13b4306804c805f1bf404f9006805b042400886fd01fa00143cf813d2016401c0b6806700b9008e0068005004a06c41f6864101fa00441d69411030e27443cf8022802f0034002802503620fb432080fd005200441378017027a008c05583ad111a26d2011d00b008605b200bc005001a06c41f680fd04de18c41e6876f002e038c08592dc803f0014006802503620fb432080fd0052012451180f3041a4a840af841f058e15a4318826f011a007c152930f015600bc011837d005a1dbc00b92dd0a5608ba016c00d036204f416780c480470fb4002818707ca0f3c011401faa26015c06f400d80b2047c006836b030e058c5bc81c7038a275c1c28053029e065c00f852102f9003601a802d001a4eec0ce402d815e0164002879f1be203f41328205023a1072006c035033a0164057800d0382130c4c7803500b60db40b081cb023e079c0028011005a00fc10680dd011e01040be400d80b2016c1b68161015e001400881ad034a01844128945009e03dc01f800d082e0602030c05b035a069403f8059006a0db40b081cb023e079c0578005002206a412d8061005a0834950870100830194263810102da0102032c11f041a08140f380af00b20014008954d02d6544c0a8800c80b7016400281c7038a014c0a7807f128a06a202cc03501a501361738c66806b004401a86b506a200b2021c4df00b100d60028011007611b40fd820b006a09bc19e4035807600d40e2807f023e083405781c7029e03dc02181cb04ce01340c38163075a076c79e800a809b00140d481f5004500d60e5803b04ce086c07b846d0d260014008836d06d6186c01a833d27760974335804d098e4cccaa687c1001901360e681cb04ce00140088041002205b44cc8a53009a1cac39d918b02463e4a026c0952312048c7c84041820608844cc400d801a037c79e403b80221ad2002c005002200ec35a403d80d21b8201dc011000a02d40208202800b013401d803d007600142138121017a027201ec073017a18da01dc03b00b60db4035816106d608c40908141041a088c3808277007a1b84121403d82420194052403b80d601cc02d836d0462050408b803b041a064c01e8f3d0e02036c05c804f034201e201dc07300b60dac09e811706da01ac0b08231024234fc03783e307c2059c1ec81f7215e00ec4f180dd04f237dc03683df276501be08b827302f201a2036c2311a7e004406e83af04f237dc09c86fd05c501a61ec806902e501ae09080d280d307dc045405b824201cc0348121038a066402d8141023a13e405989d480d3092c032c121017a543a02dc5a50325016667087891a750146251828303ee30341aa8c20809b0474093802c808702640524023823602640148023043a04441e881df07ca0eb406f82d3001b042408681cb0019008e021811b0af6008c0e3814f035201fc0b4404382360264014804300fe01342bd81a9015e04240e59513261e002a026c043250a026410e92cd07a20f941d685b68087026408d89b102d2251410e40238132046c03888df0046045423a816880831ad4970866903f900e6361855f0f3500be0178039107e405a01cc53d03c900be7f290230a7e4072008c227031a00bc008872701ee010409a80bf033a1d340ec8f3d253e00e2020c02f031a01943938043026a0102021c0f711ba508c0b5404180ca00bc06980af007f030c4c84039814a032c19d402f80220194017814b01f60632017c10d001e01940178029155a034406381d5167900be008818d037a3cf2008c02f000e019401480110072014406f8059007e013447b81f2807f4c5401f4011807200bc093806501de243c014801101b655c41da805a8073010401c810d013500e601c802f00ca043408f80f5146a02c4a2c4041808200ba01cc02f00720ae4020c1bd031900e6923810d0ea900be03280a5005201a401c8043008200fc037802f05fd01060348041013a02bc1a040418072010c03583b50082031c08389cf01e5010601c804300ca0294014804080d700e40218065014a00a4035804181b60bfc020406b814a00e4034806d00de00be017811f07e900e6032806900d6067401c80f680d702fc189819c80d301940528029015e029406d843f121e18c4ab680d305fe010c0204065824207a202dc6ed0001016604880748073508c01c40518392508c0f1403d848e00a200ac0c7025212a4a23803d002a00441ba4039891a047c51d81e28057078c0f0802b0a560d5a01ad4f5255a0db4060400b80162cfa015c121003301440938019006a06bc01581b3036a01640e88ab3031a063c0c18f3d007101660138035032e049c00c80b90682047c0324051806a00ac00c81b3024e0144013819700b604ec073805900ca0d0202cc1e325020162032c04f094e108c10b863512f5016e0938019046a01466c7934f132204b40d192fd018e009c7ee404b820a3f1c21c91f6806b048401a403d894a4a0201cc7010dc20c441804035806a00640938039083e511c01e4039824e) (ReplayFast.packedGroup 4 0x47c11b848d02ea07b200fc00d0236004435a80050f3e002400380511e3e3c7400bc0070002003408d801100060784109812e801f0344084800e8017002c006811b000e001400881f1002b05ec063800280170034008811b06d6001c00281cb00160a0c226816c8017003408d8027036a234400886b502ba001c0048127000a020402582fb02263c7408f8014800f001c0064009801a00140088029034a0ebca4881b9030e0022000c00d000206940dd817080030f3c00681270022000408493f1298607240bb4001803e003408d8027002e002c06383cf024e001400881c9245a008c1f18025041200041348ab3054500963628063046e035c1ca80d91089008e063941113ae03641048845046d007e0c3800d0236001400e836b00160f3c1bf82b700550076006811b0075005e005800d0236253400e80ac8017003400381ef03ea0034005813d0236049c0028011002e0eb4a08823904d208640f880510d6a06da00bc0df015600ba006c00d004a005c00281b107da03f40848029015e002a00bc0af003e047c00b401f800a003401281b107da190407e80290022544c06f82ff075a50442bd81870f3e04f446f831d250a0ccc1308cf4802f007c002800d004a06c41f680290022005c0498047008a1ad404882a5038602ac002800d004a))) (q (ReplayFast.packedGroup 3 0xdd42ab81e28013002c1f6400781fa072c35a89bd1be207240954003800e003408d8011002a001c002800f0062002c0048001001a046c09380110036004c00186b505f60064087835d0e0200f454d90d30a8647d2009c00f000e0024000800d0236049c0028011002e015400b800d000a09bc08d80110d6a006c007800b000e00240938039013e107400981b3006e0ba200bd21b0035000e00d83cd0016001c0048001001a046c093800500221dbc35a82fb1e3e3c740018017298e008a00dc00d0012001c00e811b0016006a00ec005001a1e7c004800700a2000408d81270022007c95194c7003a3c7c78e80030047) (q (ReplayFast.packedGroup 1 0xc0e792cf11a215ec0c8818b0366001c00487e701ce00840058307001e097c00c400f801a000c46881b3023600440fc400b8222073c24685bb25fa) (ReplayFast.packedGroup 0 0x1001a046c09380050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37111 : (runProg 6 (evenMask 217) (s37111,get4 s37111 0) p37111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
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
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h76 h80 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z3310 96),(R Z6973 u88 88),(R u1 Z3 1)⟩,⟨(R (R u16 (R Z802 u12 12) 16) u32 32),(R (R Z4458 u60 60) u124 124),Z7820,(R (R u16 (R Z802 u12 12) 16) u32 32)⟩,⟨Z1712,(R (R Z5282 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2420 109),Z6178,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,Z7208,(R u65 Z130 65)⟩,⟨Z1109,(R (R Z4710 u60 60) u124 124),Z1109,Z1109⟩,⟨(R Z1866 u104 104),(R (R Z5548 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z3830,Z7513,Z334⟩,⟨Z1322,Z4859,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5760,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z6592,Z2786,Z2786⟩⟩,⟨⟨Z528,Z4176,(R Z7642 u88 88),Z528⟩,⟨(R u93 Z1486 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2270,Z5966,Z2270,Z2270⟩,⟨(R Z2996 u124 124),Z6813,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,Z7017,(R u65 Z27 65)⟩,⟨(R Z931 u84 84),Z4568,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,(R (R Z5311 u60 60) u124 124),Z1761,Z1761⟩,⟨(R (R Z2485 u80 80) u104 104),Z6238,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7309,(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z4756,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z5586,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6474 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z3881,Z7547,Z359⟩,⟨Z1354,(R (R Z4886 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2171,Z5798,Z2171,Z2171⟩,⟨(R u103 Z2832 103),Z6670,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z554,Z4213,(R Z7669 u88 88),Z554⟩,⟨(R u29 Z1506 29),Z5173,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),Z6839,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,Z7088,(R u1 Z45 1)⟩,⟨(R u20 Z992 20),Z4607,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1818,Z5464,Z1818,Z1818⟩,⟨(R u113 Z2514 113),(R Z6356 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3722,(R Z7342 u88 88),Z281⟩,⟨Z1186,Z4778,Z1186,Z1186⟩,⟨(R u103 Z2019 103),(R (R Z5640 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2720 113),Z6510,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4012,(R Z7568 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1388,Z4903,Z1388,Z1388⟩,⟨Z2199,Z5839,Z2199,Z2199⟩,⟨(R u40 Z2859 40),Z6728,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z4244 u60 60) u124 124),Z7688,(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6052,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,Z6869,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,Z7139,(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),Z4667,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1834,Z5499,Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6396,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z3793,Z7494,Z298⟩,⟨(R u20 Z1213 20),Z4814,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u40 Z2047 40),(R (R Z5677 u60 60) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2770,Z6552,Z2770,Z2770⟩⟩,⟨⟨(R Z481 u12 12),Z4123,Z7612,(R Z481 u12 12)⟩,⟨Z1412,Z5108,Z1412,Z1412⟩,⟨Z2236,(R (R Z5860 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4356,Z7749,(R Z719 u80 80)⟩,⟨(R u96 Z1639 96),Z5243,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 Z2363 109),Z6088,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3260,Z6925,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3320,(R Z6979 u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4476,Z7826,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5298,Z1734,Z1734⟩,⟨(R u109 Z2424 109),(R Z6186 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3595,(R Z7235 u88 88),(R u76 Z172 76)⟩,⟨Z1117,Z4716,Z1117,Z1117⟩,⟨(R Z1870 u104 104),(R (R Z5556 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3855,Z7520,(R u103 Z341 103)⟩,⟨Z1329,Z4864,Z1329,Z1329⟩,⟨Z2138,Z5774,Z2138,Z2138⟩,⟨Z2805,Z6632,Z2805,Z2805⟩⟩,⟨⟨(R Z536 u12 12),Z4182,(R Z7647 u88 88),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z5152,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2277 76),Z5980,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3018,(R Z6819 u88 88),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,Z7028,(R u65 Z31 65)⟩,⟨Z936,(R (R Z4578 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1786 u39 39),Z5425,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2491 49),Z6254,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3671,Z7314,Z247⟩,⟨Z1146,Z4763,Z1146,Z1146⟩,⟨Z1967,Z5596,Z1967,Z1967⟩,⟨Z2660,(R Z6482 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u40 Z363 40),Z3885,Z7551,(R u40 Z363 40)⟩,⟨Z1358,Z4890,Z1358,Z1358⟩,⟨Z2179,(R (R Z5804 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2841,Z6680,Z2841,Z2841⟩⟩,⟨⟨Z564,Z4220,(R Z7674 u88 88),Z564⟩,⟨(R u29 Z1510 29),Z5177,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z6016,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6845,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z7092,(R u65 Z65 65)⟩,⟨(R u20 Z996 20),(R (R Z4612 u60 60) u124 124),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1822,Z5469,Z1822,Z1822⟩,⟨(R u113 Z2518 113),Z6366,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z3729,Z7363,Z286⟩,⟨Z1193,Z4782,Z1193,Z1193⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5647 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2738,Z6518,Z2738,Z2738⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4025,(R Z7574 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1394,(R (R Z5070 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨Z2868,(R Z6736 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4250,Z7699,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2335 45),Z6062,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z6873,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,Z7155,(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),(R (R Z4683 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R Z6403 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3799,Z7500,Z314⟩,⟨Z1254,(R (R Z4823 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u40 (R Z2051 u39 39) 40),Z5694,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2774,Z6560,Z2774,Z2774⟩⟩,⟨⟨(R u76 Z489 76),Z4135,Z7620,(R u76 Z489 76)⟩,⟨(R u76 Z1442 76),Z5113,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2240,(R (R Z5866 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨Z724,Z4384,Z7759,Z724⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5253,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2382,Z6114,Z2382,Z2382⟩,⟨Z3266,(R Z6947 u88 88),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z6992,(R u65 Z19 65)⟩,⟨Z883,(R (R Z4502 u60 60) u124 124),Z7836,Z883⟩,⟨Z1749,Z5302,Z1749,Z1749⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6198,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩⟩,⟨⟨Z180,Z3632,Z7251,Z180⟩,⟨Z1121,(R (R Z4724 u60 60) u124 124),Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z5572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),(R Z6454 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3873,Z7528,(R u103 Z345 103)⟩,⟨Z1335,Z4870,Z1335,Z1335⟩,⟨Z2152,Z5781,Z2152,Z2152⟩,⟨(R u103 Z2819 103),Z6652,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z543 76),Z4187,(R Z7651 u88 88),(R u76 Z543 76)⟩,⟨(R u93 Z1494 93),Z5158,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u76 Z2286 76),Z5988,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3038,(R Z6824 u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,Z7039,(R u1 Z36 1)⟩,⟨Z980,Z4588,Z980,Z980⟩,⟨(R u103 Z1796 103),Z5434,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2506 113),Z6284,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3691,Z7318,Z263⟩,⟨Z1155,Z4767,Z1155,Z1155⟩,⟨(R Z1971 u104 104),Z5620,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2677 u84 84),(R Z6488 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z367 16),Z3981,Z7555,(R u16 Z367 16)⟩,⟨Z1368,(R (R Z4895 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2184,Z5810,Z2184,Z2184⟩,⟨Z2847,Z6684,Z2847,Z2847⟩⟩,⟨⟨(R u76 Z599 76),Z4232,(R Z7678 u88 88),(R u76 Z599 76)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5181,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2322 109),Z6026,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z6850,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7101,(R u65 Z69 65)⟩,⟨(R u20 Z1000 20),Z4619,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1826,Z5477,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3737,Z7380,Z290⟩,⟨(R Z1198 u88 88),Z4804,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5652,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2750,Z6534,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z4036,Z7578,(R u65 Z440 65)⟩,⟨Z1401,Z5093,Z1401,Z1401⟩,⟨Z2218,(R (R Z5851 u60 60) u124 124),Z2218,Z2218⟩,⟨(R (R Z2890 u88 88) u104 104),Z6745,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4323,Z7725,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5220,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2339 45),Z6068,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,Z6877,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z7170,(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z4694,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5516,Z1852,Z1852⟩,⟨(R u113 Z2555 113),Z6410,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3813,(R Z7505 u88 88),(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),Z4839,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5700,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨Z2778,Z6566,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z498 76),Z4144,Z7630,(R u76 Z498 76)⟩,⟨(R u29 Z1471 29),Z5121,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,(R (R Z5870 u60 60) u124 124),Z2244,Z2244⟩,⟨Z2979,Z6803,Z2979,Z2979⟩⟩,⟨⟨(R Z772 u80 80),Z4422,Z7777,(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5270,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),Z6130,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3293,Z6952,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z7003,(R u65 Z23 65)⟩,⟨Z926,Z4553,Z7847,Z926⟩,⟨Z1755,Z5306,Z1755,Z1755⟩,⟨Z2473,Z6216,Z2473,Z2473⟩⟩,⟨⟨Z194,Z3639,Z7285,Z194⟩,⟨Z1138,Z4731,Z1138,Z1138⟩,⟨(R u40 Z1925 40),Z5579,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2613 113),(R Z6466 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3877,Z7534,(R u16 Z355 16)⟩,⟨Z1347,Z4874,Z1347,Z1347⟩,⟨Z2159,(R (R Z5787 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2823 103),Z6660,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z547 76),Z4198,(R Z7658 u88 88),(R u76 Z547 76)⟩,⟨(R u93 Z1498 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),Z5996,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,(R Z6828 u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,(R Z7083 u88 88),(R u1 Z40 1)⟩,⟨(R Z986 u84 84),Z4601,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,(R (R Z5440 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2510 113),Z6351,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3712,(R Z7332 u88 88),Z270⟩,⟨Z1170,Z4772,Z1170,Z1170⟩,⟨Z1975,Z5633,Z1975,Z1975⟩,⟨Z2681,Z6496,Z2681,Z2681⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z3994,Z7560,(R u40 (R u16 Z371 16) 40)⟩,⟨Z1381,Z4899,Z1381,Z1381⟩,⟨Z2188,(R (R Z5814 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u40 Z2854 40),Z6712,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u76 Z606 76),Z4239,(R Z7683 u88 88),(R u76 Z606 76)⟩,⟨(R u93 Z1534 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6038,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3181,Z6855,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7115 u88 88),Z88⟩,⟨(R u20 Z1004 20),Z4660,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1830 40),(R (R Z5491 u60 60) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2527 49),Z6386,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z294,Z3765,(R Z7489 u88 88),Z294⟩,⟨Z1205,Z4809,Z1205,Z1205⟩,⟨(R u40 Z2043 40),(R (R Z5669 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2763,Z6544,Z2763,Z2763⟩⟩,⟨⟨Z455,Z4044,Z7586,Z455⟩,⟨Z1408,Z5098,Z1408,Z1408⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨(R u113 Z2921 113),(R Z6767 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z4336,Z7738,Z696⟩,⟨(R u93 Z1592 93),Z5234,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2359 109),Z6080,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3245,(R Z6889 u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R Z7203 u88 88),(R u65 Z126 65)⟩,⟨Z1099,(R (R Z4700 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1859,Z5527,Z1859,Z1859⟩,⟨Z2575,Z6424,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z330 103),Z3821,(R Z7509 u88 88),(R u103 Z330 103)⟩,⟨(R u93 Z1299 93),Z4845,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,Z6578,Z2782,Z2782⟩⟩,⟨⟨Z502,Z4168,(R Z7636 u88 88),Z502⟩,⟨(R u29 Z1477 29),Z5128,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5956,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2991,Z6808,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z781 16),Z4446,Z7786,(R u16 Z781 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5274 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6148,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u96 Z3300 96),(R Z6959 u88 88),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3311 u124 124),(R Z6975 u88 88),(R u1 Z4 1)⟩,⟨(R (R u16 (R Z803 u12 12) 16) u32 32),(R (R Z4459 u60 60) u124 124),Z7821,(R (R u16 (R Z803 u12 12) 16) u32 32)⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z139,Z3591,Z7209,Z139⟩,⟨Z1111,(R (R Z4711 u60 60) u124 124),Z1111,Z1111⟩,⟨(R Z1867 u104 104),Z5552,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3843,Z7515,(R u103 Z335 103)⟩,⟨Z1323,Z4861,Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z5768,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6596,Z2787,Z2787⟩⟩,⟨⟨Z531,(R (R Z4178 u60 60) u124 124),(R Z7643 u88 88),Z531⟩,⟨(R u93 Z1487 93),Z5136,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u76 Z2272 76),Z5974,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z2997,Z6815,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7020,(R u65 Z28 65)⟩,⟨(R Z932 u84 84),Z4572,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1762,Z5312,Z1762,Z1762⟩,⟨(R (R Z2486 u80 80) u104 104),Z6240,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,Z7310,(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),Z4758,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,Z5588,Z1949,Z1949⟩,⟨Z2628,(R Z6476 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u40 Z360 40),Z3882,Z7548,(R u40 Z360 40)⟩,⟨Z1355,Z4887,Z1355,Z1355⟩,⟨Z2176,(R (R Z5799 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u103 Z2833 103),Z6672,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z555,Z4215,(R Z7671 u88 88),Z555⟩,⟨(R u29 Z1507 29),Z5174,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6010,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),Z6841,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z7089,(R u65 Z62 65)⟩,⟨(R u20 Z993 20),Z4608,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u40 Z1819 40),Z5466,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2515 113),Z6358,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3725,Z7356,Z282⟩,⟨Z1187,Z4779,Z1187,Z1187⟩,⟨(R u103 Z2020 103),Z5641,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2731,Z6512,Z2731,Z2731⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4015,(R Z7571 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1389,Z5060,Z1389,Z1389⟩,⟨Z2209,(R (R Z5840 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u40 Z2860 40),Z6729,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4246,Z7691,(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1565 29),Z5192,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),(R Z6054 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,Z6870,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3530,Z7140,(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),Z4671,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u40 Z1835 40),(R (R Z5500 u60 60) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2532 49),Z6398,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,Z3794,Z7495,Z299⟩,⟨(R u20 Z1214 20),Z4817,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u40 Z2048 40),Z5688,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2771,Z6554,Z2771,Z2771⟩⟩,⟨⟨(R Z483 u12 12),Z4124,Z7614,(R Z483 u12 12)⟩,⟨Z1413,Z5110,Z1413,Z1413⟩,⟨Z2237,(R (R Z5861 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u113 Z2939 113),(R Z6794 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4358 u60 60) u124 124),Z7754,(R Z720 u80 80)⟩,⟨(R u96 Z1645 96),(R (R Z5244 u60 60) u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u109 Z2364 109),Z6092,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3261,Z6926,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R Z6980 u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4479,Z7833,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5299,Z1735,Z1735⟩,⟨Z2435,(R Z6188 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z174,Z3596,(R Z7237 u88 88),Z174⟩,⟨Z1118,Z4719,Z1118,Z1118⟩,⟨Z1871,Z5568,Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z6448,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3861,Z7522,(R u103 Z342 103)⟩,⟨Z1330,(R (R Z4865 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2145,(R (R Z5776 u60 60) u124 124),Z2145,Z2145⟩,⟨(R Z2810 u39 39),Z6636,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z539 76),Z4183,(R Z7648 u88 88),(R u76 Z539 76)⟩,⟨(R u93 Z1491 93),Z5153,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2279,(R Z5982 u88 88),Z2279,Z2279⟩,⟨(R Z3020 u60 60),(R Z6820 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7029,(R u65 Z32 65)⟩,⟨(R u20 Z941 20),(R (R Z4579 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1787 u39 39),Z5426,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2495 49),Z6256,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z255,Z3675,Z7315,Z255⟩,⟨(R Z1147 u88 88),Z4764,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z5608,Z1968,Z1968⟩,⟨Z2666,(R Z6484 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u16 Z364 16),Z3886,Z7552,(R u16 Z364 16)⟩,⟨Z1359,(R (R Z4891 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2180,Z5807,Z2180,Z2180⟩,⟨(R u40 Z2843 40),Z6681,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u76 Z593 76),Z4227,(R Z7675 u88 88),(R u76 Z593 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5178,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2319 109),Z6020,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6846,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,Z7093,(R u65 Z66 65)⟩,⟨(R u20 Z997 20),Z4615,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u40 Z1823 40),(R (R Z5470 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2519 113),Z6368,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z287,Z3732,Z7364,Z287⟩,⟨(R Z1195 u88 88),Z4783,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5648,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2742,Z6524,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4027,(R Z7575 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z5071,Z1395,Z1395⟩,⟨Z2214,Z5846,Z2214,Z2214⟩,⟨Z2871,Z6741,Z2871,Z2871⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4252,Z7700,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5217,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6064,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z6874,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,Z7160,(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z4684 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R (R Z5506 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R Z6404 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z3800,(R Z7501 u88 88),Z317⟩,⟨(R u29 Z1255 29),Z4824,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R (R Z5695 u60 60) u124 124),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z2775,Z6561,Z2775,Z2775⟩⟩,⟨⟨Z492,Z4136,Z7622,Z492⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5115,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨Z2241,(R (R Z5867 u60 60) u124 124),Z2241,Z2241⟩,⟨(R Z2967 u60 60),Z6799,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4402,Z7760,(R u16 Z729 16)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R (R Z5255 u60 60) u124 124),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u45 Z2383 45),Z6120,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3267,Z6948,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,Z6994,(R u65 Z20 65)⟩,⟨(R u20 Z894 20),(R (R Z4503 u60 60) u124 124),Z7841,(R u20 Z894 20)⟩,⟨Z1751,Z5303,Z1751,Z1751⟩,⟨(R u16 Z2454 16),Z6208,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u76 Z182 76),Z3633,Z7254,(R u76 Z182 76)⟩,⟨Z1127,(R (R Z4726 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5574 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2604 113),(R Z6456 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3874,Z7530,(R u103 Z346 103)⟩,⟨Z1342,Z4871,Z1342,Z1342⟩,⟨Z2156,Z5782,Z2156,Z2156⟩,⟨Z2820,Z6654,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z544 76),Z4188,(R Z7653 u88 88),(R u76 Z544 76)⟩,⟨(R u93 Z1495 93),Z5159,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2289 u124 124),Z5990,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3042,(R Z6825 u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,Z7054,(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z4595,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1797 103),Z5437,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2507 113),Z6286,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3707,Z7319,Z267⟩,⟨Z1158,Z4769,Z1158,Z1158⟩,⟨(R Z1972 u104 104),Z5621,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6490 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z3983,Z7556,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1369,Z4896,Z1369,Z1369⟩,⟨Z2185,(R (R Z5811 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u40 Z2850 40),Z6692,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u76 Z600 76),Z4234,(R Z7679 u88 88),(R u76 Z600 76)⟩,⟨(R u93 Z1531 93),Z5183,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6028,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3169,Z6851,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R Z7111 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z1001 20),Z4652,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1827,(R (R Z5478 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6380,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3739,Z7385,Z291⟩,⟨(R Z1199 u88 88),Z4806,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2029 103),Z5665,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2754,Z6535,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4038 u60 60) u124 124),Z7579,(R u65 Z441 65)⟩,⟨Z1404,Z5095,Z1404,Z1404⟩,⟨Z2219,Z5852,Z2219,Z2219⟩,⟨(R (R Z2891 u88 88) u104 104),Z6754,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4331,Z7734,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5230,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2356 109),Z6074,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3235,Z6881,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7174,(R u65 Z117 65)⟩,⟨Z1091,Z4696,Z1091,Z1091⟩,⟨Z1853,(R (R Z5518 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6412,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3816,(R Z7506 u88 88),(R Z325 u39 39)⟩,⟨(R u93 Z1286 93),Z4840,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2056 40),Z5701,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2779,Z6568,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z499 76),Z4155,Z7631,(R u76 Z499 76)⟩,⟨(R u29 Z1473 29),Z5122,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z5871,Z2247,Z2247⟩,⟨Z2982,Z6805,Z2982,Z2982⟩⟩,⟨⟨(R Z773 u80 80),Z4432,Z7782,(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5271,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6131,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u96 Z3294 96),Z6953,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z7004,(R u65 Z24 65)⟩,⟨Z927,Z4556,Z927,Z927⟩,⟨Z1756,(R (R Z5307 u60 60) u124 124),Z1756,Z1756⟩,⟨(R Z2482 u104 104),Z6218,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z7290,(R u1 Z195 1)⟩,⟨Z1139,Z4751,Z1139,Z1139⟩,⟨(R u40 Z1936 40),Z5580,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2614 113),(R Z6468 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,Z3878,Z7536,Z356⟩,⟨Z1348,Z4875,Z1348,Z1348⟩,⟨Z2162,Z5788,Z2162,Z2162⟩,⟨(R u103 Z2827 103),Z6664,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z548 76),Z4200,(R Z7659 u88 88),(R u76 Z548 76)⟩,⟨(R u93 Z1499 93),Z5163,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2308 45),Z6002,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3046 u124 124),Z6829,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,Z7084,(R u1 Z41 1)⟩,⟨Z988,Z4603,Z988,Z988⟩,⟨(R u103 Z1808 103),Z5441,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2511 113),Z6352,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z3716,(R Z7334 u88 88),Z275⟩,⟨Z1171,Z4774,Z1171,Z1171⟩,⟨(R Z1976 u104 104),(R (R Z5635 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2682 49),Z6500,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u40 Z372 40),Z3999,Z7564,(R u40 Z372 40)⟩,⟨Z1382,Z4900,Z1382,Z1382⟩,⟨Z2189,(R (R Z5815 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u40 Z2856 40),Z6713,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u76 Z607 76),Z4240,(R Z7684 u88 88),(R u76 Z607 76)⟩,⟨(R u93 Z1535 93),Z5188,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z6046,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3182,Z6863,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z7132,(R u1 Z89 1)⟩,⟨(R u20 Z1005 20),(R (R Z4662 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1831 40),Z5493,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2528 49),Z6388,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z3767,Z7490,Z295⟩,⟨(R u20 Z1207 20),(R (R Z4810 u60 60) u124 124),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 Z2044 40),Z5670,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2764,Z6546,Z2764,Z2764⟩⟩,⟨⟨Z459,Z4047,Z7591,Z459⟩,⟨Z1409,(R (R Z5099 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,⟨(R u113 Z2927 113),Z6769,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z714,Z4343,Z7739,Z714⟩,⟨(R u93 Z1593 93),Z5237,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z6082,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3246,(R Z6905 u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7204,(R u65 Z127 65)⟩,⟨Z1105,Z4703,Z1105,Z1105⟩,⟨Z1860,Z5542,Z1860,Z1860⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z3823,(R Z7510 u88 88),Z331⟩,⟨Z1304,(R (R Z4846 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z5754,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z6580,Z2783,Z2783⟩⟩,⟨⟨Z503,Z4170,(R Z7637 u88 88),Z503⟩,⟨(R u29 Z1483 29),Z5129,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5958,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z2993 u124 124),Z6809,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z786 16),Z4451,Z7789,(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5276,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z6150,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3304,Z6961,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R Z6976 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4460 u60 60) u124 124),Z7823,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5294,Z1730,Z1730⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6182,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z141,Z3593,Z7221,Z141⟩,⟨Z1114,(R (R Z4712 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1868,Z5554,Z1868,Z1868⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3852,Z7516,(R u103 Z336 103)⟩,⟨Z1327,Z4862,Z1327,Z1327⟩,⟨Z2133,Z5770,Z2133,Z2133⟩,⟨Z2796,Z6600,Z2796,Z2796⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4179 u60 60) u124 124),(R Z7645 u88 88),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),Z5137,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2273,Z5976,Z2273,Z2273⟩,⟨(R Z2998 u124 124),Z6817,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7022,(R u65 Z29 65)⟩,⟨(R Z933 u84 84),Z4576,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1763,Z5422,Z1763,Z1763⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6246 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z7311,(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),Z4759,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1956,Z5593,Z1956,Z1956⟩,⟨(R u20 Z2647 20),(R Z6478 u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u16 Z361 16),Z3883,Z7549,(R u16 Z361 16)⟩,⟨Z1356,Z4888,Z1356,Z1356⟩,⟨Z2177,Z5800,Z2177,Z2177⟩,⟨Z2835,Z6676,Z2835,Z2835⟩⟩,⟨⟨Z556,Z4216,(R Z7672 u88 88),Z556⟩,⟨(R u29 Z1508 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6012,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6842,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z7090,(R u65 Z63 65)⟩,⟨(R u20 Z994 20),(R (R Z4610 u60 60) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z284,Z3726,Z7357,Z284⟩,⟨Z1190,Z4780,Z1190,Z1190⟩,⟨(R u103 Z2021 103),(R (R Z5644 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4016,(R Z7572 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1391,Z5067,Z1391,Z1391⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨Z2862,Z6734,Z2862,Z2862⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4247,Z7692,(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1566 29),Z5213,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),(R Z6056 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,Z6871,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7152,(R u1 Z100 1)⟩,⟨Z1042,Z4679,Z1042,Z1042⟩,⟨(R u40 Z1836 40),Z5501,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2549 113),Z6400,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3795,Z7496,Z300⟩,⟨Z1217,Z4819,Z1217,Z1217⟩,⟨(R u40 Z2049 40),(R (R Z5690 u60 60) u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2772,Z6556,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z486 76),Z4130,Z7617,(R u76 Z486 76)⟩,⟨(R u20 Z1415 20),Z5111,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2238,(R (R Z5863 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2942,Z6795,Z2942,Z2942⟩⟩,⟨⟨(R Z721 u80 80),Z4364,Z7756,(R Z721 u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5248,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u109 Z2365 109),Z6094,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,Z6930,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3323,Z6982,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4487,Z7834,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5300 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6190,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩⟩,⟨⟨(R u76 Z176 76),Z3613,Z7239,(R u76 Z176 76)⟩,⟨Z1119,(R (R Z4722 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5570,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),(R Z6450 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z3866,Z7524,Z343⟩,⟨Z1332,Z4866,Z1332,Z1332⟩,⟨Z2150,Z5779,Z2150,Z2150⟩,⟨(R u103 Z2816 103),Z6640,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u76 Z541 76),Z4184,(R Z7649 u88 88),(R u76 Z541 76)⟩,⟨(R u93 Z1492 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u76 Z2281 76),(R Z5984 u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3023 u60 60),(R Z6822 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,Z7034,(R u65 Z34 65)⟩,⟨Z962,(R (R Z4580 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1788 u39 39),Z5427,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2498 49),Z6270,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z261,Z3689,Z7316,Z261⟩,⟨Z1148,(R (R Z4765 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1969,Z5612,Z1969,Z1969⟩,⟨(R Z2675 u124 124),(R Z6486 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z365,Z3979,Z7553,Z365⟩,⟨Z1360,Z4893,Z1360,Z1360⟩,⟨Z2182,(R (R Z5808 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2844,Z6682,Z2844,Z2844⟩⟩,⟨⟨(R u76 Z594 76),Z4228,(R Z7676 u88 88),(R u76 Z594 76)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5179,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2320 109),Z6022,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6847,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R Z7095 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z998 20),Z4616,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u40 Z1824 40),Z5475,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2521 113),Z6374,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z288,Z3733,Z7365,Z288⟩,⟨(R Z1196 u88 88),Z4801,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5650 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2748,Z6530,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z4030,(R Z7576 u88 88),(R u1 Z408 1)⟩,⟨Z1396,Z5072,Z1396,Z1396⟩,⟨Z2215,(R (R Z5847 u60 60) u124 124),Z2215,Z2215⟩,⟨Z2877,Z6742,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4320,Z7702,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5218,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2337 45),Z6065,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3216,Z6875,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7164,(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R (R Z5507 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6406,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z3810,(R Z7502 u88 88),Z321⟩,⟨(R u29 Z1266 29),Z4831,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5698,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2776,Z6562,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z496 76),Z4138,Z7625,(R u76 Z496 76)⟩,⟨(R u96 (R u76 Z1451 76) 96),Z5117,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R Z2970 u60 60),Z6800,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z750,Z4406,Z7761,Z750⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z5256,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u45 Z2385 45),(R Z6122 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3272,Z6949,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,Z6995,(R u65 Z21 65)⟩,⟨(R u20 Z896 20),(R (R Z4504 u60 60) u124 124),Z7844,(R u20 Z896 20)⟩,⟨Z1753,(R (R Z5304 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6210,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩⟩,⟨⟨(R u76 Z185 76),Z3635,Z7272,(R u76 Z185 76)⟩,⟨Z1128,(R (R Z4727 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5577,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2605 113),(R Z6458 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z347,Z3875,Z7532,Z347⟩,⟨Z1343,Z4872,Z1343,Z1343⟩,⟨Z2157,(R (R Z5783 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u103 Z2821 103),Z6656,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z545 76),Z4194,(R Z7654 u88 88),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),Z5160,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5992,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R Z6826 u88 88),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7066,(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z4596,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1798 103),Z5438,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2508 113),Z6292,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3708,(R Z7320 u88 88),Z268⟩,⟨Z1167,Z4770,Z1167,Z1167⟩,⟨(R Z1973 u104 104),(R (R Z5622 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6492 u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u40 Z369 40),Z3984,Z7558,(R u40 Z369 40)⟩,⟨Z1370,Z4897,Z1370,Z1370⟩,⟨Z2186,Z5812,Z2186,Z2186⟩,⟨(R u40 Z2852 40),Z6694,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u76 Z601 76),Z4235,(R Z7680 u88 88),(R u76 Z601 76)⟩,⟨(R u93 Z1532 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6030,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3179,Z6853,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3471,(R Z7112 u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z1002 20),Z4655,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1828,Z5480,Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6382,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3756,Z7386,Z292⟩,⟨(R u20 Z1202 20),Z4807,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u40 Z2041 40),Z5667,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2757,Z6536,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4039 u60 60) u124 124),Z7582,(R u65 Z447 65)⟩,⟨Z1406,Z5096,Z1406,Z1406⟩,⟨Z2220,Z5853,Z2220,Z2220⟩,⟨(R (R Z2892 u88 88) u104 104),Z6755,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z671,Z4332,Z7735,Z671⟩,⟨(R u93 Z1590 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),Z6076,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z6882,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,Z7185,(R u65 Z118 65)⟩,⟨Z1095,(R (R Z4698 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1854,Z5522,Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3817,(R Z7507 u88 88),Z328⟩,⟨(R u93 Z1287 93),Z4842,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R (R Z5702 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2780,Z6574,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z500 76),Z4156,(R Z7633 u88 88),(R u76 Z500 76)⟩,⟨(R u29 Z1474 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2253,(R (R Z5872 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2989,(R Z6806 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z774 u80 80),Z4436,Z7784,(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),Z6132,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3298,Z6954,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,Z7007,(R u65 Z25 65)⟩,⟨Z929,Z4564,Z929,Z929⟩,⟨Z1759,Z5308,Z1759,Z1759⟩,⟨(R (R Z2483 u80 80) u104 104),Z6226,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7307,(R u65 Z221 65)⟩,⟨Z1140,Z4753,Z1140,Z1140⟩,⟨(R u40 Z1937 40),(R (R Z5581 u60 60) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2615 113),(R Z6470 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3879,Z7537,(R u40 Z357 40)⟩,⟨Z1349,Z4884,Z1349,Z1349⟩,⟨Z2164,Z5796,Z2164,Z2164⟩,⟨(R u103 Z2829 103),Z6666,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z550,Z4203,(R Z7667 u88 88),Z550⟩,⟨Z1500,Z5164,Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z6004,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),Z6833,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7085,(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z4604,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1809 103),Z5449,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2512 113),(R Z6354 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3718,(R Z7336 u88 88),Z276⟩,⟨Z1172,Z4775,Z1172,Z1172⟩,⟨(R u103 Z2015 103),Z5636,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2708 113),Z6506,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4003,Z7565,(R u40 (R u16 Z373 16) 40)⟩,⟨Z1383,(R (R Z4901 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2197,Z5816,Z2197,Z2197⟩,⟨(R u40 Z2857 40),(R Z6719 u88 88),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4242 u60 60) u124 124),(R Z7685 u88 88),(R u76 Z611 76)⟩,⟨(R u93 Z1536 93),Z5189,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z6048,Z2329,Z2329⟩,⟨Z3183,Z6864,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,Z7135,(R u1 Z90 1)⟩,⟨(R u20 Z1006 20),(R (R Z4663 u60 60) u124 124),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1832,Z5494,Z1832,Z1832⟩,⟨(R u49 Z2529 49),Z6392,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3773,Z7491,Z296⟩,⟨(R u20 Z1208 20),Z4811,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 Z2045 40),Z5673,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨Z466,Z4048,Z7594,Z466⟩,⟨Z1410,Z5100,Z1410,Z1410⟩,⟨Z2229,(R (R Z5857 u60 60) u124 124),Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z6773,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z715,Z4344,Z7740,Z715⟩,⟨(R u93 Z1594 93),Z5241,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),Z6084,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3258,Z6918,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7205,(R u65 Z128 65)⟩,⟨Z1107,Z4706,Z1107,Z1107⟩,⟨Z1864,Z5544,Z1864,Z1864⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,Z3825,(R Z7511 u88 88),Z332⟩,⟨Z1307,Z4847,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z5757,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z6584,Z2784,Z2784⟩⟩,⟨⟨Z510,Z4174,(R Z7638 u88 88),Z510⟩,⟨(R u93 Z1484 93),Z5131,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5960,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2994 u124 124),Z6811,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4454,Z7818,(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5280,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6152,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u96 Z3305 96),Z6965,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R Z6977 u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4462,Z7825,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R (R Z5295 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6184,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3594,Z7224,(R Z163 u12 12)⟩,⟨Z1116,Z4715,Z1116,Z1116⟩,⟨(R Z1869 u104 104),Z5555,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3854,Z7517,Z340⟩,⟨Z1328,Z4863,Z1328,Z1328⟩,⟨Z2136,(R (R Z5771 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2802,Z6630,Z2802,Z2802⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4180 u60 60) u124 124),(R Z7646 u88 88),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),Z5148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u76 Z2275 76),Z5978,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2999,(R Z6818 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7025,(R u65 Z30 65)⟩,⟨Z934,(R (R Z4577 u60 60) u124 124),Z934,Z934⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R u49 Z2490 49),(R Z6248 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3651,Z7313,Z244⟩,⟨(R Z1145 u88 88),Z4761,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1957,(R (R Z5595 u60 60) u124 124),Z1957,Z1957⟩,⟨(R Z2649 u60 60),(R Z6480 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z3884,Z7550,(R u40 (R u16 Z362 16) 40)⟩,⟨Z1357,Z4889,Z1357,Z1357⟩,⟨Z2178,Z5801,Z2178,Z2178⟩,⟨Z2840,Z6677,Z2840,Z2840⟩⟩,⟨⟨Z557,Z4219,(R Z7673 u88 88),Z557⟩,⟨(R u29 Z1509 29),Z5176,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z6014,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6843,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z7091,(R u65 Z64 65)⟩,⟨(R u20 Z995 20),(R (R Z4611 u60 60) u124 124),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1821,Z5468,Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z285,Z3727,Z7360,Z285⟩,⟨Z1192,(R (R Z4781 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u103 Z2022 103),Z5645,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2736,Z6516,Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4023,(R Z7573 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1393,Z5068,Z1393,Z1393⟩,⟨Z2211,(R (R Z5844 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2867,Z6735,Z2867,Z2867⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4248,Z7698,(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1567 29),Z5215,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6058,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,Z6872,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3533,Z7154,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R (R Z4682 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1837 40),(R (R Z5503 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2550 113),(R Z6402 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3797,Z7498,Z308⟩,⟨(R u20 Z1220 20),Z4821,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u40 Z2050 40),Z5693,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2773,Z6558,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z488 76),Z4132,Z7618,(R u76 Z488 76)⟩,⟨(R u96 Z1440 96),(R (R Z5112 u60 60) u124 124),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,Z5864,Z2239,Z2239⟩,⟨Z2946,Z6796,Z2946,Z2946⟩⟩,⟨⟨Z722,Z4374,Z7757,Z722⟩,⟨(R u96 (R Z1654 u88 88) 96),Z5252,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨Z2381,Z6098,Z2381,Z2381⟩,⟨Z3264,Z6946,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z6987,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4495,Z7835,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5301,Z1737,Z1737⟩,⟨(R u40 Z2452 40),Z6194,(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨(R u76 Z178 76),Z3620,Z7248,(R u76 Z178 76)⟩,⟨Z1120,(R (R Z4723 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u109 Z1905 109),Z5571,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),(R Z6452 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3868,Z7525,(R u103 Z344 103)⟩,⟨Z1333,Z4869,Z1333,Z1333⟩,⟨Z2151,(R (R Z5780 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2817,Z6644,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z542 76),Z4186,(R Z7650 u88 88),(R u76 Z542 76)⟩,⟨(R u93 Z1493 93),Z5155,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u76 Z2283 76),Z5986,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3037,(R Z6823 u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z35,Z3386,Z7036,Z35⟩,⟨Z979,Z4587,Z979,Z979⟩,⟨Z1789,(R (R Z5428 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z6276,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3690,Z7317,Z262⟩,⟨Z1154,Z4766,Z1154,Z1154⟩,⟨Z1970,(R (R Z5614 u60 60) u124 124),Z1970,Z1970⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6487 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u40 Z366 40),Z3980,Z7554,(R u40 Z366 40)⟩,⟨Z1363,Z4894,Z1363,Z1363⟩,⟨Z2183,Z5809,Z2183,Z2183⟩,⟨(R u40 Z2846 40),Z6683,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u76 Z595 76),Z4231,(R Z7677 u88 88),(R u76 Z595 76)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5180 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2321 109),Z6024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6849,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z7100,(R u65 Z68 65)⟩,⟨(R u20 Z999 20),Z4618,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u40 Z1825 40),Z5476,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2522,Z6376,Z2522,Z2522⟩⟩,⟨⟨Z289,Z3735,Z7377,Z289⟩,⟨(R Z1197 u88 88),Z4803,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5651 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2749,Z6532,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z4035,(R Z7577 u88 88),(R u65 Z434 65)⟩,⟨Z1400,Z5090,Z1400,Z1400⟩,⟨Z2217,(R (R Z5850 u60 60) u124 124),Z2217,Z2217⟩,⟨(R (R Z2889 u88 88) u104 104),Z6743,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,Z7718,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5219 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 Z2338 45),Z6066,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3233,Z6876,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,Z7165,(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5508,Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z6408,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3811,(R Z7503 u88 88),(R Z322 u39 39)⟩,⟨(R u29 Z1267 29),(R (R Z4835 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 (R Z2054 u39 39) 40),(R (R Z5699 u60 60) u124 124),(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨Z2777,Z6564,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z497 76),Z4139,Z7629,(R u76 Z497 76)⟩,⟨(R u29 Z1470 29),Z5120,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,(R (R Z5869 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2978,Z6801,Z2978,Z2978⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4410 u60 60) u124 124),Z7776,(R Z771 u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z5268,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u45 Z2386 45),(R Z6124 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3278,Z6950,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,Z7002,(R u65 Z22 65)⟩,⟨Z908,Z4507,Z7846,Z908⟩,⟨Z1754,Z5305,Z1754,Z1754⟩,⟨Z2467,Z6212,Z2467,Z2467⟩⟩,⟨⟨(R Z190 u84 84),Z3637,Z7280,(R Z190 u84 84)⟩,⟨Z1131,(R (R Z4728 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1924,(R (R Z5578 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R Z6460 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3876,Z7533,Z353⟩,⟨Z1344,(R (R Z4873 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2158,(R (R Z5786 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2822,Z6658,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z546 76),Z4195,(R Z7655 u88 88),(R u76 Z546 76)⟩,⟨(R u93 Z1497 93),Z5161,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z5994,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3044,(R Z6827 u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,Z7082,(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4599,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,Z5439,Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3710,Z7330,Z269⟩,⟨Z1169,Z4771,Z1169,Z1169⟩,⟨(R Z1974 u104 104),Z5623,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6494,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z370 16),Z3991,Z7559,(R u16 Z370 16)⟩,⟨Z1380,(R (R Z4898 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2187,Z5813,Z2187,Z2187⟩,⟨Z2853,Z6708,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z605 76),Z4238,(R Z7681 u88 88),(R u76 Z605 76)⟩,⟨(R u93 Z1533 93),Z5186,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6032,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3180,Z6854,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z87,Z3472,(R Z7114 u88 88),Z87⟩,⟨(R u20 Z1003 20),Z4659,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u40 Z1829 40),Z5488,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3763,Z7390,Z293⟩,⟨Z1204,Z4808,Z1204,Z1204⟩,⟨(R u40 Z2042 40),Z5668,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2762,Z6542,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4040 u60 60) u124 124),Z7583,(R u65 Z452 65)⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨Z2222,(R (R Z5854 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u49 Z2895 49),Z6759,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z682 16),Z4334,Z7736,(R u16 Z682 16)⟩,⟨(R u93 Z1591 93),Z5233,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2358 109),Z6078,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,Z6887,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,Z7202,(R u65 Z125 65)⟩,⟨Z1098,(R (R Z4699 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1858,Z5525,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z3818,(R Z7508 u88 88),Z329⟩,⟨(R u93 Z1292 93),Z4844,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2781,Z6576,Z2781,Z2781⟩⟩,⟨⟨(R u76 Z501 76),Z4164,(R Z7634 u88 88),(R u76 Z501 76)⟩,⟨(R u29 Z1475 29),Z5126,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2263 u60 60),Z5954,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2990,Z6807,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z779 16),Z4442,Z7785,(R u16 Z779 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5273,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),Z6146,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u96 Z3299 96),Z6956,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,Z7016,(R u65 Z26 65)⟩,⟨(R Z930 u84 84),Z4566,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1760,(R (R Z5310 u60 60) u124 124),Z1760,Z1760⟩,⟨(R Z2484 u80 80),Z6232,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R Z7308 u88 88),(R u65 Z226 65)⟩,⟨Z1141,Z4754,Z1141,Z1141⟩,⟨(R u40 Z1940 40),(R (R Z5584 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2616 113),(R Z6472 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3880,Z7546,(R u16 Z358 16)⟩,⟨Z1353,Z4885,Z1353,Z1353⟩,⟨Z2170,Z5797,Z2170,Z2170⟩,⟨(R u103 Z2830 103),Z6668,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z551,Z4204,(R Z7668 u88 88),Z551⟩,⟨(R u29 Z1505 29),Z5172,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),Z6834,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,Z7086,(R u1 Z44 1)⟩,⟨(R u20 Z991 20),Z4606,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1815,(R (R Z5451 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2513 113),(R Z6355 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z3719,(R Z7341 u88 88),Z277⟩,⟨Z1173,Z4777,Z1173,Z1173⟩,⟨(R u103 Z2016 103),Z5638,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2714 113),Z6508,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z4004,(R Z7567 u88 88),Z380⟩,⟨Z1386,(R (R Z4902 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2198,Z5838,Z2198,Z2198⟩,⟨Z2858,Z6726,Z2858,Z2858⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4243 u60 60) u124 124),(R Z7686 u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨Z1553,(R (R Z5190 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6050,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,Z6868,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,Z7138,(R u1 Z91 1)⟩,⟨(R u20 Z1007 20),(R (R Z4664 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1833,(R (R Z5496 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6394,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,Z3774,Z7492,Z297⟩,⟨Z1211,Z4812,Z1211,Z1211⟩,⟨(R u40 Z2046 40),Z5675,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2769,Z6550,Z2769,Z2769⟩⟩,⟨⟨Z478,Z4122,Z7599,Z478⟩,⟨Z1411,Z5103,Z1411,Z1411⟩,⟨Z2235,Z5859,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6774,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4346,Z7748,(R Z718 u80 80)⟩,⟨(R u93 Z1595 93),Z5242,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2362 109),Z6086,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3259,Z6923,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,Z7206,(R u65 Z129 65)⟩,⟨Z1108,Z4707,Z1108,Z1108⟩,⟨(R Z1865 u104 104),Z5546,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3829,Z7512,(R u103 Z333 103)⟩,⟨Z1315,Z4848,Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6588,Z2785,Z2785⟩⟩,⟨⟨Z512,Z4175,(R Z7641 u88 88),Z512⟩,⟨(R u93 Z1485 93),Z5133,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,Z5962,Z2269,Z2269⟩,⟨(R Z2995 u124 124),Z6812,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z4456,Z7819,(R u16 (R Z799 u12 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5281,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6160,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u96 Z3306 96),(R Z6972 u88 88),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37111 ok37111)
