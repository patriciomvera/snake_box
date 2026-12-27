import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 6789149506826970382372) (lf 57349)) (node (lf 12282405043) (lf 954857684640038942) (lf 12282405043) (lf 12282405043)) (node (lf 7852433429) (lf 9150503890549486485550) (lf 7852433429) (lf 7852433429)) (node (lf 1974385) (lf 91267719806984) (lf 1974385) (lf 1974385))) (node (node (lf 3020005381) (lf 3342703) (lf 1153051258119880742) (lf 3020005381)) (node (lf 66524279136309) (lf 14227767326) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 8855392017465150701620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 140748629696550) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1368227) (lf 1135014319756378152) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 9150503887250951602216) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 1117004865827602496) (lf 16443613413) (lf 16443613413)) (node (lf 1153058410315186360) (lf 127550328258568) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416524455) (lf 918844280247222307) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 7822338316140471222316) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 954875277631717452) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 1099009158747635720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 3211591) (lf 9076626836764408348708) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 1116988373152940062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667591) (lf 963865984212058158) (lf 7986667591) (lf 7986667591)) (node (lf 17248952553) (lf 17181925384) (lf 17248952553) (lf 17248952553))) (node (node (lf 3556941829) (lf 3424633) (lf 1062950674377605176) (lf 3556941829)) (node (lf 12416622761) (lf 1135024762163740702) (lf 12416622761) (lf 12416622761)) (node (lf 8523620447) (lf 100062001102902) (lf 8523620447) (lf 8523620447)) (node (lf 113039213253971785714155574) (lf 1130533261996294212) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 99517145063557) (lf 918829986595848227) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 9150666016837537234984) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 117654187327552) (lf 7986798631) (lf 7986798631)) (node (lf 14020088513050138345532) (lf 891802890870751240) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15772000427) (lf 1144026463994478659) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 9298113870836938735660) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792233005) (lf 136353669906516) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277077) (lf 127550328799244) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3293529) (lf 140748494864420) (lf 4630814725)) (node (lf 1499191) (lf 100062001020958) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 100067638165556) (lf 6510272585) (lf 6510272585)) (node (lf 68727597867093) (lf 17181138958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 3539327) (lf 1044942872669454404) (lf 47832447049751)) (node (lf 1564843) (lf 774711501327269928) (lf 1564843) (lf 1564843)) (node (lf 876579) (lf 12214599734) (lf 876579) (lf 876579)) (node (lf 9372063017957968363734) (lf 138005084799056) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88858040197222780681601030) (lf 918833290969448500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111478853765) (lf 7527082324569524437036) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 918844281589432392) (lf 57731139051561) (lf 57731139051561)) (node (lf 14093884496544365527102) (lf 140748628738056) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1062952877763674276) (lf 16912769148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 7379517380278345973806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 139654620758136) (lf 130307497500845) (lf 130307497500845)) (node (lf 3178789) (lf 6789140490831622602772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 8781478932684030279718) (lf 11208417415)) (node (lf 135802505339063) (lf 13422362654) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007699) (lf 9371846808334429126708) (lf 1007699) (lf 1007699)) (node (lf 134706483601589) (lf 90170356006948) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 4093812749) (lf 548894) (lf 140753863868496) (lf 4093812749)) (node (lf 8389107765) (lf 92365419708456) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 9372026953419035902006) (lf 1876069) (lf 1876069)) (node (lf 8121032761) (lf 1130538762238869612) (lf 8121032761) (lf 8121032761))) (node (node (lf 22542605918217) (lf 100062001020963) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 954857684640202796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 9298122893429356281928) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304291852528) (lf 1044943972181000200) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1433773) (lf 139646433230883) (lf 1433773) (lf 1433773)) (node (lf 1513271053890756684) (lf 1116988373153087534) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13503584177088541573222) (lf 9298239994716249522262) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3457327) (lf 1153055654958497812) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 8560036937906308562980) (lf 548869)) (node (lf 16308953267) (lf 1116987273641295902) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 117659421818926) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695761) (lf 138001863180296) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25840603750411) (lf 3482023) (lf 9076897053841562697766) (lf 25840603750411)) (node (lf 35737953542185) (lf 16643981342) (lf 35737953542185) (lf 35737953542185)) (node (lf 794717) (lf 1080962874132398132) (lf 794717) (lf 794717)) (node (lf 69827109511255) (lf 138001057972280) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 94568939257900) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 131952670539816) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 14362001472) (lf 16443547813) (lf 16443547813)) (node (lf 1040507) (lf 882786895388639240) (lf 1040507) (lf 1040507))) (node (node (lf 15637749925) (lf 13422362691) (lf 15637749925) (lf 15637749925)) (node (lf 5436416009) (lf 9371864818334892130348) (lf 5436416009) (lf 5436416009)) (node (lf 9224444023324234301610) (lf 963882476886474828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293449) (lf 140753863868424) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3342663) (lf 8560172045895129923620) (lf 1335443)) (node (lf 134702859493557) (lf 900818886352863262) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 9371909855430677545006) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896947) (lf 16844980236) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925139) (lf 3375485) (lf 9003056044246666379320) (lf 12147925139)) (node (lf 516157) (lf 138546787385374) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 7896107283534492270646) (lf 8523603999) (lf 8523603999)) (node (lf 140204444672231) (lf 140750642700356) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6641602578041397330052) (lf 954858789453594670) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 783720897457799212) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1144031961552699456) (lf 15638257863) (lf 15638257863)) (node (lf 141304224522429) (lf 1098968476816801800) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8633859947400709554314) (lf 14362001443) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 9371909854331165917228) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091627) (lf 131955757547606) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326231) (lf 140753326931980) (lf 3326231) (lf 3326231)))) (node (node (node (lf 107763146588293) (lf 3490139) (lf 8781713118765142343716) (lf 107763146588293)) (node (lf 65424767508503) (lf 1144014369366392862) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120868937) (lf 918833285130879028) (lf 8120868937) (lf 8120868937)) (node (lf 68727329300533) (lf 1130531059751780372) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429642899) (lf 1335363) (lf 9076861041537218084932) (lf 14429642899)) (node (lf 2056371) (lf 783718700582027304) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 954863183003811894) (lf 1925349) (lf 1925349)) (node (lf 9372063017957162926262) (lf 17181925456) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100617059377319) (lf 954862087988478004) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 117661166649416) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099734106302) (lf 1044936275599491080) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 61026049810447) (lf 116554675683363) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 7896026214343152943150) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 9298122900026426048596) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3162407) (lf 7231871355800711905300) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188972292462395396) (lf 3178857) (lf 7305793449980110340134) (lf 1188972292462395396)) (node (lf 135801968418983) (lf 1080973869248479262) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 8855355988668131672116) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 140748495478820) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 156136825651212) (lf 138549404860446) (lf 1153055660864077932) (lf 156136825651212)) (node (lf 12685058221) (lf 7822320299542938452008) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 954873077803057216) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554745) (lf 1130538762775740532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112241161) (lf 112161125400640) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899528773) (lf 1116987273641459756) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803241) (lf 1135017065582428232) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195139) (lf 1107994367903711240) (lf 3195139) (lf 3195139))) (node (node (lf 1417385) (lf 1135043456478969976) (lf 1417385) (lf 1417385)) (node (lf 5839167571) (lf 109962840309806) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 1135039055815114848) (lf 132507192090799) (lf 132507192090799)) (node (lf 3424565) (lf 738672807629848598) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 9076545771971115532324) (lf 286739)) (node (lf 29140480991253) (lf 95661806960670) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 138550143057966) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192107241) (lf 138004279394312) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 3309941) (lf 9076680890955053170744) (lf 1204243)) (node (lf 11511308765289750364200) (lf 116554675683358) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369933) (lf 9150666023434607001652) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260759) (lf 1130534360702631992) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29140078338053) (lf 94564442800163) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 9298113868637915480104) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 16912449600) (lf 7449944167) (lf 7449944167)) (node (lf 2089211) (lf 140747420631048) (lf 2089211) (lf 2089211))) (node (node (lf 1400875) (lf 1117002669690388552) (lf 1400875) (lf 1400875)) (node (lf 127556839325892) (lf 131952938975276) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792478797) (lf 1135019264605683788) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244301) (lf 1044925280483049484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 8707755005684329529380) (lf 1409359877)) (node (lf 134702859460773) (lf 1080962874132037662) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 1144009971320225838) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 138005084798988) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 3506557) (lf 9003083065844430651448) (lf 14295408773)) (node (lf 1007679) (lf 1144046255204073502) (lf 1007679) (lf 1007679)) (node (lf 843877) (lf 9298059833138968330294) (lf 843877) (lf 843877)) (node (lf 136905775440055) (lf 1130533262130511942) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113556504708) (lf 1116988373152940067) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 7822203208151649861676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 139646433230912) (lf 16040911015) (lf 16040911015)) (node (lf 9445872513900345000124) (lf 882796790993436680) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33538124849165) (lf 1335392) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 1144008871808598060) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 16107044960) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473693) (lf 1062939679260966926) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1153052357497307172) (lf 2617319431)) (node (lf 93694038668630720082395158) (lf 116553870213150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272724) (lf 1135006070465888308) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 112434676557187077582258228) (lf 1130512368188047382) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 963870385950048390) (lf 94568939094046) (lf 1044943972181082182) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 810740298346299432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 8855401025763917086774) (lf 1990887) (lf 1990887)) (node (lf 8121147509) (lf 1130538761970434152) (lf 8121147509) (lf 8121147509))) (node (node (lf 127005875364007) (lf 1135006073083625524) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664485213765386246) (lf 7822239236948668891180) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751456828358694338600) (lf 138551887888456) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002361) (lf 1107986671322202120) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11142328850567594852390) (lf 1135023665269669972) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464516) (lf 9371765740242601426990) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 1144030862041153620) (lf 1957999) (lf 1957999)) (node (lf 3326247) (lf 7231952420594004721684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989886728839174) (lf 3342697) (lf 9002902911963730853926) (lf 1188989886728839174)) (node (lf 9076653869361651925158) (lf 13690830878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 116560312827956) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 1130512369261789222) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1288081174635470870) (lf 918841537642201128) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564735) (lf 9150485872852442087464) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1117002666804314176) (lf 7852564549) (lf 7852564549)) (node (lf 141303956283625) (lf 140753998143606) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57728185999369) (lf 548928) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 7822320301741961707564) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855486620552901755048) (lf 9372081006510169096264) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3285391) (lf 17180524552) (lf 3285391) (lf 3285391))) (node (node (lf 131953073684648) (lf 92363272028190) (lf 131953073684648) (lf 131953073684648)) (node (lf 14295916691) (lf 9150485876150976970798) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 9298276037806919712880) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 828752496758816804) (lf 1138821)) (node (lf 64325255864357) (lf 954858784151683102) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 8855392014166615818286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952559) (lf 138005084798984) (lf 17248952559) (lf 17248952559))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 8707755016679445807160) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 1144030862041055262) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 900819985864589366) (lf 16980353237) (lf 16980353237)) (node (lf 113039213253971786519593046) (lf 140754334187576) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 88255274414891845003001860) (lf 1135001672419213347) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223011896) (lf 1080956277062631464) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986864231) (lf 1080980466318344256) (lf 7986864231) (lf 7986864231)) (node (lf 68727329366109) (lf 891795194289242120) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7181033515) (lf 13691543628) (lf 7181033515) (lf 7181033515)) (node (lf 15570903238) (lf 7896161321232462676012) (lf 15570903238) (lf 15570903238)) (node (lf 68727060930637) (lf 9372026965513663807564) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244303) (lf 140748628738060) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 1062939679261327396) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 918834384642424862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553853078) (lf 9298276001523035996206) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867123) (lf 138001863180302) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 30238650327059) (lf 3408255) (lf 1153055657374416952) (lf 30238650327059)) (node (lf 1548467) (lf 7379472340983537303592) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 8855355989767643299894) (lf 942183) (lf 942183)) (node (lf 140204310323415) (lf 140754334302278) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239321546759) (lf 98966985769012) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115943859833552900) (lf 9297942734051098345516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1135043453861691456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 69826975227999) (lf 1062940778772611080) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11068532865973856059404) (lf 16643981347) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 9372062976718496792620) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 136355548954736) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408159) (lf 140749836845070) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 7305739406784581795878) (lf 4764852231)) (node (lf 93696104730989123407757334) (lf 136347495432222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 7896107282434980642868) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 1130538756467507222) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1515669) (lf 100066497314846) (lf 140753058463824) (lf 1515669)) (node (lf 532541) (lf 819747497601056808) (lf 532541) (lf 532541)) (node (lf 1925315) (lf 1135007169977778230) (lf 1925315) (lf 1925315)) (node (lf 8121147449) (lf 1130534364192292972) (lf 8121147449) (lf 8121147449))) (node (node (lf 8486322021408760414342) (lf 1144013269854871604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 9371765739143089799212) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 8855392028460266979400) (lf 132506789404873) (lf 132506789404873)) (node (lf 1157564759124410608) (lf 1044942872669356040) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12819226791) (lf 131948912312355) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 954858784151830574) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 9372081013107238862932) (lf 62129856897071) (lf 62129856897071)) (node (lf 3375405) (lf 9076626827968315326484) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2885804043) (lf 3162479) (lf 8707908129171172032550) (lf 2885804043)) (node (lf 9076653868811560468630) (lf 1080976068271767582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 136351522422836) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 1130533259983028262) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 319523) (lf 954870334661230632) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 7822338313941447966760) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 954875276826345536) (lf 15906709733) (lf 15906709733)) (node (lf 1153058410315284712) (lf 129749619933192) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10920940896786378424328) (lf 136347495456832) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 9150485875051465343020) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 131955086458956) (lf 7449976939) (lf 7449976939)) (node (lf 3416479) (lf 1071986461069115400) (lf 3416479) (lf 3416479))) (node (node (lf 7717953587) (lf 94562295316510) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 7822338317239982850094) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 137998775795720) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3309881) (lf 1153029266813255702) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7231871364596804927524) (lf 90117)) (node (lf 12148170899) (lf 963864884028997662) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 9298077843139431333934) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 137999849668616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167489029) (lf 3375473) (lf 9003083055948826001446) (lf 5167489029)) (node (lf 35737953558569) (lf 14362001438) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 9371900851529957670964) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 140754334040102) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 1144006672785104936) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 9298077839840896450600) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 1135019264605519936) (lf 15906676933) (lf 15906676933)) (node (lf 1153058410180968632) (lf 129749619949576) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15637749927) (lf 918844288233209928) (lf 15637749927) (lf 15637749927)) (node (lf 4899512329) (lf 918828888426643500) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 8855392030659290234956) (lf 15906726059) (lf 15906726059)) (node (lf 3178761) (lf 1108016358136594440) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3227975) (lf 1153022670682914852) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 1135002771930857502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 8855401021365870575662) (lf 5839052823) (lf 5839052823)) (node (lf 1153054011731837160) (lf 137998641561612) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5704425477) (lf 3449251) (lf 1098979471933440056) (lf 5704425477)) (node (lf 16711622837) (lf 1144031961552699422) (lf 16711622837) (lf 16711622837)) (node (lf 6510338079) (lf 1080963973643763766) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672243) (lf 1130534361507938372) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229469349) (lf 918829992434565166) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 9298239969427482083368) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1080981565829988416) (lf 6912794663) (lf 6912794663)) (node (lf 114852565098911132447113276) (lf 90165322481672) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745452171) (lf 14227767331) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 9371900847131911159852) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 138552693194836) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162391) (lf 1062977062656868364) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3342681) (lf 8707908128071660404772) (lf 11074183301)) (node (lf 31339772796967) (lf 1080963973643681822) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 819754094670823476) (lf 8120967255) (lf 8120967255)) (node (lf 68727597867061) (lf 1130494775867523092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256632915856606773254) (lf 92369916026920) (lf 1062957271447371844) (lf 10256632915856606773254)) (node (lf 1564827) (lf 9297933724652820332584) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 131953610063926) (lf 942147) (lf 942147)) (node (lf 9372063017957968363702) (lf 138005219033168) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811084653856798556166) (lf 12080021539) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 98967589650476) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 8855355999663247949896) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358953199) (lf 882806686598234120) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1433647) (lf 16912449603) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 7527091332868290822190) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 139654889193596) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195173) (lf 738671708118220820) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 101717107859607) (lf 954873077803057182) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844770111562) (lf 112162266251316) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028069) (lf 137999715794980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6241296397) (lf 116559171977246) (lf 9076861061328427384936) (lf 6241296397)) (node (lf 499757) (lf 1080956277062369320) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 9298276005921082507318) (lf 7315726437) (lf 7315726437)) (node (lf 13872496543863466164280) (lf 140753327054956) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727112241189) (lf 100066497658934) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 963864884029161516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899593) (lf 9371909869724328706120) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304157634800) (lf 1062958370958917640) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1433769) (lf 139648916504672) (lf 1433769) (lf 1433769)) (node (lf 1513271053890756680) (lf 1135002771931004974) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 110621361578709332567834670) (lf 9372026971011221946454) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3277107) (lf 6125057705276382412822) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 8707610890496253411364) (lf 155655)) (node (lf 8929043885775664726162) (lf 1135001672419213342) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 11677728814) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662171752) (lf 138001997414408) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25840603750407) (lf 3391859) (lf 7305793459875714990136) (lf 25840603750407)) (node (lf 66524816023605) (lf 16912449566) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 1116991671688233012) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511223) (lf 1044936279022436408) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 55528357437477) (lf 11543085091) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 138549740404776) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 786496) (lf 15369543845) (lf 15369543845)) (node (lf 1007731) (lf 891794094777597960) (lf 1007731) (lf 1007731))) (node (node (lf 128105521160357) (lf 13423370312) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 116559775957036) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8855401037858544992332) (lf 1941613) (lf 1941613)) (node (lf 3326217) (lf 747687700647411724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 1153029267752779812) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 12080021534) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1080959575597514798) (lf 135804653068487) (lf 135804653068487)) (node (lf 111830139851395719213236274) (lf 138004279394316) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295408787) (lf 3391869) (lf 1153049060304551992) (lf 14295408787)) (node (lf 1007677) (lf 139646433230878) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 900819987475267638) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672215) (lf 140754334285892) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412526040113757855906) (lf 963865983540641827) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 7379481350381815316524) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 131948912312384) (lf 15638257831) (lf 15638257831)) (node (lf 139104664527069) (lf 1107975676205760520) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1417261) (lf 14362632278) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1080958476085887020) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 136353804124246) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375389) (lf 828752495148040206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3539291) (lf 9076861023945032040484) (lf 1105927)) (node (lf 30239992635415) (lf 109955995140126) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967241) (lf 12080119860) (lf 8120967241) (lf 8120967241)) (node (lf 68727329169461) (lf 1130494776001740822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 116559171977283) (lf 1153051260133146692) (lf 12282159239)) (node (lf 1400987) (lf 9297942731852075089960) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 8855392018564662329398) (lf 1990885) (lf 1990885)) (node (lf 9372058511608756486326) (lf 1130533264412213352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100616656707719) (lf 963869287243235380) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 819749694476828716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820872) (lf 13422559304) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445881521099733975230) (lf 1062950674377408520) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 34637770711055) (lf 116559172075604) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960038027460) (lf 819750796135940142) (lf 120960038027460) (lf 120960038027460)) (node (lf 9298240007368015970476) (lf 1080980466318442580) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211559) (lf 7305658332095684329492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989884648439812) (lf 3211625) (lf 8781532975879558823974) (lf 1188989884648439812)) (node (lf 135802505322663) (lf 1117002666804314142) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 9150503893848021368884) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 828753601303609382) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1279072875734794252) (lf 783718697226534947) (lf 1153056760375722092) (lf 1279072875734794252)) (node (lf 16980091061) (lf 7896107275837910876200) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 963880277192015936) (lf 7852630117) (lf 7852630117)) (node (lf 141303956300009) (lf 140753864188020) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 31338833158153) (lf 112155286855744) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 1135001672419377196) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 9150666034429723279432) (lf 136904835670185) (lf 136904835670185)) (node (lf 3219847) (lf 140750776483848) (lf 3219847) (lf 3219847))) (node (node (lf 16174653609) (lf 1144050653250650179) (lf 16174653609) (lf 16174653609)) (node (lf 7718215763) (lf 7896107279136445759534) (lf 7718215763) (lf 7718215763)) (node (lf 140203907735783) (lf 1135043453861691488) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506485) (lf 8560027923010472411158) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 1153012775078117412) (lf 548883)) (node (lf 64324987412517) (lf 900815587817930782) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 139649654702126) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175194349) (lf 138004547862536) (lf 16175194349) (lf 16175194349))) (node (node (lf 1543675923) (lf 3342709) (lf 1153029269094957112) (lf 1543675923)) (node (lf 11511308769138242404392) (lf 1080980466318344222) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761933) (lf 9298239976024551850036) (lf 761933) (lf 761933)) (node (lf 69826975260727) (lf 1130537659237564472) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528894341157) (lf 94568939520044) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 963862685677174824) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 17046683712) (lf 7986815079) (lf 7986815079)) (node (lf 2056435) (lf 738672804676943880) (lf 2056435) (lf 2056435))) (node (node (lf 3154485291) (lf 1144024264971190307) (lf 3154485291) (lf 3154485291)) (node (lf 13490503876) (lf 136350985551916) (lf 13490503876) (lf 13490503876)) (node (lf 68726792478765) (lf 1144026463994642508) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326221) (lf 1062939679260966924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 9076689887159191650340) (lf 2483101701)) (node (lf 134702322458773) (lf 1144013269854748702) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 9150666020136072118318) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880243) (lf 17181138956) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670933) (lf 3539325) (lf 9076870042139403075640) (lf 14295670933)) (node (lf 417835) (lf 1135043453861691422) (lf 417835) (lf 417835)) (node (lf 942181) (lf 9371846809433940754486) (lf 942181) (lf 942181)) (node (lf 136905775308983) (lf 1130534361642156102) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368103) (lf 1135002771930857507) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 7895990184446622285868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 1117024657037197376) (lf 16577781959) (lf 16577781959)) (node (lf 9445872513899808129212) (lf 891803990382395400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 59926403915789) (lf 786499) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 9150666019036560490540) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 16643981408) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490077) (lf 1098968476816801806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1153055656032239652) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 117653516058654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248285167688) (lf 7527172400960118521908) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 112434528969722038816768052) (lf 137998776270870) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237141) (lf 95660598911006) (lf 140750776565830) (lf 1237141)) (node (lf 1548349) (lf 8855247895680004816936) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 9371909859828724056118) (lf 1892547) (lf 1892547)) (node (lf 66528440393785) (lf 140753058881640) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6715398561535624495238) (lf 1135006070465912884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 819749696624312364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487591464) (lf 139651399532616) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304359002353) (lf 140749836845064) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11142328842320922066958) (lf 1144030862041055299) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 129757137707204) (lf 900815587818078254) (lf 129757137707204) (lf 129757137707204)) (node (lf 69826572574827) (lf 9150666041026793046100) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457321) (lf 7305739396888977145876) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728839172) (lf 3359083) (lf 9076689888258703278118) (lf 1188989886728839172)) (node (lf 9076653869361651925142) (lf 954875276826345502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 117659824472116) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 137999850012710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1288081174635470862) (lf 11275624488) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592311) (lf 9298059825442386935848) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 1135017065582231616) (lf 7852564517) (lf 7852564517)) (node (lf 141303956283577) (lf 140754334695542) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10920724715757726105608) (lf 116553870237760) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 7896107278036934131756) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150634525732254580904) (lf 116561923440716) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293443) (lf 1062977062656868360) (lf 3293443) (lf 3293443))) (node (node (lf 1466419) (lf 92365419511838) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 9298059828740921819182) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 9372063014101892137072) (lf 140203773452463) (lf 140203773452463)) (node (lf 3178809) (lf 7231952421693516349462) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 8560118002699601379364) (lf 1204357)) (node (lf 64325255864341) (lf 963865983540641822) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 9150539919346505515054) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419347177) (lf 138005219033096) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 3277175) (lf 8781541992974418231352) (lf 1220629)) (node (lf 136901614297269) (lf 117654187327518) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353229) (lf 918834384642506806) (lf 16980353229) (lf 16980353229)) (node (lf 113039213253971786519593014) (lf 1130512371275055172) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 88255274414894044026257412) (lf 1144008871808360492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1116985074618466344) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1117009263874179136) (lf 7449927751) (lf 7449927751)) (node (lf 68727329366077) (lf 140747554865160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 90068884478223274941366282) (lf 13691805772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15570903236) (lf 954857685445673004) (lf 15570903236) (lf 15570903236)) (node (lf 68727060930605) (lf 117661971955796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326223) (lf 1062950674377408524) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 1071946878650286116) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 12214255646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 9372062977818008420398) (lf 6510272597) (lf 6510272597)) (node (lf 66528306159701) (lf 138001997414414) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 47830836371475) (lf 3441023) (lf 891820483728162884) (lf 47830836371475)) (node (lf 1548459) (lf 7527046293573482151976) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 9150503894947532996662) (lf 843843) (lf 843843)) (node (lf 140204310323383) (lf 138004279394384) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30239724199943) (lf 98960543318068) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 9371729710346070769708) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 1144050653250650176) (lf 1908841) (lf 1908841)) (node (lf 69826975227967) (lf 1071947978161569800) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11611234469) (lf 16644333688) (lf 11611234469) (lf 11611234469)) (node (lf 59929625468997) (lf 98967723868206) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057627309) (lf 138554572243056) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440927) (lf 1108015258624950286) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 828753596270444582) (lf 2617434119)) (node (lf 101717107957927) (lf 138546787123230) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 900818887963639860) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 140754333909014) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12349259924) (lf 4496818206) (lf 1099008059235991632) (lf 12349259924)) (node (lf 8389140541) (lf 8855256902879259574312) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 1144014369366736950) (lf 1925283) (lf 1925283)) (node (lf 8121131113) (lf 1130537662727225452) (lf 8121131113) (lf 8121131113))) (node (node (lf 8486322024707295297670) (lf 100059853537315) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 900814488306450476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915977) (lf 9298113886230101524552) (lf 136904835915977) (lf 136904835915977)) (node (lf 1157564759124410608) (lf 1062957271447273480) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 16040452263) (lf 136347495694371) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 963865983540789294) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 1117010363385905238) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391789) (lf 140747421122580) (lf 3391789) (lf 3391789)))) (node (node (node (lf 111062084173963) (lf 3211631) (lf 9003056034351061729318) (lf 111062084173963)) (node (lf 1515577) (lf 1117004865827602462) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 138550545711156) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618382004) (lf 1130534359494672422) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 352291) (lf 1080971124227833896) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 7896125290236420390952) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 963882476215304256) (lf 16443580645) (lf 16443580645)) (node (lf 9445854497302812360888) (lf 17179967496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11342766245) (lf 138549404860480) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 9298059827641410191404) (lf 5436416069) (lf 5436416069)) (node (lf 7315742763) (lf 136353133035596) (lf 7315742763) (lf 7315742763)) (node (lf 3449251) (lf 1099008059235991560) (lf 3449251) (lf 3449251))) (node (node (lf 3691405331) (lf 900814488306286622) (lf 3691405331) (lf 3691405331)) (node (lf 7852433491) (lf 7896125293534955274286) (lf 7852433491) (lf 7852433491)) (node (lf 1144046262788374702) (lf 90170355646472) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359035) (lf 140747555340310) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7305658340891777351716) (lf 155653)) (node (lf 16308936883) (lf 94564442800158) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 9371864819434403758126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946257) (lf 101165472088072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5167751181) (lf 3408241) (lf 9076870032243798425638) (lf 5167751181)) (node (lf 66524816023607) (lf 786462) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 963869282746941492) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511283) (lf 1130511270958104632) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 9371864816135868874792) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 1144026463994478656) (lf 15906676901) (lf 15906676901)) (node (lf 2056315) (lf 747678904554258440) (lf 2056315) (lf 2056315))) (node (node (lf 128105521160359) (lf 13422362659) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 9150503889449974857772) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 9298113888429124780108) (lf 16040943819) (lf 16040943819)) (node (lf 3211529) (lf 140753461166088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3260743) (lf 7305793448880598712356) (lf 1597575)) (node (lf 93091568025198314593222676) (lf 1144009971319816222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667543) (lf 9150548926545760272430) (lf 7986667543) (lf 7986667543)) (node (lf 1990771) (lf 137999849668620) (lf 1990771) (lf 1990771))) (node (node (lf 5704687637) (lf 3187075) (lf 140749837041720) (lf 5704687637)) (node (lf 16711622825) (lf 131948912312350) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 1116992771199598646) (lf 8523604055) (lf 8523604055)) (node (lf 136905775538391) (lf 1130538759554515012) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517413499013) (lf 11678277678) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9372026945722454507560) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1117010363385823296) (lf 16040927463) (lf 16040927463)) (node (lf 141304224719085) (lf 1044925280483049480) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15772016811) (lf 14228414548) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 963864884700430380) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 139652204838996) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211543) (lf 1099008059235991564) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 9076843009546522525732) (lf 13221666949)) (node (lf 31339772698647) (lf 1116992771199516702) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 8855256909476329340980) (lf 6510256201) (lf 6510256201)) (node (lf 66528306044981) (lf 1130504671472320532) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10256777044238822162438) (lf 98966985793588) (lf 140750642348100) (lf 10256777044238822162438)) (node (lf 2056383) (lf 783718698434543656) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 136351656640566) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372063017957968232630) (lf 17181139024) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120682653817520134) (lf 12080930868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 810742497369554988) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 9298077857433082495048) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358953183) (lf 891813885987192840) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 25841409253391) (lf 17046986878) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 100067235512366) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 963886874932985940) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260709) (lf 1153011674492731412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 9076626837863919976486) (lf 13356032135)) (node (lf 135802102669479) (lf 963880277192015902) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 7896125296833490157620) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 1044925283906158628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 156134677839884) (lf 10939531294) (lf 9076870070726705397868) (lf 156134677839884)) (node (lf 8389107757) (lf 7527172394363048755240) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 918844280247222336) (lf 7852597349) (lf 7852597349)) (node (lf 141303956300021) (lf 1130538762373087342) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 31338833174537) (lf 1135007172595253302) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 94564442964012) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 1080973869248675912) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162371) (lf 1071965570347876360) (lf 3162371) (lf 3162371))) (node (node (lf 16174669993) (lf 1144046255204073507) (lf 16174669993) (lf 16174669993)) (node (lf 12396716473473078755400) (lf 1144009971319963694) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503521126143666995246) (lf 9298276023513268551766) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3375413) (lf 6789140491931134230550) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3506497) (lf 8781397866791225835556) (lf 548871)) (node (lf 1482805) (lf 1144008871808172062) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 131953073193006) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662138960) (lf 16844980232) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1215988393071165446) (lf 3195253) (lf 8560172056890246201400) (lf 1215988393071165446)) (node (lf 66524279119913) (lf 17046683678) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369941) (lf 1135006070466150452) (lf 8389369941) (lf 8389369941)) (node (lf 66528440279095) (lf 1130531062167699512) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 29139809902597) (lf 11544059948) (lf 29139809902597) (lf 29139809902597)) (node (lf 139650796011694) (lf 954855486422417448) (lf 139650796011694) (lf 139650796011694)) (node (lf 9003074085041038983332) (lf 16107044928) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1007723) (lf 1098959680723648520) (lf 1007723) (lf 1007723))) (node (node (lf 15637881001) (lf 954873083104755784) (lf 15637881001) (lf 15637881001)) (node (lf 7047028745) (lf 117659287601196) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930667) (lf 1080976068271931468) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178765) (lf 828752495148040204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3391821) (lf 891802891542118436) (lf 1089541)) (node (lf 134702591025317) (lf 963869282075574302) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 1116988373153349678) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 138004547862540) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 3416479) (lf 9076861034940148318264) (lf 117110136283283)) (node (lf 516147) (lf 1117024657037197342) (lf 516147) (lf 516147)) (node (lf 17047478486) (lf 8855337975369133785142) (lf 17047478486) (lf 17047478486)) (node (lf 140204444672183) (lf 138001997496390) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412490009117514285188) (lf 95663954444323) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 136347495694400) (lf 16577847527) (lf 16577847527)) (node (lf 9445872513900345131228) (lf 140748494503944) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 24741897609229) (lf 14362001475) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162635) (lf 1116987273641721900) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 138552827412566) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391773) (lf 90165322481678) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1153051257985663012) (lf 1006706695)) (node (lf 65424633258007) (lf 112155286831134) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691900407449786155080) (lf 98962489475124) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 112434676557187077582389332) (lf 1130504671606538262) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 117658683621443) (lf 9003083072441500418116) (lf 14429642887)) (node (lf 2056363) (lf 7379508369780556333096) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 9298113876334496874550) (lf 1876131) (lf 1876131)) (node (lf 2039929) (lf 1130534363923857512) (lf 2039929) (lf 2039929))) (node (node (lf 127005875314855) (lf 98966986031156) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 7379517379178834346028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820840) (lf 131954818023496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9445881521099197104318) (lf 1071957873766367240) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 61026049777679) (lf 1080980466318344227) (lf 61026049777679) (lf 61026049777679)) (node (lf 129756131049668) (lf 8855256906177794457646) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298226494919463764140) (lf 1117009263874277460) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260711) (lf 9002758786880050085908) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205152082650513412) (lf 3260777) (lf 9002893904764476096550) (lf 9740205152082650513412)) (node (lf 135801968320663) (lf 1135017065582231582) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 9298077846437966217268) (lf 1810587) (lf 1810587)) (node (lf 136905641074869) (lf 1130504672680280102) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52228882882575) (lf 819747502097350696) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091053) (lf 900812290893873192) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 109957605818432) (lf 7315693637) (lf 7315693637)) (node (lf 141303956299961) (lf 140753863925876) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 57728185999397) (lf 524323) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 1144008871808335916) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 9298239987019668127816) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227907) (lf 127550328799240) (lf 3227907) (lf 3227907))) (node (node (lf 1974445) (lf 783718697226534942) (lf 1974445) (lf 1974445)) (node (lf 14430150867) (lf 900815589428756526) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 1144050653250650208) (lf 132507192058031) (lf 132507192058031)) (node (lf 3359031) (lf 9076536757075279380502) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 7231952429390097743908) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 918829986595848222) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 7896161322331974303790) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363561) (lf 130850138996744) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 3162487) (lf 891813886658396216) (lf 3422724115)) (node (lf 11511308769138242388008) (lf 1117009263874179102) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1024093) (lf 9372026952319524274228) (lf 1024093) (lf 1024093)) (node (lf 69826975162455) (lf 1130538758749208632) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 55528357404677) (lf 1080958479508570156) (lf 55528357404677) (lf 55528357404677)) (node (lf 175926223028284) (lf 8855401018067335692328) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 963886874261880896) (lf 7047274567) (lf 7047274567)) (node (lf 2056427) (lf 747680004065902600) (lf 2056427) (lf 2056427))) (node (node (lf 3020251147) (lf 1144024264971190339) (lf 3020251147) (lf 3020251147)) (node (lf 127556839325892) (lf 138550008840236) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930661) (lf 9150666036628746534988) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162383) (lf 828753594659684364) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 1153030367264423972) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 100059853537310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 9298239972726016966702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 17181925388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 3359103) (lf 1153052358839484472) (lf 954862087049461892)) (node (lf 11585104751533025017898) (lf 1144050653250650142) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 827459) (lf 112162400469046) (lf 827459) (lf 827459)) (node (lf 140204310421719) (lf 1130537660177088582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 783720899605282860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1135039055815114816) (lf 16577781927) (lf 16577781927)) (node (lf 9335178535360133824700) (lf 91264834125832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11068316684945203691532) (lf 16107462768) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 9372026947921477763116) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 16912449632) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522845) (lf 140748494503950) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1153056755543883812) (lf 1543626759)) (node (lf 93696104730989123407855638) (lf 6442975262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956272712) (lf 109963242962996) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 112434676557187076642734132) (lf 1130531059885998102) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416376981) (lf 95668450738206) (lf 1153049061244076102) (lf 12416376981)) (node (lf 4362575925) (lf 819747495453573160) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1080963973644025910) (lf 1892515) (lf 1892515)) (node (lf 8121147497) (lf 140754334580840) (lf 8121147497) (lf 8121147497))) (node (node (lf 8486322024707362447522) (lf 1144013269854748707) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 9150404810258172526636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 7896161336625625464904) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304358969585) (lf 891820483057057800) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11142328850567594819598) (lf 117658683703382) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395977) (lf 918829986595995694) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 9298239993616737894484) (lf 62129856929839) (lf 62129856929839)) (node (lf 3162411) (lf 8707691946493453205524) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006739467) (lf 3195245) (lf 1062940778772955174) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 963882476215304222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 12080382004) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 1044926383417786406) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1335331) (lf 13087604776) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 9371846801737359360040) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 1144024264971190336) (lf 6778560549) (lf 6778560549)) (node (lf 136905641238713) (lf 90162369495048) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10920940896786378440740) (lf 117653516058659) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7047028807) (lf 900814489917128748) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579047833768) (lf 117661435084876) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3318163) (lf 1099005860212703240) (lf 3318163) (lf 3318163))) (node (node (lf 3691421747) (lf 1116985074618007582) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9371846805035894243374) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374758) (lf 16844423176) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3211577) (lf 9002839852772854530070) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8707691955289546227748) (lf 1335429)) (node (lf 64324987297813) (lf 95663954444318) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 9298113871936450363438) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 17181138952) (lf 16175177961) (lf 16175177961))) (node (node (lf 3556941843) (lf 3309943) (lf 9002902921859335503928) (lf 3556941843)) (node (lf 12416639145) (lf 1080981565829988382) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 12214337590) (lf 1826911) (lf 1826911)) (node (lf 113039213253971786519461942) (lf 138001863278660) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 99517413531813) (lf 819750793317302307) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 1134999473396383784) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1135023662652096576) (lf 7449927719) (lf 7449927719)) (node (lf 14020088513050675347516) (lf 747687700647411720) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745468587) (lf 954875276826345507) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 8855392013067104190508) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 14227865684) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178773) (lf 140749836845068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3227993) (lf 1098968476817162276) (lf 2483200005)) (node (lf 9002857884217955877012) (lf 954863182198259742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 7379517383576880857140) (lf 5839167561) (lf 5839167561)) (node (lf 66528306159669) (lf 138004279394318) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 30238650327047) (lf 3473791) (lf 8560181070686570725444) (lf 30238650327047)) (node (lf 1548443) (lf 94569274638376) (lf 1548443) (lf 1548443)) (node (lf 843811) (lf 116560447045686) (lf 843811) (lf 843811)) (node (lf 140204310192311) (lf 138004547862608) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 56628540203047) (lf 900818886352863267) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 810742495222071340) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642343) (lf 112163608428616) (lf 66528037642343) (lf 66528037642343)) (node (lf 14093884496544902529086) (lf 1098969576328445960) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684992677) (lf 16643981379) (lf 12684992677) (lf 12684992677)) (node (lf 59928551661581) (lf 810743596881182766) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 139654083887216) (lf 139104127590605) (lf 139104127590605)) (node (lf 3490079) (lf 140753326931982) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 135802102669491) (lf 139646432968734) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 8855337974269622157364) (lf 778315) (lf 778315)) (node (lf 139104664576213) (lf 747687708499165220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269907) (lf 112155286593566) (lf 1108015258624950352) (lf 1269907)) (node (lf 4094074925) (lf 900812289283194920) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 9150666024534118629430) (lf 1990819) (lf 1990819)) (node (lf 66528306077753) (lf 1108015261108060268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1384489) (lf 12215148598) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 918828887084367916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915945) (lf 963880277863219272) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304291885304) (lf 140750642249736) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1071961176664260774) (lf 136350381572192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791060552) (lf 95663954591790) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438324271) (lf 1144031961552781398) (lf 69826438324271) (lf 69826438324271)) (node (lf 3457325) (lf 9076861015148939018260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 3020005387) (lf 3285391) (lf 1153049059096592422) (lf 3020005387)) (node (lf 35737953558581) (lf 1135019264605519902) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 139650057355316) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 1130537658029604902) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 417827) (lf 1116985077504344104) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 918826689403387944) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 112156629106752) (lf 15638241477) (lf 15638241477)) (node (lf 1153058410315284664) (lf 90162369511432) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101716168335525) (lf 138546787147840) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 9371846803936382615596) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261412394) (lf 138552156323916) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3482023) (lf 1108015258624950280) (lf 3482023) (lf 3482023))) (node (node (lf 7717969971) (lf 918828887084204062) (lf 7717969971) (lf 7717969971)) (node (lf 7852433477) (lf 918829987938271278) (lf 7852433477) (lf 7852433477)) (node (lf 1144046262788341934) (lf 90168208162824) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3391803) (lf 9076861016248450646038) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 747687703466000420) (lf 286725)) (node (lf 12282388627) (lf 1080958476085461022) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 116559910174766) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856913489) (lf 138001057775624) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 1153052357631524902) (lf 9887797121270128132100)) (node (lf 66524279136297) (lf 16107044894) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 8855401024664405458996) (lf 8389402717) (lf 8389402717)) (node (lf 66528440377399) (lf 1130512370469748792) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1351717) (lf 94562295316515) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 11275075624) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 14227767360) (lf 16443547845) (lf 16443547845)) (node (lf 1024123) (lf 828743699054886920) (lf 1024123) (lf 1024123))) (node (node (lf 12416524453) (lf 13423108168) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9298077842039919706156) (lf 7047094345) (lf 7047094345)) (node (lf 16040943787) (lf 9371900864724097204300) (lf 16040943787) (lf 16040943787)) (node (lf 3260681) (lf 1108019656671526920) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3293511) (lf 882795692287361060) (lf 1335435)) (node (lf 103916265447589) (lf 98960341893150) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 9298122879135705120814) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 138001863180300) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 8707908139066776682552) (lf 10182981059645083369476)) (node (lf 1116994424628740264) (lf 136347495694366) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6376054815) (lf 109963377180726) (lf 6376054815) (lf 6376054815)) (node (lf 136905775538359) (lf 140750642962500) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229502117) (lf 954858784151683107) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1135024762163740736) (lf 16577798375) (lf 16577798375)) (node (lf 141304224719037) (lf 1062939679260966920) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15771984011) (lf 14227767363) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 9298122878036193493036) (lf 15772246155) (lf 15772246155)) (node (lf 110016824868412175078228012) (lf 14362083414) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3277079) (lf 1108015258624950284) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 1153049058962374692) (lf 13221798021)) (node (lf 65424767508519) (lf 1135007169977434142) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967253) (lf 900818886352961588) (lf 8120967253) (lf 8120967253)) (node (lf 66528305913909) (lf 137998642053140) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 100066497421366) (lf 1153049061109858372) (lf 12282159251)) (node (lf 1466539) (lf 7822203205952626606120) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 139650191573046) (lf 1892581) (lf 1892581)) (node (lf 9150697582724241866934) (lf 17180876880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120685952352403462) (lf 12080144436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 8855247897879028072492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129453998121) (lf 116561655005256) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099734106334) (lf 101160438923272) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 61026049810471) (lf 17046683715) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 7822239238048180518958) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 8855401042256591503444) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309861) (lf 6789149498030877360148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 108862792450183) (lf 3539301) (lf 1153022670817132582) (lf 108862792450183)) (node (lf 135802102669463) (lf 109957605818398) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 918833286473154612) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1071946879522947108) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156136825651220) (lf 136350381572126) (lf 9076897092324469669996) (lf 156136825651220)) (node (lf 1024061) (lf 109962437656616) (lf 1024061) (lf 1024061)) (node (lf 7047258181) (lf 13422362688) (lf 7047258181) (lf 7047258181)) (node (lf 136905775554793) (lf 140753461534830) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999399) (lf 109955995140131) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 1080958476085624876) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 1117002666804510792) (lf 136905372803273) (lf 136905372803273)) (node (lf 3187075) (lf 1098987168514752520) (lf 3187075) (lf 3187075))) (node (node (lf 1974447) (lf 1144046255204073539) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 7527172397661583638574) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 1117024657037197408) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391797) (lf 7305649325995941199894) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 9002758795676143108132) (lf 155659)) (node (lf 31339638579237) (lf 819750793317302302) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 136351119769646) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792527921232) (lf 127553751547912) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1215997189164187654) (lf 3277173) (lf 9002893914660080746552) (lf 1215997189164187654)) (node (lf 66524816023593) (lf 963886874261880862) (lf 66524816023593) (lf 66524816023593)) (node (lf 761941) (lf 1144013269855109172) (lf 761941) (lf 761941)) (node (lf 66528440148023) (lf 1130533261190987832) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 55528894308389) (lf 954857684640038947) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441187619047702584) (lf 8855392010868080934952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 16643981376) (lf 1892455) (lf 1892455)) (node (lf 2072827) (lf 1107966880112607240) (lf 2072827) (lf 2072827))) (node (node (lf 1044936279962468516) (lf 1080973869248479267) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 11543511084) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712141) (lf 1117004865827766348) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195149) (lf 90165322481676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3457357) (lf 8560181053094384680996) (lf 872488965)) (node (lf 134702591025301) (lf 98962489376798) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1135002771931267118) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 138004682096652) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 3473789) (lf 1153051259327840312) (lf 12147925125)) (node (lf 516139) (lf 1135039055815114782) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 9150485880549023481910) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440087) (lf 1130531063107223622) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526037914533249156) (lf 1080959575597105187) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042021381) (lf 95669054717996) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911047) (lf 138546787385408) (lf 16040911047) (lf 16040911047)) (node (lf 9445872513900345131196) (lf 828753594659684360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59926403964941) (lf 786467) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921869) (lf 1135001672419639340) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 139652339056726) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440925) (lf 1044925280483049486) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 9003083054849314373668) (lf 1543577607)) (node (lf 65424633159703) (lf 524318) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054145634376) (lf 1080962874132135988) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 112434676557187077582389300) (lf 1130511268676403222) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429905047) (lf 92369915805726) (lf 1153055658179723332) (lf 14429905047)) (node (lf 2056347) (lf 7822230227550390878248) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 963870382258569270) (lf 1925351) (lf 1925351)) (node (lf 66528440393833) (lf 1130537662458789992) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059360903) (lf 1116991674574110772) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 100067101294636) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 136352864600136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9408965512754617893054) (lf 1098979471933243400) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11142112669538808283150) (lf 1117009266760155220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 129757137707210) (lf 9150404811357684154414) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007367613317292) (lf 1135023662652194900) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309863) (lf 9076545763175022510100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 1153029267886997542) (lf 9740205152082650513412)) (node (lf 7010591510958326464662) (lf 1144024264971190302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 9371864822732938641460) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 1130511269750145062) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288063580368977934) (lf 918826688060915747) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 138551150149804) (lf 8855337967672552390696) (lf 138551150149804) (lf 138551150149804)) (node (lf 7315693605) (lf 1080973869248479296) (lf 7315693605) (lf 7315693605)) (node (lf 136905775456441) (lf 140753998405750) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112224777) (lf 1335360) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416071) (lf 109962706092076) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063144) (lf 9372026963314640552008) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260675) (lf 129749620490248) (lf 3260675) (lf 3260675))) (node (node (lf 1974441) (lf 819747494782369822) (lf 1974441) (lf 1974441)) (node (lf 16309199059) (lf 8855337970971087274030) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 1144052852273938528) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408183) (lf 1153011674626949142) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 7305739405685070168100) (lf 1106053)) (node (lf 31339638464533) (lf 11677319198) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 954858784957300782) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175194345) (lf 138004682096648) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 3211639) (lf 8560181064089500958776) (lf 5570207763)) (node (lf 101717107974313) (lf 1135023662652096542) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832804045) (lf 9372080995515052818484) (lf 14832804045) (lf 14832804045)) (node (lf 69826975031351) (lf 140749837656120) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274378863047984037892) (lf 1116987273641295907) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 9150548923247225389096) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 116554675683392) (lf 7047274535) (lf 7047274535)) (node (lf 2072701) (lf 828744798566531080) (lf 2072701) (lf 2072701))) (node (node (lf 7181017131) (lf 13690830883) (lf 7181017131) (lf 7181017131)) (node (lf 127556839325892) (lf 139649520484396) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722662989) (lf 9298239989218691383372) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211535) (lf 91264834125836) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1044925280483409956) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 900819985864507422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 9372026949020989390894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 138001057775630) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 3383707) (lf 9076897063737167347768) (lf 1237015)) (node (lf 1564861) (lf 1144052852273938462) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 918834385984782390) (lf 827427) (lf 827427)) (node (lf 140204310421687) (lf 1130538759688732742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 56628003282983) (lf 819754092724666420) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115941660810297348) (lf 8855220876281263800364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1144046255204073536) (lf 15503777959) (lf 15503777959)) (node (lf 2089087) (lf 1044926379994693640) (lf 2089087) (lf 2089087))) (node (node (lf 11068532865973856059428) (lf 16107044931) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51132727140365) (lf 9298276000423524368428) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091597) (lf 17046683744) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359007) (lf 1044936275599491086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 7231952430489609371686) (lf 2617368583)) (node (lf 93696104703966975552176150) (lf 131948912050206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549304248956256328) (lf 7822320306140008218676) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 139104933028083) (lf 1130537656955863062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515671) (lf 98966985670686) (lf 9076861042636729712710) (lf 1515671)) (node (lf 4362575917) (lf 7379517376979811090472) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1116992771199860790) (lf 1990891) (lf 1990891)) (node (lf 66528440295481) (lf 1071986461941547116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8486285992611741450374) (lf 1144013272338382900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9297978762848117375020) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 954873078608461896) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751857) (lf 107757508788232) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11745452199) (lf 1135024764781297750) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 11677466670) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 9372026969911710318676) (lf 69826572574823) (lf 69826572574823)) (node (lf 3244331) (lf 9002839851673342902292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885787659) (lf 3244397) (lf 140748629082150) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 112156629106718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 131953475846196) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 1130531060959739942) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 954855490918711336) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 112161460944936) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304034852) (lf 13690830912) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141303956185273) (lf 101158827950088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10920940896786378440712) (lf 131952334995520) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4899528713) (lf 8855337969871575646252) (lf 4899528713) (lf 4899528713)) (node (lf 9150666052578913616040) (lf 13690994764) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326211) (lf 140753058463752) (lf 3326211) (lf 3326211))) (node (node (lf 3557187603) (lf 783720896249823262) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 112161863598126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 16844439560) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3277113) (lf 1153022669743390742) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 9002839860469435924516) (lf 1597573)) (node (lf 93089501971846011145191444) (lf 1080959575597105182) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151127) (lf 9371900848231422787630) (lf 5839151127) (lf 5839151127)) (node (lf 17248952557) (lf 17180876808) (lf 17248952557) (lf 17248952557))) (node (node (lf 5704425491) (lf 3342711) (lf 1153030368606601272) (lf 5704425491)) (node (lf 16711622839) (lf 1117010363385823262) (lf 16711622839) (lf 16711622839)) (node (lf 6510338135) (lf 954863182198341686) (lf 6510338135) (lf 6510338135)) (node (lf 113038991888536552793096246) (lf 1130531062973005892) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125905692598437) (lf 95668450885678) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 1144006672785342504) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1144030862041055296) (lf 7986798663) (lf 7986798663)) (node (lf 14020088513050675216444) (lf 828752495148040200) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611234443) (lf 112161125564492) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 9150539918246993887276) (lf 7181279307) (lf 7181279307)) (node (lf 68726792429613) (lf 131955623329876) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195157) (lf 1062957271447273484) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 1107975676206120996) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 963870381587218462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120885333) (lf 7527091336166825705524) (lf 8120885333) (lf 8120885333)) (node (lf 68727329415221) (lf 138005219033102) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47830836371463) (lf 3506559) (lf 1153030369411907652) (lf 47830836371463)) (node (lf 1564851) (lf 7822194198753371848744) (lf 1564851) (lf 1564851)) (node (lf 942187) (lf 117659958689846) (lf 942187) (lf 942187)) (node (lf 135805189939383) (lf 138004682096720) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 56628003266567) (lf 900818892459933748) (lf 56628003266567) (lf 56628003266567)) (node (lf 125908377215173) (lf 7379508371979579588652) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 7822338331533634011208) (lf 66528037642341) (lf 66528037642341)) (node (lf 14093884496544902398014) (lf 1107976775717404680) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15906218149) (lf 16912449571) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947140) (lf 819750793988456494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 138555109113976) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522847) (lf 6125057704176870785044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 8707691956389057855526) (lf 4765048839)) (node (lf 105015777091751) (lf 918844280247222302) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007711) (lf 9298059832039456702516) (lf 1007711) (lf 1007711)) (node (lf 139104664576181) (lf 1130504672546062372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 1335326) (lf 140753326932048) (lf 1269899)) (node (lf 499765) (lf 11274813480) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 9298239977124063477814) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8121131065) (lf 1108015258960576620) (lf 8121131065) (lf 8121131065))) (node (node (lf 31338833174565) (lf 954863187500105782) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 11543248940) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803301) (lf 8855401035659521736776) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304291885296) (lf 108857020432392) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11745468585) (lf 138549404860512) (lf 11745468585) (lf 11745468585)) (node (lf 1513271052884082760) (lf 1080959575597252654) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826438291503) (lf 9150666042126304673878) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359023) (lf 1153051256911921172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5167489035) (lf 3309935) (lf 9076861025044543668262) (lf 5167489035)) (node (lf 31339772813353) (lf 1144026463994478622) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 954862083492184116) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 1130538757541249062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351843) (lf 1116999921246863400) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 8855355982071061905448) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 1080976068271767616) (lf 15638241445) (lf 15638241445)) (node (lf 1121531563521933496) (lf 101158827966472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 128104447402149) (lf 139646432993344) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 112161729380396) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 139651667968076) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 140753326931976) (lf 3514795) (lf 3514795))) (node (node (lf 92487031301390908245950482) (lf 11543085086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704818709) (lf 8855355985369596788782) (lf 5704818709) (lf 5704818709)) (node (lf 1144045712696983726) (lf 91269867290632) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3506491) (lf 1153051257046138902) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p31523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd541209257883a1b1a8eed1dd06a94956816925380a640fc8ee9246a4a322943c18070a49b209c91c8142a49340b4924924ca49f15e481d524da00e014c038924b8f16200c41491d6962f0a7c58b5249a05a014c038878b100620a4923903f0a5604049248fe904da0762924c31d08460d5428d92452075491e18e851f08420d52922c1db22f1490e02280daa4831bac820523f841a0a4290dd21b0fa148f606c9018a46f05a428b86cd00de41043c587891006213443887cf0a9e18043019237207548ee8a18820a47321343e7523781f2051490e8143048240fc0e1852d0e86479426b85f6a46b138c2a85233a3aa48c68d98868a45f00c40698fc2a45b0c6c278922b87fa0cda914c1830731489e3c588031052475221cc6c30be2137a21bc43708de10e28a9c06522a548961f68434a44718b428384dea4430ffc19b51078646441a90fc04f018a0014037521d849e481290dc80310e2153290cc6e10db64064117903ca42f00cc0178f8ea42b147c2138354a42747d4029921190de01bc13bc84d0f1109d613a82bf04ed483e02a8075002946b607b91aca40b03e4902520d81f2091c0b38145238e154a905c8990f31482607c81650286481e8e5806ea40b145c02d8144a40718b437486c6a4030c941ad51ff81f2024c1228145018a1f3411fc87d0f4d08ee11f82b9047547f638484a1060a1cfc45ac8b501e14506032914098a347ec62882e5167947ee16d82d505ae2d228fcc46b08ca0c243a546818d5a45fa33dc51309ca189c2a58869114a225434d45cf8d02132c33d45cb8b9e13242e551f7915e1f7644487dca3eb14542a851f38dca41028f8c50b026147be2048480a3db18b433c42618c5a141c33c425d84c2097416851eb860e09ba8f4c80310e1045e07b80390366045a8f3c7110e1e1d72364c62d0cf91b1636284d10d9122ee4608801856a204440048a384aa22ec3f8c8a30fe1479629687430d85478e1f78634a3c32084446c8a71119477e081819f005547768e08070a387014c8e151db848e05128ecc02309bd475e29191d5863a0d4a8e9c31d00be0d528e8c7c5111f21f444751cf84020b428e6c1010a62137a8e5c5fd0f051f0e3e191c9914e1e128e3c5fd10d147168d98830a3870c741a9806d2383207c4528782a37f0e2c1b88e0a8c63137c3898631090146f6022834aa37714942b751b9856a201445b87faa36f03dc89c811a91430bd4188477b8ef6228238ec2db0e3946d618d8334a367229440f51b181ee045a38ec7070e3918be389862ea35f0c6c273837d066918be3178480a35b085c274803d023146ae27383810aa146a614887c9114a1fca8d3c6730e61469624b833b0795468e38884ab0d7a1d2a8b6c2f522d94686337865d09bd467e17285a10e414676257919b862a466642a88571019465e38784990cca1cd28cac40101cd1cce24d8732a3271c3c39887330c5a140426f51918f0a1dae00a876b0ed1462e031918aa31f1c44351874b08de18d28c6c4af0e821ecc427515f801a00048af518b864a10bc2998362a3130c2c3a751878202098c0c28158a30b13a408b5183820206041318158a3030a7c380517f86121d228bec6f30ec145ee203840b090145e6080852b0306055a8bbc69f096615428bac4fb0add45ce24b83cea2e319b437f516f840209c28b6c2db062920fe8b287f48ee31dc441f84528e9f1c443a747f790fa1fda8b5c38f22c11ebe00580010f5d2246453879e90f3229443c47758eea22428b4c50b008e0d228b3c84d10351ebe05387af08a5459645387c2a2c7107422951618a5245620ecc18302b101ee06f807a83af07640eb82d0a2bf114c3f48336a2bb21f441f515b864a0d728acc32506bd454e19291588f6f454c3db51598a6e0d7a8abc53502b14556080815aa2a722dc4275151815602c4015514f892e104a8a6c32506c544ee89d84aea2970c9429b8362a293040429b815aa28f0fb420c479191321e423d0c87d0f4121de44c88768f5f1ebc3cf51458e1e1cca8a1c8a71029450629b8158a27f21dc44c8816a27b447442847db915a1f6a89dc8ab10a144e640d884d0f8d1fa640a87af914e20ea3d6c7e911461eba3bcc7790f5a039a3a4c7110e9144de40a88a710d544d617c830317a544ce32182e10e3d15de2bf85c68aeb15d42638576a263131c26485f4a25f0c5c45848878a5a1b0a3bec77d110d444e1719112a25b1ecc454512185be4482895c27922530b1c0ee51278206041416851258e1e0bb42e18734a247151430651098e0e4422890c707092a190c38f511f900e447645687ac8fab443418847678ece1f540cd511b85b60b5c5bd47e7915a1f9a88cc3270652120288bc09b0c6e105288ac06306bd444e24a859b0e410676100819d05d20b42888c49501cd443e383828b0c860c4438e910d9156201a885c2f505e62f02884c4950e3d441e283834a8bfb22943e445fb8bf6133c2fe5105900a0c42881c8c1101f0c443c0c781101d216e3b3885b09891f8644487e08fbf22dc3ef510187da1052455c8ad115543fe17b831521fb03cc87dc80521f322dc3db50f781e622d645f87bd90ae1ef23d9c8b711691dfe18a8319916a22dc40243178efe1eca154c31905520c5a87ac48905b2039a879c4a305ee03c2878c3a3079143be6dc83d91af543b62c482cb0901) (ReplayFast.packedGroup 6 0x40640ae902d207e014427084b7096248ac292903b248e209c40f884d114a1f3c3c19289207e01441278fe900d600c48dec0d51f8508be0389163200e059480c805102ba138425a84b10a4e4a042b9903909d613b481e9027071e40b49319203083a0d54153881f045e22947e184278f0600c40354071896e12c403891c9207e109c80391bd00a2091c9284427884e40e403891db205a49ec29584e1030615c41c79041204e1bc4278903ca3b7494c8e4d24100e1461e35184de884f01c427591868123014c9234071896e12c421391c9012240fc924900700a201c43c4884d0f9e051412391da812312c421391c9096e4924803805100e21e143c488a7109a20543e78145048202449329019085e496c7f45249a39214a49245255830618742b7426b84d209ac1685249884e13840c1927ea39340b402984b1244e0002213d03909da409c19184270a524722213d02d084e149c92a442780a640e4275903d00021e2c4018829248e40fc31684b509621e2c3c48803109a20a43e7835524b210742119249200d01ce81b8073084e4a2c934d2692379493e027924ea51f147c8ee526989f205740b290070a5618742b88fad009a0cd4816838f24d2409a945c42709f20574945852924fd4a36401889ea517109c940903f205a014c923881f114a1e0c90b806aa513051c0e68faca50f229c42e84c4a507213444e528189f20574293927e912b04040ac47758eea206a350c8a51129109e21386a124e33eb4026926922d6409a934c03500d61e144538815245a461e81e86f120811a86213852902ba497c813803522c6401c02891870ade13ec350903ca4bf14a41c784fd0ae5458e7d6804d22c613f427d9027207a493e01a86a1a45a1a840355163a4be4102213d02d084e458c295900702ca46f28b1d1bd066b014c18e815d02ca401c0808334884f40b481c815d22c640642139007249e134426385250a4e40ec2bc903f0a4603e4029831d248e208440f88a7114a21743c184c500d6189c01a8031207a409c7e19257881e08bc33e524fa0720574029924f084e401c291926301f2014c18e925700d600c47e1928706aa208441388a7109a217443f92290d8649a401a856f09fa409a934c7370c02185c81d85790bc1495e18e87850f16229c401885d105248a492b8354a4c7090402991dd1fd2099c927d03f248e207c452878300d600d481384fd24554776029831d084647741aa522ba30e15ba914c4cb0c4a15bc2628617249d461e3109040884f014c18e81010a56461c0ac8fe90482099481f9215084e477640f8825114a21f43c187a7000b01ac00280c4a2c740b4029831d02ba059480381010a560cd60ab9245038640ec7d6851b06a6207c41188a511321e0c3cc808f000601aa039d037066a47740399163237b49a480c516380e61b3427c80010f0a1e2c3c488a71006213440a88430f9e48a480380f900a2458c81e86e703b240fa8b1c52922c60e3c813831b006a48aa8b1c32506c2458c1fc91bca45301cc0008785114e205429484f924f6060c2b8838f204e00d4820831b066e0ff4378903c80e701cc8edd019012349ec29484f9250101ce048903f00021e2442687cf00e6401c364c0f900a2076629091da80e70004048903f0db214a408086c904820762000c071000201ca364c52909f21e143c488a7109a20543fc8291041a49ec2b686c9071e0c6c81346c98a5213e42b6838f204e00d49168337207a0fe482087250b9d024629483250122401c02880710f0a1e24453884d102a1f3c3fc86c9203249dc93146c9a4e248a402880f90a5213e41488145041a12ec28e86c92076409c3088185871e15b2048c5290202024480c818524e709940ac40918122000402780731fd21e14217826d114e205493240918a5213e403887850f16229c4018815108648a40489265083a114c93d83f90ada0e3c8138035245a40f493e9040812301c43c188a50f461e2442687f90f16200c4218785114e205413d824104da3fa4148820d0122409c18d86c8a45314a427c86df208240f430d927d0ada0fe41c79027063600d419b51dda452401c816852300a60c74941901924e600c47e191dd250f108c93c52858c2214942fc5283a05a148c029925b1fd248bc939c523238548a681b9229205a014c038878b100620a49239272a45340dc2958101205a014c19a84f900e21e2c401882925060564914927b0ad94a0e923903f0a560c7427c826d1fd2108c1aa851b207618442bf91bb029217e2940c18d0add49fe93d856ea4fb18b43928676a4f7186c82052498d8e09b47f44335a06e0cd4924527981aa3fa293bc31b006a0cdc91683ff0d9240f41178fc2a4eb1484939d241207d49c6120824524ca49be2178fe8a4db03e40a281410a3a070c81d86150e8617ea935c0d91f8549a637b9040866b0cd481c51bd87fa100481391bd1f85499e88e87b8a4cb14a419283610d8e0e3c316902724c240f219ac529064a0cd4931d02723930e3c1af4335806a0cd403986a1a392205234ec6a109721a72930c03524590cd618d8035066a0ef47c74091816e14a4192838f06c2107406d8453018a01141fc809101691b2601a8337245a0fe481e84fb0d9149269249036a4bf14ac0c186210add497607c85230289496e07c824524a3051492887c8a4b30c7407c8523028a)) (q (ReplayFast.packedGroup 6 0x40f2575c7f9000a14ec0c08b17205a0e642118aea86a71fe479180050daa1b6c81f903d2422401c28b805124b63fa413392030a6640b418e80d51f860d4c8c6525b800a1b5481f86db207a484480380510d9a48148c6806f1f8600d443a9026a40b001490890070a2e1e2c3c48803109a20a43e792050482480c299902d245f0c7493452118a6a099490147f9a4b6034c3fc514b806a48448d547f99e4648bc8038051000a145c8a590190dc23f0c8c68789109a1f3c0ec903f0a661fe234dc10103b615fc0ad85f704821cdc34d525b9e4640640028fe9009e48bc803851724b548ae212922aa45f178c8a547f98f1221343fc878b100621c40028551246a13842729039207a18b482086e50e4a1b1c9178678a3df10348f751f3808a00142a8923509c2139481c903d0c5a103c911834d0b5a47cc33b514b9e4640b402992651fd2452c913c0050a2a489a1a9c78b100620a41a95265a05a001492cc53b0732108c6a4522b8dae092491591778a2645da92bc403066f0c6c19b524f81f20512926c0f90a2e496291fc0f900e60734926522f848248fa8bbc871113e45da8ffc005071a04048a0887b048247fc7f4922b90061e2c3d4921ea3ff227c43880050482099481f85130daa45da025c04f231a012c91c51e989ca1b6c8fa487b820221ea58bc00502024504132903f0daa109458b518d806201ba8a5d22f00dd40de02890370202401a81bc051009e401c7f4887b84c6450243ac62d0a0e495a413c53524e5178e032914a830b1e2c8f4854e802347a43c540058bc600141b290370a520c9443a8f23030a40dc43d86ef207e209c127852101f2016c37a903d0c4e1b34212869f113621f43e6814502ba227c40187a90bc614a400283650706409c06284fd002615c430b861d207640e4275801090f721ec7915115a39601a243dd0370bc6001443d925f245521ee81b818d03090d7e192835e90eb44547f4485d864a018c2178360904f40dc2f18529064a00141b28827200d0d6e2bc85e5098a21ec453885c8697125c20a400f801e023a0c2c875200e40642f18325000a0d9481b8f2300a205948c6801700c63fa41228185207e14842128383235247fc813903d1f8613f4207834a830b46340118017030a3c8c81b85e30a520c9400283651cc639841c1902709fa0d2c1a4849706b610a421586a509020e8c26f435b8bc60c9481b800506ca0d6a1afc36506bd06167918005206e061427e922b8706409a0c2d0191e46178c8c680631fd221d480382451f5a059402880f9206e14a400283650ada180430b861d207640e428e81cd0af206140a251a982ca014429086d3251146362f1800506ca458481b4875a06e178c2948325000a0d94413c06506bd206e250918c8023146400847fb84361b4c3d347cb914e21d23e4c4f10806194a3d3c165048e46a40ec4795914a1e522f1d02d000a0ddc79141858bca1f44401888080e322dc3fd82b4802315e434f8897113e229c401885d0f52131400880c480971e9c43e8786800b40dc038804b104e019403190071fd23c8c0c285e30d9a1bbc37a903f207a093c29084250c4e1a7c44d889f10fa200c3c387a90009178e0c28fad1e46018c7f48065200e14a4025818d24be409c2f1903f049e1094915831b09c2499493545e3863606343e4861d207213b493b881b102a229c42687cb10f6218c2f147c9831a493c2b7418580ca401c79180631fd2012c0129019030a49d43e4435b8a520d6a3e4c24502ca03e429481450f921f34452887d0f061e9c037921f006a1074813838f06b50616803901902ca3fa4122927b0a42147481f903b0c2e0614813803500de1e2442687cf24da41020c2c529030949ee0b2925aa4ab10042294827a06e209c03852418c5a1b02413c82701ae019c413804b00c240b47f48f23084649ac018835100d547763139252a2c713e42bf86110b910d463c5880310520c741a84827a05a209c03090071e46034c291901902ca3f0c01891c290ff135c2fc4827a05a49ec7f48f232032012c011928f207e49048168f232526401c29591630c02493c211852b063a495430b90392076146c2bc91dd06aa09044138155109a070c43f85e4a51f0924947524f89fa13ec813924f20794a4e0b2852324b549ee7f49019063a012c0ae84230306401c291927b2523091492e407180e23c8a44ec31b11394a2e0809140a5130764313869f251a1f4220dc6b304e9105e20b8467083522761ff803f08a620ec42088a7109a205444e833709661a7a928c05f24a14a0e04983ff018a114c3d4880310854a063598436a4ff0c8c1a5527ba3920d52938c4c90bf149be293856ea4d3108c1aa5265807e0ffc0498337018a204c3d1c8a50f45498e212869e896f12dc2589259848a0512929c82725061a7a928d24723920762925d24b00dd076607c81d8a493091c122926f207d48a62bc85a48bc703e43008617207614740e685792452051c2f182410e6e1b0a91cc0930189476e18e824f242a49748e4d239104d458e2b7857509fa0e4a19ac815114e1e14037418589fa0612117c0d900de00c47e140738a364752038d03700e601c4117833524d240e219ac22f00e213ac81e86f520320594803852b24e20cd4816422f80e20574270822f0a52497c2b790270c3a13b481c422f845e01c48b1900702ca) (ReplayFast.packedGroup 6 0x19ee367867a90c71c54876486186ea47a242fc24723511fee02887fa896f016c25b485d8646488a42bc05f23b5215618e9214909b017c948484b81ee4612424c707233d211e38791a68e471c1c391411b81ee046a08cc0f702310cc618d833086670c6c199433986360ce20a3c0f9028d050607c814086ab0c741aa414381f2050a39ec7090e791cfe384873e908b1c1c88948118e0e44ca38fc7070e3d1c8638387208e831c243a047bf90221efa3dac8110f691f8e42b87e29073215c42a480390ae20e23bbc8030eed1e6e401879a8f27200c3c9478b90061e2a3b9c84d0ee521064268840905f222441747d391121f4a315c8ad0c551f5e45687d68edf22b43b7482d915a20b22bec8b70af91ff645b87fc8fdb22dc3f641ff90fa07fa41ac87d1135066e44c819a9057226441a43a1914e0e823c7c8a70f1d1d9645287648c57222c315457d90e615f227bc86709ed131643284c4904f218c262481f90c213123ffc85f0989118e42584628ffb211423147e39092118a3ebc84708c50e8641583a0856b1ffc15a476f8ffa0ad20ffc7e303fd066e3eb819a802b1dbc00a476d8eda00523b2c76500291dce3b980148eef1ddc00a407380b201ca40ac05f24b902461bb80908ff303fc8f847e98e26478a08bc4ef022d1d3602f91d68e671c3c399474b82da46b204cc0dd013118d638986348353040c0d447478e221d1a398c7110e950ea6388874c82af04040ab415582020552193c327075104c607f8130825f03fc097412b81fe04aa096c0ff0259054e0808152869b0c8c1a645898e2a1622397c70f0e611cb6387872e87ef1c3c3964361864a0d82105c10504150ca619483f6825303fc09447358e1e1cd23e8c2e722110d261918348868f0c8c1a3400580c200123d4c53310b91e7e18491a28f3301948a44789864645a23b4c49b224908be1f68430828b0e04117404b8a2e03e402581448eb706ac0f84729a45a1fa422b47278c06152a34dc463056a1a6c424435387020d4a374c52f22b10676183819c8d37215c3ff462d90061f42312c1672499109e1d283ce84db471c2a7426789564622117c03f235644dc1a942298d3e4a343d441d782ce1b5c0ec804ba38e1542002c10104da455a001c0051e46012c0ae81712032000c0299037205903561cd91588007075c025815d1e4600140b8901902d2401c0018065045e40fc36a887b1fd210941c681010a6e144c8a082411cc2398c0ac923925061ea481388031086227c92a84530d3e40f41fc86250a0e08a433f87272081000e2138fc3000a40b428a831d1e460de4133841d06aa208c44c8799103e22943c1804b02d2401c0b8901902ba035403084371f5a01ac1ae80030853070c04740d5800a3c8c0258169200e05c480c815d045e035421b4427800a40b428a831d1e460de4133841d06aa207c452842684cf0014791804b02e2406406b826686bb0404132853502a9099e1338fe883af3f0c0028f23009605c491e4159820205640ab825b03ad099e0028f23205a0de492c422f8202209a025cf23000a0e34025415b80ca4562025cf2306ba401c028815b08523f0c93c84291f863c8c117815b04ce0d74803804b000a145c8a590270d361544272903d242e01bc3c4884d0f9e487481f86e910e910a6791822f02b6099c1ae90070096001428b841d231a1e2c401884310e2227c92a85510aa640f4259860108523fa4217903f0d321cdc8be904088533c8c117815b04ce0d74803804b000a145c8c6878b100621c42a88f8f01f212d43c288a70ed200c4049920f1f59012e20e80050d9a1b5436d903f207a4104217862d1fd2012c7e1921910ea409c2738035246e40e428087250cf10d76133815b045e1074791818123fd012e31680050062463402580930f0a1e2c12088a71006479440a879f10e240ec2888353204e0d7481c84e30c06153a1aec50724fa1c941fc8261041a029a1a9c31b09ce48820c7c03500dd056e791815b009a3eb20adc35301a6406413380050dc208bc791853b1fd248ac81f815b06b20194803818f24922bc43598ad682b708bc00290190dc2099c7918fe9245640fc1ae8533085210ac1a983251cc6398434d87f90962144428b85552076401c30081db02b61acc35e85f70b0e1614135848120821ca43ad47f9800a452c8f990268d373c8c216c86f06c721343c4800086bb4064002853b0202401c0c7924911fa1acc4764353a032099c79180050dc208bc20e8fc3231a1e2c3c48803109a210c438889f0f9e495481e80db085e10b4031903f0a2607648bb8551246a154c8038241096640e430081010a6e056c34d918920821c943af42679e460014117841d205a0c7428a805306aa207c4528783242e01ba117c7f9045e0354133903f045e1fe47918fc315d640b458b900700a208bc7918267207e3f0c575902d00c60c94002851306a61fe48c6914b0f16409c40188710aa248d42a984e109ca40e4300903d06c60d7426884cf20821c9437985c5067619da58bc18110f52bae029924723824632133c22f0ff246f43fc822f04ce0d4c791800515d640b429980632406460c81e900709ca145c028855100224632575c053244e4632117cfe90ff22bac80383531e46013c58b822ea40b447c1874b17800a145c3c587891006213443887cf0aa24874272903f240a))) (q (q (ReplayFast.packedGroup 6 0x194030815521ae05f41af87850f0645948d98553237617ec1848aeb053e42b2575cf7d009a09ec1398201025e07c482581ab00662bac8d8455382b2185c938417d9efa0d941b691790ae1056e0ac85311f763df40be835f06ca0de40ad90d686bf3df42148fa682fb05640ed85311efa3eec0268783236605f4825817b02ae019486b837911d905f60ac853109d205f4856855321ae01941af8159229605640ed8f7d0a6213a4019878522ca0464106817d215a4454873855321ae1e64032878722ba05648a685f90bf6107426b84c90f3e1b8422983f90cfa1d4433f455384ee21bc7be83790dc247d2113c4d7099219f20bec78522ca3df4019884b035613a413b886f02b2076c298818102ae019486b83790a2a153c30081f082b33df487281591f4e484c9088ffd240641fc7dd842902fa1e0c85691b3162e154a0bec22721c605f482584e924263e9c872851102b23df4214827710de1b842a84429805e0134036417d9efa43940ac817d20fe01449098fa708523eea0bec22721c643940be860721b9154e03990d682fb485413b886f2426439411390e30a22056445b854f0aa6432427084e50dc2011c87390ad045a05f40975215a42605640008f7ca423484c7be8fa7005e0564027806f2426439411390e30a22056413b886f21ba181c2a99211242a412c11390e30f0a450c7d390dd114a43240238f7d21ca0564909804f030a139487384e1243148860239219830e08b40975217808e49fa90acf7d009e484c7d390e5044e438c0ac84e9030a4372899d1b32265061601785110c0e06140365213844e438c1c68f7ca4231b8485651d7839a45228b5c0451f1d06768b590c882ff05fc0ce51c789fa47a28e2c18b09fe08ac09751a980ca45aa88ac219235115b627d86f10ad9089e0ac90e51efa475c7d3802f044e060c83f851d1f76073488a8142a387018c8b04af189ea46d2214c51d005e10a2113c1591f4e3df486e822707122bc427e90e5238e435c29491c50ae146a6279811895e343747d38f7d21920f341bf91a8844f089c82590dd06ca3df47d3802f23ae0564872806d0f0a450c578921521912bc627a8af0844f3df47d3815923fe089c28785292386435a113d0dd242243248ff822709fe3df47d3802f23ae05641da806d0f0a07b48a1856f236a13c487586f121cd48468ff822709fe3e9c0ac90e51efa48449099215871e435c28dc51b2385484e0f68570a42347fc8eb815921ca14a429590d720fe21947dd51c3805e470a907c0b3047148361d18588a41714a42b8422789fe3df47d3802f025a005c901907f23fe089a904c20104e5480e872851d1f4e475c0ac92030f0617f40a181cd1f75480e7be802f00d120fe41f8290a3af3df40268fbaa3974704899517989fa4322214c1cd00da472c0a14159a1ca10a48ff8fa702b2438c01680171efa089c83f81612096011c02190c91fba3df4028806b0f0a450c86e83b5207d089e7be91791f76070c026807500d61e0c3ca808e82b300b400b8f7d02de412c023804321923f747d3838502b2475c86b415989ce3df41c2816f209605c4856816920fe05747708edd0a6e3eec0ac804d037a089c035812b0f0a14248a1925721cd10a68728fa7085247fe7be838921b910a67be802f02ba3b8476e91d721ae3eec026806b0f0a1e0c3c787950852438c0b4817102de41fc856904b00ca14dc0ac91f3837a089c09444299efa01d402691f32096058483f8065085245e28f9cf7d005e057427f812d0356021c1d591e9219247c61da90dca3d30e3c1a451e58dee43aa8f1d22d2191476e29b8156a3af471c7be51c9825e04b411381bb05a1471e28d8053005e46f48ea51c58c4243aa8ded1c100d546be3b291ad8f1a021a8d4c3b515c9469e02d8245249d468e100830704e5467e2328434a30b02cc8805183819202628bec4ff025945de1ff8336833b14ac27f889502ae04bc0ce812ca2d3142c09751578a1604b23b8c7711049452e30c90eaa293145c0b481428fdf1e143c191650bfa04648d88143249e0b74108819305f61dbc3f7825487a701440b4918c879b0f3423483d2a07f00fc81f4fed88463fb28a0c5152465030e04980c2a2670174917512b8cae137a44ec6d911394496313922d0d3e20d440c5113840208d2884c53502ad441e2078236a1db08243f44fe7834a137a7e1cfc31fcd41061d991aea07f0ffc199503d86120b4281cd247084240e281dc4e30c12152a81cc82522ba1152312c05b0c4940de3fe87aaa06702ec3b240ad815a0262817c4e50dba1542452c03b1149401e803808ea05b00fc9164fed88423fb2456c245115940a61ff88fca04f22443d25019981203045e25007a4161db27f4c4971fcb104c23b83ca9f87108c21290328aab155425885529f5b01d43b54f8f881e441a439c6d710e53c8e1d2807a9cc70c1c8954e619fca093c8104af1876a46d2575c4b123a90d9e1b3902f06fa409247ec8b709ce00fc4359143066d23b628a91d4916f139c2a743e3a38a0f8a456c74d114f472440a48a5876a46ba1b3c37106ce40a244dc503069122660ed853102ad222e3d0801491130e1c1b7902e90fb14dc1b0487b81121daa43ac489232910e6296843882b306040ac48738a2e4832438c0512411219e1bc921283af145c0eb48658a3648fa3d3c0510f4d) (ReplayFast.packedGroup 6 0x1ba926c16500dd056626785cc822f056408b524980a601aa8dbd1b7236949160278068a47f0a8411a523d8a56055a91bc2f70625211e24c82eb108d48ce2108771248d48be116812aa457021407452278166488e15080daa44316ac2da84dea42f140c2808410a42b121c770521385e6094418987f18fe22022908c7150b0b1614240520389421c2424487d6a3ff0fb42094233846646f28fbc5b30b52137a8f9c65f0ce2137a8f8c4d1098e19f28f4c39b072614a48a6440d85fe103289ed13d095d479623b84710869478e25084a314b947561bf837d1eed47268628f5d0716431a8e2c2d721914706793904302d2402a26bc4d70cfd46f62848130a3771aac2558730a2f317bc8bb50eb8d7a43aa8bbc30b0751459618c873ea29714d40aa51498326167404281b8a1ef176c87350eb819e09ca873c30509521d02872c20f00e1089616e8109051a08923f7c50502591c8e04d87ee87d30b8c1f4864b0f6a22cc39150e389221c8286ec5050255435e3568730881b128420650c9832606e2391c5a109221c8a424c491109142b6333872ea0ff053c8f5504b8ee6209a43dc4a510f53ff631b87d09fbb0be439f4fbb85c2192c38f4fa78bb61d027c7c20104713df623883ce9e331f5438f4f158d0602dc13a444f8952113a770c3111dbf44343904edd882a11dc1e74aeb816610523ddc7f10f75236e298815490ff0fc404c487b8d121cfa425c5450c1d20fe17384950b161c82400c3ed08651fbe31b82388fb316e48a247c7a3ee06da3c3c30521ee1cfa3a5c53324011a6e45c88ab1021154e24686410e3d0f0622e83c0896344b438f448b8d2e1cfa227c2ff081b1a2c39f43e985ba122c04283d3814a03aa1dbc50902550ebe021812886bf02dc341827286a73be47c9816b1f350a5627f812a848704ac09484c7002e055a0e5c06322b506c60d881cb00be017478a41cb83623ccc02d8f188363013c02880531fe1067602883770a4601bc8e083548317445410c883e82b70fa434d415986c61f1a070c035066a48b204bc783011b46cc3a640119efa056c83f808d0022058404b80432095004604680d9002101b628b86e12355004685691ff1efa3eec0268011219200d403687830bfa1e148a1815b20fe03847fe84b7236a47c47d340e181a60232061c0710fb206e204bc08d02b641fc7be816102ca05a482590ad238a438a008cfa7011a01140ad907f1f763df404b90e302d2145c0618f8f21ce13941c686db085200442a840c382b641fc7be809721c6145c7dd816906ca10a43c185fd009a493c07080c32159038e268887e81c3056c83f808d048a034c7fe40c381b2023204bcf7d012e435c1bb8fbb005e056c83f804d237a1d3204bc4fd011a05642928045071e49fc204809708e2458490080630869025e04684fd008a0e3c93f840d079e47a2046c15b20fe3df47dd804d1fba00c407190ad02ca01a43c2809722863ff404684b10a46145c86b90e300c60674018838322ed02367dd8f7d009a056c83f8fdd0062038c856816500d21e148a1808d219243741bf903f076a3e9a046cfdd02b641fc7be80311f76038c8568165009a01a43c1808d21c6030c825878522ca056430b911521ce14948d98552818713f40ac86170a4a3df4018804d00d21e0c8d9818906be15c2046c15b20fe038c8568f7d1f7601347ee803102ca01a43c185fd249e090c0a181cb038a09dc43787870fee1e148b2874b2096030c86480470a1643741c580e10dc20a542a8820d096a023409840e19f763f7407190ad02b641fc7be8165009a00c403487830bfa493c12181430396071476f8fa701c201c407640c3a1ba038c8568f7d1fba00c40ad907f02ca3eec02680690f0a450c4528fa6812f1e0c3d185fd0f0a03e48d38245012612ec0a0887b018502367be8fdd0062056c83f80e3215a05947dd804d00d21e1c8ae87830f2a1e143c780f91dbe06ac7d38075010e1dac1d583b5075e0edc0708097013e4324400878908c60d9404684a70946113a076c8050629038e7ee818b21c6056c83f8f7d071a0f4c018878522860d4c8648aeb0316438c7d3815b20fe3eec7be804d071a0f4c3c185fd2292072c0e280310f0a450c1a990c904ee21bc28b81691dbe154436d90e70a0e038c910904a81c701d428b878522ca09ec07c884b02321fbc0d88211012601c415a876b100a0c7c190831111b6038c07687e2962f48ec3a64aeb89c213a4272904b2442439a3e1c3f90adb142c90b418b82b641fc7be818b209605840188fbb009a15b48ff806e8adb06348ff81590c2e1e0c8d987852286056c83f856d0e9a435a2b6cf7d006215b427084fd0f8515b60ac8525237615c437a838f23c6439a0c5c15909fe062c30b856c8f8745dc86445878f8604622b6d1e52375154e1af856d21d50d7e7be804d06ca0e3c8ea90d684bf1fdc148425b80861424119812e82fb142c023834c82b705642988f7d1dc23b740ed815b02ba055c0aa8021002e05f430b90e302e205bc856904b04be096c8f982d10376161c0d4417d82b2076c298927102b2076c298815d02ae005c0aa8f7d1dc23b740be90e302e205bc856904b04be096c8e4417d82ba3df40ac8ee11dba46ec8f290ad02d6412c096812f037a06ec10082d1061217ea0adc15903b614c47dd815b21c649140c18617002e)) (q (ReplayFast.packedGroup 6 0xf229b2c4590e814d269a481b4a6c70c5c45f5191a32201ba9b0d2e903694d7e180830315553cde7978f1d02da3cda9aec5eb0e914d6e23c846b08254d6609a8b06a6af10043715349820e4d2226cc0cb20fd134e26984d90be94d5617486710b7e1cb29a9c52b0add4c1634180b726094d462e890e6a69f4d3c3da88b31ff94d3e04d934d85ce444232dc3f30d4a196c966419b83361db245ac305095222d48734ccf99ae1a246675331840209ba780c0b726813bfe9988f409dfb3bf477f816d1e014d2e74c8ed502e238829a4c09b04694d1e200888aa68b129c182848b018222d29a1c30310f54d0604d80daa67f419c7a0816b20254cf610086ad04e14cee46d914b0e914ce61fe9092a66f12947d3533589220ee43905333a2961e640a98061086d4cc679681631eed3b7624b8edca65f125c880532d85b61c7a995c6bd0e9d4ca605b80f0a64f16e43ab9258a64b1de4403532388b2039a990c48f01cd1cf688f88a0838f071c39e531f8cda4c76059823aa637458c38153198ace0e6298bc5f323114c563a886ad23f21cba989c5830351092e125845f01e543fe25390fea23344648c953118e4a0702987c67325354a4e16c9292a61b02bc11a530b8b6e1cca984c0cd06b210da983c0b704dd4c1645a926086bf49841af80f0a543119c950530185f24c027bec4651ef94c0e17481270cd608da125d0f90fbe092c0385301915222cc97fd283101d4bf616d92dca5f7159c37f52f9832606da97bd2df22214bd6093866b04754bce3aa8680a5e31ea406d52ef8182129c976c30f056743ec07841c78566071c12952eb892a0b9c073912f0fa147168e292e98fba1ec2973c28519814b8697392e116354b9e147828319ad4b9619d91fea5c701840ab513fa27e1692970c28515b14b7e88f8314a567125c95952dda1f203b296dc33b07994b6611d92d7a2ae105a96ac0b701b54b4e17a82f714394b462b5917ca4e3131c938472384021c8a165c2c705760b2c7f352cf8ad61c0a966c2050c694afe2b192be8f931f2481652cb846e08e4964c04302594b1e2b59170a58b166c5c152c38e424a9695288b284cf1aac13352c1840600aa95fc66b0dfd4af624b833b25421042125c1cf049603ba95dc2e50922168439088b1062e48aa957c6bb255d3f9e8938fe705a14ae617b82f314814ad617a92b4a56f06440e052b585e62f2a358c6b104794ace19d83c8a56317cc26f52af8d6e137a956c6370dfd06860d0920ca5570bcc3ea52a9894e03ca953c5f124194a963c08314a547030425380f0a54311dc1e450e38b32438a94fc33b253b02cc20b529b8676105a94cc4df0bda054413846b1858e07022f6c6a70d62137a2f4c5e90bda137a40dc709103509661b582589c83145c720521585b64852926c051249949561bb92549f4f0c0c7d347278a221c9a367c4e50d9d43ae18490eaa48b00c4922478789521e1a036c16700d9475e02891d68afb1c342be462b8e1618aa0ffc0fd03fd1d9e07d8766833703ec0cd43a1863e0e82947c2e324554986254928e89170bfc245525985d64962905c2e7241544ee284913a95e30104578522f8a1248ba7ddc48d1f7521561c1926080bb017442a510f85b6443a06ec32501b9455e023915690fb019443e47f9808e1fe294bc30521f21ecc254928f01e21a0c05b8434a52b12141ec84aea457124c915529389260c4c88f922aa52322cc3c0916ca51f0c1439f472385ce125488e88ab01ce1c8c3e8528d85d602cc3398238a51305248f5448b894a122a942c2d7061d4a0e25490f90f6603c4124873ea4fb19b420a526f85060aa2445c075006e222a575c66d15d54966333872ca4330b6c2a9520b892a03a28edc6ab0df9461e2e18732878f1aa48c343c5878a0f1c24042ad8a02496212cc03509ce145403788670f0a1e0c8a191b3066e10fc92d425784b20ab412b472789c61c9a8ecc52f0be91b3e28986cf0aa146c62e98698a277061c917426d86760e6a0a1c26d02853a2e122804a9ceb19943974e65831a3bba27ac4f500823992432c05f10c939ae02084f52361009601291d89ccb46d489c91b09cbb44ec3904e0f80861fba702c0470fdd003e00780c49bff39947078dff02ce38126fdce5d1bf6383a3e4c7750f9139968ed8e6a9cbb397473a81611cc939760b4816f1cb939ae74581691cd537ee6ff81631bf5476e0b881651ce93bbe377926e8b93187427c85c89dd7187427c920a8fdf06fc3f74ee78db248ca769c5092431037606e80df020201940154ea7a43204bc11584149d030d940354e69895203ca720c4e302d2153a719c49505ce1c820c2c61f03da079c71981851c8113a603291da830b187c762827b0c260b0c23a861f075249f430e818488ff49ec0db418588fe11b470e8ed31dce01340e68e8106ba3bbc0c28e690a0a48bc095812d1dd6005c02386cf02a60f2c753829b1af506161c584e902de061293ec58b165e285c5eb8c1305c60214182830f17ee201c2db88ab18221254390527b8fba202a93cc4951dc13a9e76283b51d4d441687c91048a370dcc28d488b9116029a93bc4f90ae149d6211819ca4e71334015526d8afe4a12935c7510e5d49a632b8634a4cb033c06d4233808608ca92ec5250be901a63c28068a4b7014c1aa52598afe473292bc323064a0e5a92ac05302d6) (ReplayFast.packedGroup 6 0x511e172871ea5af0b8c0745281819e4a0292bc0b30cda4b5c98f4a35a4ae28d41cd4dc985c6511a092c1251ac210ec6ad4125888211146e44049824a012298fc2a3263d517e90280e887eb02a41fa545d8942128c24f8aa2a8b72efc5f2934517b51ede3db84aea8b314dc26f4d1d9a3a10ec693545794a610ec52850979e860dac7a2508da11a0db484b545585b24672a29c47708d21052a28c2e301cd513e1758734917f50dc45f544d89423f72a25c2bf056e08daa24c4a105f246728ccd1990551511e1738b6a815b0fc405654458b724e52a21c56d07991ac635883cca8830b64074543f890a120c67c537185b64dc28c1c5050b990fd61fa91828d63011c3584a8fa87e110c2238a8ea87f2a5421d8a9ea8770bac8f98734a85b0b6491b4d2599d6112c69240ad840602b2562c3011589460e101918282b3131c0ac527385ee0c5287ec2bf0fd12646680928f16d126364c8844b088e26324c8c991088a273a51ad273069927d688e928e868f140c1a349ef946a50b44fa828513dd012605780488f6f1edc078505d85ee43f281ec711040240f279bd05d287a50ec0b1816f1e6d50f682e817102ce3cdaa1dcf1f02d2400282ed43b20ba057c0b58f36a0bb41740b08f48a877406c80481651e491ac617480450d61346e16382bb0479345668d8d25088e3452a1cc487090a29f2960d12725820b42a1bc839095d50d688682a8a867128c25752a585b64a949965431a4320b6c3ea542f895e1edc079542d851e0a0c52249ed93da0a0c5075105a20a03ca51ac9f114b20a1c51a542b85ea45b49bb8a0a9a37110c21d8d1aa85329cc2238a7aa84f4a8c933869a81df0c04077539d8cb24e72a12d28f2847447c9bb510385f2440c43d52e989324ba2555c2f905ee2aaa915c0850b3a48aaa10c69b19091ef63de88bca83f064c0e8541da2ae43741e6541b8932468439742518c8e4fd2077d0f90fda01c407781c504a150668968720a82f032c0a78274a80f13e428086fa8aef13e42bb53ef8a1219e29d0d3a127de32329d0c643280d455603091549f6f4e8456c8ad104fa2b827d7c289051a34b277ecefd02e23eba7d5cfab1f6e05bc77e54158b7e198c3965413895645daa08c1f504ab0bf412a43d385be123c1e9540fa21a2282a06c66d241d1a5e0608696a8174b540785409963204245d554078c8231faa02c1f527e9500e13e8cc0a8030b6c39053ff8766350a318c5330c614ff60c982dd0edd4c1645590e282930c1c0a4830509524a249828270a58b1f6c3b78213036d36366c68d91175e16746f44d8d9b1a16649624d8d9b1a2eaa8c3c2ed230d1fc60fa82f3271a1fc412953fb85da195c39750fba1f64e329d5c2ed05a144469d59110a7f3448461653f78a0a17129fac2df27e94ade08392b6a7eb4e7c951460d8ed2170c3a186b90342468229ec5d90a7a18329f9c6ab24494fc61308414a7df191c6e753ed8d7a48929e9c68b0ca94f469e88c4d27a6310a9e8d3ed27a64f429f6cd2d050232829c1c1f50441484e17c93829bb707d49094ccf9bb6333a909c27d24254fae4078740a7d315ac13653d785aa4f5a9f3c2d90629071e0fa81c6a7cb19943b453bba2221f4404d93baa7c74474951512fa54644bc7dd53e1a23e4a8a9dcd11d2771372e9518dca901f0b9c40753df8c7e4a1a407c8b911821eec40753dd8d661c029edc7bb100d39d624c8e74a73f02949cf53d9840e09ca0e3c7090d16071a9ebc2f927ab0a2c18953d384fa0a1464553d18516335a9e7c1af00e14f361f786caa787126c9e153cb851636ca9e4c4a71bb94f1e33286fca78b0a2c68553c38b7a4cae33183f6a2570c24995464589361ccc39785ad0b7a44aa31ec63d0c8a13129e0c52909bd4efe15c8272a5d319941fb522ba1924ba491553bd842206d29ddc63722014ee640393708f770b9c3dd48a385ea4a1234bc2ff0d2e228c24541d5813a02843bb412f89fe04ba0e9c1d5055e074a9dbc6b3019e106c2748436a76b181439053b382122e3a7d7c16b1f5d4ec68a7847723494ebe334865925614eb62bd819aa75708743e852a385be123c05280e68d370bf4951444f892a1a6c22753a98a4e1b2a9d3c21d1f8d4e960b790aaa2d3011c8b447bba23a22ac888821b0fa1095606084a704aa1eec07853a385b64da69b4830ea7434e84621828919414e8613f828318994e7e3d68222a73b19a426f4ddb8d161a5c6ed4655a6e62012328c655096619429cdc2d7036d4ac62f892b0a7330bac9658734a61b08e4021823682430484986528385fe4a0c3d5539789520c14078539585d619cc24c8734a7270c149414e69860a39a21e8c49707a211dc20c539182ce3d026c6c5a11b194e3e1ab8398a71b0bcc187538b89fe13ec11d5389a2ae0f329c3c3ed229f0cec8a753858a02171a363c5350d8d4e0e88187408f7b1df4305412d846a1ef409653818a0a171a9bfc3ed092e0cec208537d85fe12a4930824d01e149ae175866724d54dee31c885aa6f30c649bbc2d706290d7e254830521f21ecc1af50d78612435a3dec2350a1208e215ac7bd05694b2e11b850525954dd624d85b70e694dce3d9926083734ba40dc5365a6ca1c829b8c2f9062904ee09e813b2095071e17d87b30fda071c038536f832606d29b6c6ad04e54dae2b38702a6d344343e85367892e)))) (q (q (q (ReplayFast.packedGroup 6 0x158c37785270dd601e4a3e838306d2521479686b302be4cfc7b58065112901e65698073887a159427c84ff0ac61bac039807919e62b7492c92a72786311c5ad8ce5021202142ce8f9280f301cc21e856509fa13e42b186e70dd601e457992e9254e4f0c5748ab909ea2b9203cc6eb0dce1bbc2b184ff09f213f421e80730aca01e414490230d9a1bac37386ef09c2158c27f84f909fa10f4039856500f21294144810d09fa1bbc37386eb0d9a42e43949092894b0a2485c9093215e408c622804102120cdc40b881910ee223c32684bf0b4e0f64a3d407989c21b3438c92590ca22bcc14184a500f1194685c90932046311402086510eea0cda252c6830d661ab4252471998be4ba495393c318ae2cfc62984f58b3a43a2252d259047635846b8809b263e129416c8d5b1fba123c3bc88b880f332c492c8c3c80e710f42b284fd09f213fc2b184e10dde1b9c375871919ce01e40398acd1ab20a0c61e407380f21bac377856309fe13e427e8565087a339c0398ad704fa424c85790230b32166c27a407380f210f437586ef0ac613fc27c84fd0aca339c1449093215e408c2cc8af1102646cc039899320cd01ce945914b1f72427c0ed80732169264e0b08f5280f31ab4359843d0dd61b9c377856309fe13e427e871919ce1a0c03c8c61089a316203cc5630d5a1acc12086eb0dce1bbc27f84f909fa159421e8ce705b61c1c3418d5515ea2c8c4ca899314de0a2417b84a70552424c85c90af204620144038599021a084c87c8af10ede03c4079881300f202fc8194d5585f2358c20b8d549ac7026c6b14d55889a3554246864b2549358e17c8cd48e331c646734d59a12642bc81185990b3601048db47198476026c98f871905e6335616d92f699534b7c87a47198e3243d488e880726e2351c21d8b2396461acc3568d62964732a43558cb28e3332ac6ab820121d24c0c2cd8b74889b0be4252916526e110f62b284fd09f2157c27f85630dde1b9c375868319aa2c8c226823b01361c6421e8aef19de0a0c65686b30d5a357c80a8d6e887b1bac37784ff0abe13f42b28563089a1c646ac947d1f1a2c5421e8dd49f1b1acc56d8f5d06ee42fc3d4928b1ff209148374d599ab21b9c375838307fa3e226acc44d0aca157c27f837b06d235646ead31f161d356627f855f089a1c646ac82831baa4c7c6654dd58dd61b9c377856309fe11343598201046e21f48694d59a63e346238ccad30dd61b9c37784fd0ac6157c38c8d59188b4ce485c4ad38dde1bac27e8f8c8e3313fc98f844d8dd61b9c377856309fe157c27c84fd0aca3354591844d189e2b4c38c8dd5082e026c3418283188a1acc3568c87192a40562528fdd11723d0e88e934c9bab13f42af8563089a3174571c6eb0dde3e3238cc55f0aca11345698c4f0dd61bbc2b184fd19021c6499c8c8115c6317238cc55f0ac6113462e856515a6313c38c8ae385063114359843d190d1c662af8563089a3d0c62e444d8dd61b9c377856309fe157c27c84fd0aca33545918ae315de33bc144844d1ab2192c85c444d851242e4a3c83f90512415c6ea871927fe408c086922d1032457480a86830d9a521c22688bf894222fc7ee5015882e026c80a849f227a43d280ac6cd0e51375614490ae95c71bac37386ef0ac613fc2af84fd15c6409480a8dd4a0af424c10c902a9bab375413f8ca30d6651f41c19484a04b1bac37784fd15c60a247c64ae395c6405637586ef09fa405410c8f8d9f1a424a80ac4fd09fe40ac1c18f2c95c715942af8ae309fa1b9c37586ef0ac613fc27c8cd516461a0c7a1827d15b61acc3568b15164a12943e8912d1fb93d0e27e86ef0dce423c1c18f429f1b0e0c7a94f438dce1bbc7a74dd5a11e0dec8514cd5a4b24ba4953872d278633546958cef088a346266accd515de31745bb8d43051204240428f8c99ab3354a3b8b0e99ab335414490251911335666a82f3202a37547a19025888a320280ad01f202a0ff45ce92931b053d0ea048c8899ab3d0c665844519a93d0e359887d291237546438441191137560849483281121f615b82b90f5221f41374b238aca13f42af84ff0ac61bbc69a8d6d2916375498f8c931646337c3598de1088237a2591cb23051235b412090251e860dec7a35025a04a0e0c945901502c2415aa45cd6d088a37a29f0d3e1061d522680a8369202d3cd60af8f34a7ff4d9c1bd93fea8fb51f47ae54879ade1aac6af502587060ddc845816b20495216a428f2d02be3d4aa42d33f1eba21f41b48f6aa8f311dc2348410a1d351e48745483888a2e72a40d4811e4e3d2c0af8f38a90352040b581652015520680e816120bd51fe24b8410a8fb40ac0b59092a8f7000c8708219214944e6857904d02be4202394c3fd0e510ce689c8338a8f30ff48655477888a2c628e8d1d10ca151d69a6926701e1483e1008299241d3b7e16d859b1dbe4ddaa39c667289d51c62db946aa8df16dc3a983f6a8db0c2c3a4546b8eae4ba2a34c55b0721519e16a828b220548362d6920ca8cb16f43378734a8c70b549ea48bb8e12064c45d8fa69f570b7c0734efd9dfa3eaa99ec29b2679505615292cea61f02cc987425980a6096292ac03324a9372616c8dc8a54f0bb4a0a5125834a4a9a72ec6d122492efe2438e5c815b0d04056802a85ff0bfc5df545f85b2517aa30d2911091) (ReplayFast.packedGroup 6 0x7920efc05103be0762149c7150e224762070c18902ba38447018df90dae038414982451c2e14bc705837510ad0a4e0ae921d0bfa21a43e68835048e1b5c28b854d0966498a122c7150e1e18043018e1303cb06fc9c040e182ba48742fe88690a2e1c54389871101fe169c70484e7097215347058601064a137c2828e130c0617d470b402d83120b24162826f02ba1c4c388802d01c238447018df91c36145c31285330bfa169c36188691c121b348d540e1864a1c5423e82cf08e611ac07f80e11cee392c73f804f0a6618c42d385091cde39f40f2818e81c303842998ed11cb218940efc7cf036309dc000c38d0001063e1c2818e81c3014419287150e261c4407f85a709be138428481b101c209140ef86ca848b396477486dd1d15077e28b80510e2611cc3888479086a1b0c3668e8b0aa2393c72b81df10d503860d88e9f01c23b3a0f2c78503bf450c42a41b1871a0e0c74f402d83120b24162826f02ba00b42d3871903621c4c388829303be38447018e1b1c12091436184e70d9a012a0efc29303ca077a149c7130e22395472c8e511c9e13d436586c3083a1b341aa92310971079612281e5109a189475741e58e261c443e687cf047e09dc90f806f083a00d43658ea483bf1c4c3888e771ce239fc73786c309ce00d43668866805b06240ae850f005a39dc7018e4b1ce20de48e58379000104c68998868805b06240ae802d0a5a3b4470d8e591d6e0de431283630f9d00b628781b103120b24162826f02ba1c4429c802d048a37e472a8e5106f204c43629141084504c62398479086500b6239847908660574287924f0bfa21a43e687f7098e062438a870f0e221b1436682930262070c0ef81e50b8e00b43ba8e111c2e384c3bcc4e30c061532016c50f02ba00b470892351c2500b6263850f10e200b414842938a1e05747578293205e3ae43728eb485270e3470541318e221b14366815d0a1e493c2fe88690f9e09dc3e687f7047e131c0c48423052618040f581310eea0dd4708477582ba0de4148836d041a1fe2098c15d0aaa3844148806f005b08340168130884737e472a8379205e396c3728e5685270a4c1b288ac85271c4436286cd0e1e1dd42118e171d9a0de490f82931962113465944238e221de42118cd28ef3176c661477588462f223a5ce6d1c9a3a1c42b8e948e331c6470483771d351c661b483831c151b5674c86d71de5194636a86e11d29193e299842f0d951856739805f1d59169e38a871301fe0c8c28584de8a3f13ac1fe83b3066113d628a85171ce10db67578e9f06da3842193c021064d12fe1ec8599177d12e6273836b23e912de210851f0d3d129628b8550887b149430a857088571b9c8f6442984361f220a1c517028510262ed881a86a30bdc251919c86730b942cd8bbe8317201c08dd11d115621d43e84079850a4e3201ec03d09e6046a012c6eb06721bac0128079078a0e248d48f4080f341dc8d483c4804b1bac1e286eb004a3b141c48e1c804b1bac3738351087a062c1b287a9085200940ae809700e6149c366842b0712000c07f856d0f120fe403c821b1fb64804191840888570d4437586e7087a062c1b287a908520c8c012815d012e01cc29386cd1e5a03fc2b6878907f201e410d8f1124021026352842b0812137a03cc24505221fcc03c85fd096d10f687083891f11062e04b86eb06ca1ea42148245004a057403986cd043213cc0c5927f07f20a4403cc7f50fe622342fe807888533fec1c48f1a88130e8c8f7418b805a062a1a8c6eb1d920e2471040258dd600941a880450dde0d9497883c5878a0ddc1c490d2878b3dc41b78f6a871f4cfc0b2815f1e590d4601280170a4e0d943759159021b0434869837b217d085e10b82191fc10096375802506730ce47ae837b1ee10ce61c48383218900961b286eb06720d441c4807324fe0d2424b85270ae21bac30e802521a50d46039927f0692125c3758f6b1dd6009219cc36f06ee3dc2086c34f06de043204bc0970dde1bac7a983892149025e37786eb1ea61bac37780971fee013c7ce802f00d61bac37780971fee0ce484f8423009e0d4219cc33900e60e3c37586e70dde025c921927f0a4e471c2148409092e3a5c74c8025078a10ac900402580e6149c1e7874b22c20e8c35280248853490c93f84972202480204bc3390dde1bac04b909f071e1ea204bc6eb0dde10a404b90668853060c002409786721bbc3758097085220a43a644298f263ee48528f9d005e10a403a815d02c2408c8ab8e05035642bc1dc808686731bac37790930dce42e47a98855103a1e2c01a8ae306723fdc027806a86731bac37790930dce42e47a98855102646cc571833923160e4a19cc7a9213e10f40028338887b060c19cc74d20cd046629191d2821b43141b490d280f3194c25c91a680e701e4039843d0aca13f427c84ff0ac6138437786e70dd61b34086811906723e247968f5300820ff410c91d122290ce637586e70dde13842b184ff09fa159421e807300f213e40868f5d02330ddc1c1902b219e424c3668033043204640c587c10f8a09042fe888f0c9e12e485f87a9251641bc8d38ff8821b04347bf838321950436366810d06ee0e0c84990bf219e40ac3d480331ff2062c1208245251641ba086c59b0b323cb47c48f5d07fa39ac020833880f301cc2b284fd09fe)) (q (ReplayFast.packedGroup 6 0x70c76685f70c32505208fc035240d01b60c4805700620384000815d0e2a1c4c38880ff03ae169c74f831b00da0c9426f84e10a0a142408f8ecb1d9e04c421786c0826339dc07c82c50e1e0b241388ed10a42091c36486d30c4e18b46718b550b261312036c1890062075c2d38e7702ba3abc1b681310e261c4436086c3083a090403641d780ae00c40c48e7702ba04c4299852d1d5e3b341bb814390ca38f2098c031031239dc07082c5059209c476882470db23312036c8a70231015e01881891c21012e38a8713064a4f02018c0e1000200c40258e031c1201b402b8df680db04c4705851702ba1c4c388806d10d217f40ec924f1c360904327413180da0dac02f9140809700c40ae8245009604c401a84e710cd04c61bc85150262050c2aa413186f2014c8a0404b848a00c4070800102ba03fc0988e6f00a2012c36485fd10d20e3428b8873028748d430081e51d41012e74d87130e223a940a1842f0a661ea427086cb06ca09040254131848a0384000815d09ce0e14098825903ae450c4358551094a13d48c58e7e83af0574070824502620e1427381d704ee21bc25281ea83af057407082450262075c0f54259870a139c289855110d621a48a185fd0d9207ae42a8e7c82630e14273815d0262144c2168550826314241c284e70e2a11f438982cf08e611ac07f8131064a137c318850f0aa221bc13b81ea82630e1427380351ce2129443782770261091637080e083d739fc0ebc051031d050e38a847d059e11cc2358ea51d36023619286308063038437080e10286075c122803106f205740f5808d005e096427184e51db6097c9264259805e219a122c031081e0962046c08d09ca38c2046c15d01c2050c0eb803103d60de404684a483d707ac0178e2483d7091443381bf09ca08cc73e403186f2014c0ae81eb1c861b84018918d048a097e13b81e510de18042aa41eb86f2014c0ae81eb249509661a7853b073215b2122ce7909c6219a0f5c02f0062388a0ebc14301c2380c2d3815d06ea494470d852d1c2e21946fb41438b4e142c19180e10e2a11f41678473058a11ac16480ff0286380c70586310a5e09c470d8e170dae091c1228e211986169c287815d03d6187c3fc8e13041a1de412f886c8287050c0eb8eb103ca187c75c41d7828603840eb850b06461c5423e82cf08e611ac07f8631036206fc0f287f90c3e083436a8e830f4e3bca0d8ce79084600420a1c15d01c2075c12c85a70a5e11cc28580ff064611ac38a847d059e18c4271850f02861b5c2a681b110dd050e2718e7f1dca01441c68143039a38fa12cc4e302ba03840eb85a70a1e39c412c8eb70a5a3acc14888690bfa475c71d4291871a390212cc6d724361b220ebc5a70c0207940ef8e711d62014427186031d6614b40eb8eb683bf169c28583230e2a11f4167847308d603fc318852f03be3b94301801083bf169c29781df1db239ec271805103af0e340eb41df8c06181c75e4131871a4932070ce071cda038474285a703be3a1c294852f1d1a3a4409885a70a5e3a442948e8d04b221a42fe91d71c6d09662d385291d1a0e3412c41df83be062474641df9c0e39b41bc81df04b20236046886884b3390474781e50c3e3a620efc60103ca3a3c3048e8881c3038474381891d1a381c0ae825882471c4426940e18e2a1c4c07f832501c23a3427f93c081c339b407f80011c0e01440708e950a420c940ae8385024614bc7488363116e04c6300860303ca3a3a091c5211c0e00d40ae87150e2603fc26f850502463a3c148886b2286410474440e1864a057438a847d0e260b3c239846b0e221ea421785330c620d9436586c109c2159412086cd00963a32000c15d058a0b2413781890002381c7368e8d1c9a014428b81df1d2a0a4c0988e8506aa139c3898711116e154430086cd03ca221c0708e8e86c701441aac86f04ee063a098ce0703123a3414985170e2a11f4167847308d603fc191850b0c623a1c098847301fe0c8c235871508fa0b3c28586311d0e381c0c48e8d0526145c0ae87130e1e21847498355023a06fc9f78e8f0d9a48d21aac47301fe0c8c235871508fa0b3c28586311d0e08cc722803124e90a4e1c283791d0a3a1c29985a683bf00047038e6d00a239340c48e8d02ba48743e785fd04ee21a40ef838d0d9e3a4c119918d1c890a46389870f09ce0e142a886cf0d9a4fbc74941df83120004746815d1c0e07ac0df8e8f071a138c7368e4d243a17f443486830a2e1d2c2a7829301c3180c748402d877a46d2000c18902ba00b407080011cee014436487cf04ee077c74f803500de0dfc75d41df831239dc0f487f9041a017636c87a6800300b4070815d00ba077c0f280011cf2138c301838d06a90006070815d0d921f3c13b815d0001077e36b80e102ba18040f581df0aaa0e2c1c28e731d3a0d8c3fc41df8dae21a4436886f0bfa1fdc13b86c91c96013c1248291031e08343fc8e6e80bb00b4070815d03be0174259ce7b08671864741405d80ba108e028838d10e50d8e10687a683bf01740f2836309c6077c73c43638dae144c2a688690bfa0d5436483631cf50d5628986d70a9a0d5402881d686ab21bc13b88690f46392c1248425243d017636b85130c0207940ef8e791c9639ec27183630aa221a48d9805d06a90d8e1bc8355852639c20f2c7150e1e) (ReplayFast.packedGroup 6 0x180402b87150e2603fc27f835480770ccc0f281d7081e3b6427680571c5e00ec016881d0f16492470b440f8e2a1c3c9fb433386660e460eb812286db075c1a7805706d50cce0eb81e5066607940eb834f00ae0db41d9836a86db07940eb834f00ae38b41da836b872a34f2199c7150e2603fc27f833309be266c1d983b506d61c5438785c51c590cce27f80570e2a1c4c387852b06da17141c88e790e9a20848a18e2d00760ed41998d3d236a156c1fc84f10cee3b6a1c8c3b30c0a35e21b6c4ff00ae1c5438980ff0c020d541d983b506d7103c71641e583ae1c5438781e51d3e13fc1b58ea10b8a186c755436b83ca3a7c74e87150e220dac300860524ba3a8a1b5c1e51d3e13fc74e81d700ae1c5438980ff06c60d566bc8d3d1336156426f41e59d3a075c02b8e3900b2208c41581231d421824713813187720f7a091c7150e1e04c202cc05911d900fe01f81d70e2a1c3c0918ea1026314140df85cc824700fc74e81d700ae0004091836315c9048e1b6803f03ae015c00087150e261c3c07f84ff15ce0d540918ea50a4e137c48088f10b3223ea091c4ff007e3a7400087150e2603fc1aa81e50262181475185250246137a0f2c001007e3a740eb834f03ca0d8e1dc8e2686ab1c54389855911ea137a098c35511f604c459043558ace156447f84de83cb1a0c239871108f210c41b5403f83ae0c7402b80010e2a1c4c387871101fe0d8c01f81e509da0d5427f839107662b9458188f111de2c148da84df1026143c2ad85250a4e15645808aff0c0a1634772868510b50e461aa84ff03ca0d8c04d81d700ae000407f839126b61c4c38786770cfe1b3437386f5041a3b0c74483ff05250e4604d87150e2611ac387847908323b04211840308522c4447c859909be1564587435583ca0d8c01f809b03ae015c000846b0e1e11e41aa850908320e4428a84b91d82100c5888af90b3223f225cd041226e134a1c8cebb1d9e0ecc2018af886ab07942768363007e075c18e805700021c54389870f0e2203fc1aa83911d760ecc58188f111de2c148da8aff0b1a137c40986050a1e17f4766885b239a14b473b8ed10d2620521c8c35503ca075c00083910766182457f43918a2a07942768363007e075c18e805700021c54389870f0e2203fc1c88e290c060ef40168ebf160623c44778b051026450c2c684df10d6216c29684b90d0a3b0a1aac36300ae18041aa81e503ae0d3c02b80011d760ecc1ca8ae4872313b428a854f10d6450c820838b805a38a20f2c36303ae015c38a870f03ca3af428285c50c020e2c75d83558a2a40a20f2c36301360d3c02b80010e2a1c4c07f935b072214240f283ff15d223e41aa439186c6026c9ad834f00ae0004270853b07220ffc57444e186c6026c9ad81d700ae00042708e3108062ba447c8e2d0e2a1c4c38780ff0a0a38ac26f85590b89138600083b515ed0dae582868915f50d8e000846b08f20d8c12d841106d5134e28a8609116d0dae00083630086075c1a7805706d638a4269839515ca0ef43f78ebc89a7000412d8ec100ae1c54389870f01fe13fc2698ebd077a10a421144d389fe10b638a870f07161712214cb0311e22be426f86410ab62c02211c3fd15d100b601d802c8717186c764436b86c60dac1d983b50715103e30d8e348717010c00087ef1c590db61a7839086d7075c0008af90002075c478805715ca0d3c38a871308e611e407f839109fe137c2ad8527160210c421f8afa86c7075c1a780570002391c1b1839315c90d8e1da8e2286ab51a426f41e58a12079219ac50904b60b26116935b0cfd0a4e21087af1dcd0a46210915f2465097e58b902c84b339dc34182c505923a341388165048e2b6a122ce8f02e2384a119c52b04e107ae0b286c883cb0004389870f04b64d6c33b41d99aa6176c6a641318ab6137a02bc36500ae04c43c487188263015c1b281310ada1c620ebc47d08d60f2a098c1d70262000402180b3025d075e0988365000207642ba800108fa11ac0eb91570795076602b800103b245a438c41d988d611e493e41d788fa11ac2dd83ce826304c402b8e1106ee3aba098c057237e38341bc8eac80af015c098804b06ca0e3474f819d8f12063e000847d08d638141e741438af2180c2d241419c0a3af202bc04b00ae3842098c38100960e0c708404b81fe13fc025411f809e063a070c627085101be01a904080db1c54389832528b100060bd81870001015e1c38e0c806344dc2524001800203840188057031239dc03686cd023e3b440378047028605040988e488287057476886c90f9e09dc23e846b037e38ac0178143079e1e220a1c365249901be08f8e9f006a057476886c90f9e09dc028838300dd050611986fe82631fec3d38ecf041a46f208fc473023e03fc235871508fa0b3c0988e9f064618c4757837702623a7c2d3852d1d9a11cc08f80ff08d61c5423e82cf064618c4757815d028504c608f832b006a06740a0924d0f0a450c0eb8ecb09da04c20ebc7150e1e06fc2e68233075640fc7244141865606740a08ecb03de07920cec3650f520db20a0cecf09e204c601a805102ba38ac1de83352369047e028815d0e261c4426385090a163a7c01a81311d5e0db4291811f249e0904365841d033904c674f805102ba1c5438987110f5210bc1b286cb0482047c92781410a3a))) (q (q (ReplayFast.packedGroup 6 0x1c00285a7000245a40368e89045a3b0436d86d100b901b636c86e100bb3b0c2938eba808f0b9c93c403f831e05f201dc627248e47843294007806200ec00380050a160c8c000871508fa0b3c239846b01fe38147588e131d1e012c03686311d96077c0d8403b800e00142d38001069e06747028e131c5a00c4747803b1db2146c12281651d9614ac73c403b8a4a0e62018c005031e00c40be401f9a92354c653934514c1001e00380050b4e142c02b87150e2603fc0c7801f0a4a37d470b83b90c0a0d5200fc005003e00b61cc819c803f00140c7817d0002001c8b4850b06461c5423e82cf08e611ac07f806d0c62380c0188df51c22381c8b883b90ca2059c5804007800a00048ab81ed000200148b4820d0b4e06740c7817d0062001c302802d073214bc00f402d8a4a149c2958ee51d22017473d4007800a063c0be80310002067401685a70a160c8c07f803b0ab6001a01dc71508fa0b3c239846b073201b431882591da100b6016819d000900b62398005064603fc285846b0e2a11f4167853b073218c4304858b000245a43878711079e05f401891710eb24d2c0164031800a142c023800108d611e4753402d95fe0ee471a401f8c12181476640078e221c3c3ac8e35077235e2002c01f000a012c1cd9152800b00b400f804b000a075c07f80071d3e0ecc01883250e2a1c4c388852f09be44c430c8ed4806338f473b82cd058a3b340ee81cd17ed001e0168031000a001c737816906c6007c02581d700ae000401f4007800a00b4304803103ae015c1d9806f228621ac720803b02e239b40038e7d024e144408f8e7a8077015c018802d000a1824037914310d639041d981d700022bfc45b8511096500b6002802d07223a841da8e2c805b007c025839b003e012c01881d700ae000457281231d9605a48a98e78803f075c01d801f02463ac200fc03b1d36007c75784e7000a00c41ca831b03ae015c00087150e1e1c441d9806f1a8a26045728813228605c40b4886b1d0e39c400383331d6a3acc2bc851126f61c9a00fc03100763a6c01a800503ae015c38a871301fe13fc0988eb109da0ecc8da881710ee007c0d5802d1d66149426f8393130500b63029228803f00ec74d800502623ac41d98031006a015c27691b5102617f427f831b00021c5438980ff052a45f400f84df0a4e14ac0168eb71ce23ad40f5822d1d0d04c601d804b03ae103c30d8eb8806300c401d804b1c1500c601d8e0b03ae00c40918e12824f147c36d914310d640ea08fce7d08d611e420883fd0866360a018c031064a001402b80010e2a1c4c07f8e111c2e382429784df0a12386436d811f207621ac8a1851e823f384428b8e0300ca226201fc39b15c900c600280571c2238246fa88a5102e20ac3028130805b143c29285270a563acc75b8e710af2189c07c885a800f0004389870f066900160eb800502463af2002ce9d00763ab40258ebb09ce015c0a28ec10db6001475f822b0e4d00160a18e8900763ab40258ebb028a3b0436d8e9d09ce015c38a87110a5e0db400286010bee076c7148e73006200b2002c03f01fe1c4c38a803b1d5a0c9429784df024e012c75d81431d120db40a28ec10db63a7402b80010aaa21ac4378277000e145c2898e731d860014729811f1c19001e7608e9d22863aec273831b08d61c3c23c8411245a0ff4003833116222b3c2c893de828700ec756804b1d76051476086db007e06ac74e805700021c140f28e732516019412082651d86050c44c8ebe8287144c31384e7063615e430187270cf621ac434873b0e721f2c8a192870d42050c2d180fb000e03f434f83b107761c6c0ad833683cb00ec756804b1d76051476086db1d3a012c75d84e700ae0794115c86b22860e2a0f2c4290949051601d8ead00963aec1928e9d00021c5423e8713059e11cc235870f01fe142412d806d0c62137c723850f05923b0c7398e8902ce1b5c0a2403f9d3a00ec756804b1d76139c0eb805700021c3c07f8e2904563af41de802d228621ac01f8ec10a12108c0368b03157639cc2cd8e411c1900fe31b81e51d120db401f422b8e2a1c3c8c141e58db63a741de81e50c6e3a74235870f08f210441fe8d8483cb3a74273802d228621ac3938ebf077a18dc23584791d9207943768ec30822144c1fe854b0b362e020f2cb850b3618646ca403f9d823a74235870f08f210441fe8af9157e1684588403b807638a40eb803f03ca00ec1b58ebb09723b04091842d1d7a139c28a831d00ae000438a8711005a450c4358403075e08ac74481670dba39cc39383331d7d100e273802d228621ac8b383bd1d8211ac38784791c8e10642018b81133a36142c988270b3618e42a5442d8356079401d836b1d76139c02b8ebd085a3afc2bc86031c520ef489f802c885b00ec1b58ebb007e1c54388842c8973139c02b87150e22048c75e8e29077a00b440b8877084606ac0a18ebf085b0ccc739842982d23832211c001245e3a241b6c1711c190dae01d81d709fe10b427f803b03ca0d3c02b87150e2603fc75e836b09be149c2958ec30c2a38a4276802d102646cc923436b80763af40f281d71c520ef44cd403b8e2a1c4401d836b0a4a185c2fa436b83ca0db41d983b503ae048c716433383b614c42ff403b83ae0ccc01d81231db100ee0f283b300760d3c0eb805706d6) (ReplayFast.packedGroup 6 0x1d3447140b5899a137433f82d902021f3c05a89d112a24a8c88e88070876275c3e5831304f609f420d8964816b02d44a2419b85b20bdc09cc18b062902d6014801d016a03fc8978139038a257c14f819b0da6085c10d8fc4838b44bc47182f70e0e122416c810101fe09f49c681f50eb2011ca2f8805100e02e488e88ab21ea444405081c5202504e6897813903361eec3dc88e325aa43ca0cdd12f05b2066c3ea923711c51f56897870705b22014403911d115643d4905873b1c66028404e8215038b43e446580f511c60bdc251875901e601c402d81c500ea06bc9d6419b820203fc80093a720c504e689788cb0e0e122416c810101ea03fc13d86f7054a0a7c47b895f05e64e340fa804726d2517c4028807101601c4275863f223a22ac3e981af00ee15ec87a9111006e027409c87f11bb605cc804804f0a26412a09cc1350272066a3e7c9df129a1f3689789ca8f970bdc47447c9891e18523e2c9e9129e44bc4e747b79382182624a82d9062a182495247af85b24b723d3c2b3066d1e6ea1a88448c1318dc403860904751e4e17b80b70eb11de616d92ab0e3d1dd640380788eb3128c976474d890e08b616d828b045a20423a5d2dd01e11cee243932c8e73126ca37472785ee0bcc46c471b890e4a9238cc80526ed1c5632a83bc8e270f6c4d8470585ca166c1ed8bbe8dcf239c32188d68dc31d0430284ae8da74bac85c90530136085a26dc4db09aa1cc436987468dbb3f341fe8fc88daf09f415446d5a4c2255a369c30b0bf11b3e7f68fc28837033c20d46cb894e0404082869b01e24c1c49a46c98cca4402362c4ab27e51b0e25382b28d831d848a246a9894612a46db46a3a0ba0aa2350c6a90d4613d4a35468f84fa5042342c5a90d0a0ea42328471228a0aec2c44685856e0b048a284690b1119ee28d917e8cef1ae42ff465184fa5012327c6732309049e1a48122807713ac01d4123824e01bc0918f548c8b05043c4931e8c63080414c82388c5f0bd4a1241a5834a4832312c48505ee16842f2461b8d721ad41f145e585b64b0a098c1310bc9185616c93250779183688e88ab2775182604d8f428c0743e487942cf859e0efa2ffc4ab0e8d17de88e88ab269a445c38f45f592ba26944d588df284e2512236c72f08ca11b43989127078d17b6267829b04021344263851687a308ec8ab83d08a5b0bb49fd92a7228a16bc1f144df8a5a45142bf84de8a5f15fc29783e28bd318bc8bd867e8b8b0f343fc80028b4f39d4a3582b9056e463c3a485eb09e9169635691808b470b6c9394559915222c487c831701e615569a6888b241502b68bf82a68097012c0564551809650ea2a7c04b25811536025941a8a97012c9ce4549809618322a1c04b0c8914e602592b08a47012c9d7451f80963f9a165c04b0595146e02592ae878f012c1e342ad80960ab228bc04b2531145602585e88a13012c2f645058096454227ac04b23ed13b6025922089cf012c8f94439809610e2272c04b23bd138e02591cc89c3012c8d044df8096464a1f1c04b09bd00ae025802a86e312ac355874680b30dc41f1805889a7442413981528973128445488b10f6620e43a08607095d12ce0298377207112968dc831088fb174c9434479a7fa201a020c0411cb907660ec8be888e74b7c0744235858e0aec11a40738aea149c039857086cf0d9c001400b9aba355c21f8d66800f001c0058d4288d70eac1ea800b1a9910ce25182dd05ee4672216c299234510a614782a88847026c13d80da88330be49bb440f813632a2204c2f927cd100e3b09186877b0b6402b43bb89423e9a1dac30308110ece77f816102de41f21d8c17102da3cb21c8c2e307170c0c45d43799ee2058483b436d9f2e058c7d0436ba832439a1b4c2f726ed0d8e8ea91c886ab0bac856434f85c648aa19bc2f727cd0cd616d90e2866709f416a90fb0d350c9624483248593121c1644331a60a201a192c2d906a10c8e3a8918683cb0a7c0f242cf905e214a164c2db06a10b164fa885084ef0a14154425b85da16e4396425985da1f620efc1df211a3d22122c0f124ce4a8a116d10d246d08ae24d926a83d7199c175823883cb0804184936c83bf425c1bc83852115076e32081b083af07d4140868f04a906c616d8f18833b0b843ea8fba831f1264209415b85120aa20a2c3092679050e05b90f2828319b494e413191021e6c047412786ee0e341c190bc82470da41ba8f5880bb128c17e87b6809701741928323009601bc08fcf5506de3d5a037c37b06d23d7a025c05d0706012a036c0fb01fa1dba02ec98b064a0c8c1c9405785f20c4a025c325064600fe1c48377217500c6339920e805b0b942cd84870e41002e1ec8d3c800f0f541ed8d78800b001458d8de70a8e359a002c0051632150c57640058a8a15246b24001800a00041fc803e8003001c0188e89000a169c02b80011d76012c293852b0015000600380311d1200142d3805700023afc29785310a5a002e75686151dce3b0a000c007000200b412d8e4700ba00148b4820d00ae38147148ebd006e1c9c435886f112209dc053800b00d63832016c00700ba00142d3800122d2083402b8ec109ca01b475f802d0e4e0502016c007000a169c0009169041a017476084e50a7621ac44686530c4e3b0c299802c80db14bc298852d1d5a185401d8ec280bb)) (q (ReplayFast.packedGroup 6 0x13e0a1851f12de03d4310810101fe3cdc4d889c105460a7c05a804f0759147e0a1875d01ea050c31080ff02021f644b782a91382202c3e988071156447417b8f370c3207b428f912b01b24d3490587d10c6e10042fa890d12ba26ec0d981350db605d22fac0f503da079c440932f1251147e4d889bb088626aa26dc97b0b4225a226ac9df122616844cf414381ea050c43786171115050e08080ff0286404c7da82f181ea079c4364143820205140d98142828b03d40f6890c82873bec0b08f9881eb26d44b782f101ea03fc16c81450e2623cc26a931f02860a241548805100e43e488e84db136243d404d88df0f26036a26dc0ff263e050c14f80d70d8a2244373414585e203fc05a8899028a23944e589df05ee4a943048641054627720a2c0f505e202d407f814503c60a8443b87b6828b0b6408080ff11e6135415181451e6e0e3c39386f1114d135626a84cd0ade1d8c44542f181ea040407f851f11e60bc43a883b3071e221c37a82a3053e036426d846f08ca12ac20a85f48a3f041407f81e30e260b6443b89b11952147c04d82eb247d147e65489a5014a2512178c4d5099a0404081810501fe23cc2b783b31bf63cdc06b851f03e20bc43ac451f8e221354266810102061374082830b0a3e0774175874304f20a9a389c1e903c60b6443b89b1114a32a404d88df13320c9438993b1130d2266244848f139503d64b789c505b226c425082f901ea0c5440288071192237c87c87b3223a122465490f31cd23e9c44c80e885870b0c23a83a8916f0a2494948ad810a471494743859f3a42941dc90ae86c747241b190d9070a3dc2453c40f0475229624288a505b221dc45383d906a2509446848a7a84a2452452c8a512ed1b9e37388e4914b24241a7891e9133024c01b806491230a7c02788e913ae1a6c4b242f185e207c21c7c38f20ce264c811488b820203fc1d9488789aa057426680ff02020ecc2b78e65071e025a440c905284a248a43bc2f505ee2352439ca35131921c624885e490df040407f908720a205847c247c785ca21242d087c687670ecc77f901302d2411a436c1cd124921a63d990f9095221a4078437da11e42a41be90a290d743e43d9939710d33c54930486789361cd2432c8db22961d1a2c3c09300aa1d92032c05500ea401a000c065000100ce279803324aa08640b5858690c31a9c104827290af1264332875728d616cc2d4872f0df20ae42ab87e907c5009637e80250e05213627d84f907ed208e17c84a127d5207697e90f290334bf4994481789561aac3a8830b0e61205615181ea82ff12ac0bf47f184fa1852350c75525e60a7c35685e70bd6152c37e4685a5ba43ca2d3c7510d4219942d3446b85aa1fc2003c46b000d01be1c1806e82ff033c9f64001800205fa308c7530d0915de30885768d931264364403185d600c2409c49b28c910ae27d842a807b087401e42cb85820b2a0d0c5b1034120460008e5e8ff70b7496247f785ce4eea09dc0f902751fd638791188a2f0c1c28b45498a92461a3f8c27d0fe11fce0df94428fdf0b546ed47d984f650f23eac2a328190b3614f93dc82430a8409042cb859a0b2a3e7c4ab2312069430d47cd8956186c39847cb8ea239d23e2c75326151ef617b8ac48eb31c3c9d547338926517a376c2d9014a32a2373c9630d36275236ac27d25251b4e16c8ca88d971ccc39a86f10ec11a8e06c84128cff25344e589e313ba123c052828b0c291566142919925290bc615b810301fe07044b788df0b160bc44da89b10ab227042bdc4870bc915662e1841f1331148614f93b68a270b6424980e6883f0f64192441b8f7a439a1d6c1431271085e173805b85060c4a027c48905b21c9c383827b0626517c9b48047100a201c324863f223a22ac87a91110142027410a807100ee15ec15280d700b6013c1f6919f0c19016e13d810101ea03fc04b86ed1fde411c8098f2d00b60eb2027c27b020203fc02786f720aa3fbc10b9012809f1c9c08080ff009e1d647f18feb1e2605a4467404f820203d407f841b2012404478e8513084a013c466904a883703d407f805b042e411479583ad82d20e344619190842f016c07a8521049e231c82541c5853e106a0a1c0b507f225344a881c50d46085c427885121f2447445590f50e76026c31b81431296127c46280f511ae0bdc07990f300aa02ec2aa42178d460fe41d682170c6e156439d43ad8202026c87a829f0f56106c46b90f90f66252c17b90f30d96109418486d4842f1a8c383848905b2085c07487ab0f6a43e445981431c66252c24f84af088224fc94d88d7128243cc1d6841f0ff9085e35182d9042e1eac3da90f9116619fc0a1c3ed22021acc46b8465028610d210bc6a307f20b642ac82171c651566462810101ea22a487c829f0836235c4a582f7094603cc879805501761562351c48905b224d417992a5062a17946548637100e203404d911d115620e49058217842e19fe4a58489093e1104257893f266a4a6c4a0421789124eec24b894111ae0ee4a1941c5816a0fe44a68951129e071436f894d016a0fe44a881c50dce128c17b8489118a0b6407a875928be32a4351809300aa4d1a0e2c8c501ea4bac39d88a921f2235c17b84a301e643cc02a80930ab102d605a81c5129a253c2238948838b02d40e287cd13bd07163e2844713a2) (q (ReplayFast.packedGroup 6 0x45a401d9156808b108402f815f048e0464773889d104a20a41fc88350c5a1a740a385db209e15b486640438a563f5c7e681651e1900ee0de8f8e8067010407086f70a9a156c2ae85270a56143c3668033008601147e38fd91e0e017c0b08fc122d238142b6820d1faa0fe401d4045808a3f3c0b28f0e808b0114782805302d63efc3e18ee6808b017c2108627048e0112021c0330082038437886f70a9a149c29586cd01221b747e780431f91024602f809107fa034c7ec8f07248e48ec42a40d380be05947738f0e81233c240b28fd08067010407086f10dee15342ad86cd080200cc069815f02ca024410d8219082e315c11d8ce9025e0a0c29c421980821bc42ad855d0a4e171c79540d381c200cc02f86cd08021bdc29380d32466149429386f70a9a42cc2a585ec81a7017c200923304be4242019c0e10dee1b34019852b0a4e419421084010ee214ac287925b1e5d00ce07086cd080201042a6809104361bc437b855b0aba149c29580d3050614e4019812f8ab6157409781bd1f1e45a420b8c56825f15742ab84cf098e134414a83ad03e1034e069841719d1034e09780d30ad904be11d8c4681a7514c623823b0f1238148b940918802086c1494045a4a6491a021c4f105210106070831d0de21bdc2a6855b0a4e14ac2928529098e143c3668043025e093c019804120c63cbc80084210121010606982491e3a3cf410c84210c4e13cc020869f1e62225c022888d09ea194a127c5250a56149c2ad854d0dee1bc40708043049e04ba069c28301a610dc2108cea825f41848429083025e3cec0298ee707f20ff42b6906a80870384378854d0a4a143c366805f0086057c0b282c9048e12dc12785431f0112de02f85431e51093e2ae84c7049d0b262a6804302ca057c2ae85270a4a131c7958f83049f0b24964404381c21bc437b854d0aba149c29284c70a1e1b3425b92c900860b24859404381c2017c37886f70a4a143c36692470842209441488350c5a010c34f869d028e189c2ed90b080870384366850f0a4a149c2ae855b0a9a1bdc37884b70086017c12780d3016648cc7fa856d07fa3fca25bc05f063a17b492384211042209441a847d203e189c25b80d30aa117b67a88161204111f607c81611e9a3d3c31384f308fa1a622a8ce6102c23d441278f168123189c04880f709e620844129287106a46c227ac3f907fa49fc798424980a605ac919900f07f20ff4801804524fd00ce79f901120ca00cc844412fa0c23cec0b5900c8087010c09740e18dee13d407080d3049113d62a885290a9a1bdc070855d0a4a13d40b28161202e383c84c860521291546294852b0a9a1bdc070855d0a4a3d947a28f3302be3c847078f630c0a3d7a070c6f10dee15342ad855d0a4e14ac29486cd0aa24164799907120e63f2c0b580e1200a41a42e3c7890ada381476e45518de21bdc2a685270a4a14a436684f50aa2057c0b28f671ed23c2c79080e10a963d522a8c5290a4a156c2a686f709ea1bc47a2909d1fa6058420090170a96105c6a3454b8aba0b248ab43ad84020eb227ad09b02ca3d92164c55b0aae0784164875103b10f7615f9128849314a4293852b20e641647f88275049214e2164c55b059215441ee84f505f20c5440287b30a96352c2d3c80d107220143d982f90942121c370857a8a972fcc1dd8d6889eb0b6c6a843dd859215442ad8557099e131c0f0911b0b8e354417c831510161df440388ab03c2156c8718b6f0ab6149c287853b0b3600b438e80110c16183c1ee86270ba620c44c289890a96216c18384f50c9231522a8c55b19cd0b262ad8ce70aa2156c6a8855b14c20b246a545518ab6339c2ad8d510ab6354c2ad8d4b0a4e14942ad85570a52001c53082f725fa15ec879858b016e10dc7be8d490e9e030418485388a9f220c44287b311564d922a6c55d0ab62b9a2a5c5390ab6157429385250a522984573926f100a43e434d8d49086e099c05b93971aa515262cc88708a8710848ee92468a73156c653452f8a021604027401d803a215a296c01d0b4d148e00e87cc8a3f0074350451b803a1f3a28bc01d0cf5145600e852e8a13007430d44df803a137a282c01d0a5913d600e85ec8097007402544ed803a1542273c01d0a99138600e854a811b007404644dd803a152226dc01d0a85135600e8538899b00742914439803a146a1f1c01d0fe90f1e00e83c6875b007428b42f1803a14520a2c01d0a11050e00e8504820b007427a4103803a13b2080c01d09cd03fe00e843881eb007442e40b5803a1382027c01d07c500ae00e802a80530c2c1848154804f02cc011d2b308ee453a00ec0f503de23cc07a801d0c3e1874445401d803a03d40808023004e18848404023803a03d401186170052058478182f11ef100a608080ff20163ec41789048804f0074011c10101fe4704011907902c23dca011c16f02c63ce200ec143009e1c3c07a81e702020074081802301fe009c31087570ea637ec3ec8f3700520bac14c830d0a9d00a607a80d912de02d406b81ef020204141538029056e09e434182a90cfe20143d9944d138900a607a84cd003a008c01484dd004e25bc05a867d0cfe4dd443940b5828a26ec1548807223a26c42258987251e4ec44cc404f81ea162c0f688df009e3df426a80b513822664312890c816b03d40f684db1211) (ReplayFast.packedGroup 6 0x190c02a912125d622c404980a1062e03149058fad0f49045e04290c8801b125c1a28fe4801323844d984a309120c8418f8009022e1c1c17384630fc61ed445887d110ea269a004c0090e0e045a004c009063e0c844d9848909461f8c4588119001a18dc3e889c2823326cc2518489063e0c8423187b50012026c2108fab0166254a006c009001a0b64173897c801b003418f83211366122425187e31162162c71981178012270a006c9b30912128c18f832128a61f8c458800922e61bdc4d9848909460c7c19084630f6a03a408c8851095e0ee44b5831f064226cc24484a308c61e049394009848e0cdc1f68499001200342558013242e045c397865d052217fc33b82808523137c28a8430822f12ac15b82bd07524844291401389560fb424c870f07ee451433782b7057a148c2c283a8801b0cdc00488470932091c4d984a30812256400689eb08962654009809b25ca268408b914512fe0bb414585811235045e20489b30b160a4416789e680271024423895905be26cc2448321063e039c3d5911d0ffa201c15893d512fd00362048337108e256416f824713661b244bf809b05ee32a2004c2d312e20bdc1238337084626cc258844b001243e440293d500f205fc00640099366128c24484b1001212bc3a9824709561d4417b833707da1264190831f21e602dc91286830e861af4009820d05164f54a2f8807101244743bd80e70136105431b87250dc6036c153815d075a1f5c0c381171ccd0eb630389b6822f385408b8ed680270fb424c89b30912003413b8807223a039c04d84150ce6251a006c4990c9e24da004c2f7066e0fe4123841d13661224009800d0012213c428885921f244743c090f301ce4f5403c83ad014d12c63a889bc85970b2c0ee442385b20b7c24c864f12750cde19b84b509620b6421144b5866e0bdc21144b1866e108c4d984a309621eac88e90f9100e03c418980b7096912c64d984a309120cdc21180e7013612c497680b701b61c4c20487510546274c9518958896309ec96a84b0896b108c13d89b3081e036a258c337084626cc87990f9100a49ca211c409136612c42a143379366128c2448423063e0c842318781066e25c2211cec7048e1c9c20489c70d9a107420484c3001a002425d86ab1de21a6444f878b1c3e0e2403542d38812271a123c2470a9a26ca155c6670ee1091e12387591379091e4d984a308121224190831f0556118c3df87810f6a0b4c4bf824706370b6417b831321ea02dc21142d38cca12644d984890ea21f2c97482b705a6039c04d8417082a140c2378731075215fc1e342ab8eb226cc4d6844105560ac433289b30946102425a897f132a0c6c3ab89e70c9a2684207929a8c9b10244d982cf0b3a162c48d82ed232d0c6e204897f0562199418d8e75108e3aa4a0a82ed12b20cec481891b116e268225ac66507f21c5c261800d001212d43a88eed0c9a224c3c5879380d6387a3b8c2eb0c611d664d9844313591c9e4d98713937a111c4d346f79c66270a204c97113660c8418f9203100e1022148c9b309120c6c18f858b0b720a42373c499016a0fda156c2ad04e91b8635690d708de1b748fc86810bd6179c082932b009d1b7610492688db7196c92c86670546041435786fc8dab1c3c935925905d6199c23384650b6616a423683c7057e18d43a385eb02090a4648d808505224a3a285c2a302824c7c336850b0dfa4dac38183c70c8a15a42f381a122ad0a4614887b08da300742d985a90d4b1abc352804e8d43026c364442186420c7c210469f85e61b5234ece6304f219fe10484d48cf7151408481748c5b126439783f7057216f42d684390a2e1fa426a462785b24bba312c3090d6e1d3a2c0c493010a0bdca2f43e387e64b32140c71107520b0c15b83e3090216048a2425183ea0a0412846118bce184230dc5bf0e6917d605a937e8bdb1b4438f45c79e6e07b48ab4551867602422a6c9ad0876269a2a5c74309bd150e4bc844712e50b3e18d831f090a0f6416792948a730ceca3c83ca89eb1ee434d44f38bd619da278c7530f3d12dea07884889631d444bf44a58bd60dc223ec3a3009d10869a68495206d0ffe0a1802b068a104a1fec6730ed10f0e21292608693005c1a441b18c860a2c24881b0875b409c062431da2420a2ca1a418d831a0e6a164c58b0c450a4e100829921d5038619d80e10c6e51e48d24291905e0f0a13fc6370e42162c95e425fa1e202d2127c78106d1092616d9236848f4e5c07882f712fd086e2cc85e48433166471941bd85d6199c98a41af86160ae415d82790e8607720afc2f90e12064c16b84a4825f42ac7bb816520f9046618f83210fad038624b92eb01363f92069c4970cca51e4208936707de16b402740918ace0e6a02fd3a1191637343258dea80a70be416d848706261b6436f84b12899011625084a31531010e15781af08e5010617a919c80770b5ca2440338082038418e86f10dee15342ad85270a56149428786cd0066010c01d9063216e017c21092471042209441a804508fa407a022c05f24660fe41ff856d211d00ee01986f10a9a149c295803b211205947c3403b8a9a1bdc37880410066010c070855b0a56149428786cd008a00ec807816b1e7900ee21080430ab614ac366803b04fe0a4c1fc83ff0ada41b201dc55d0a56143c29c889d20da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4a4bdc0930aa9190e321828b274525e63a986110e5e25ae263896a91ff1adc21c810511fd25ae2f585168e4712843d5911d0f6a1ecc42888b321ce4ed4257425b85361c8a12cc61104b2096c95387b708ca25aa4bbc2e70b42064c0dc476585d6199c92c829b040216cc2d492cb028a1d922f6c5ed25d125ce08492f892e3499c4c8496f852e4cc21e0c3d907820b124b5c6570e8e17ac027496996d612fc5b3459da51e2ce21e0c59d078106ee0dd823488db0ba438887510cce496495385af08d925961ec8da89297068c4a5496396b2240c5e8495f941a240c512464d83fe19324aec757108d256604d82aa8bdb00742d985a9028915a6380827304e215a42ab92e280870be438c82db26020c840218e3280a70b6c17c8053075a201c3d988ab0bda513218cc31900f1255e6be8edf16fd254e1ed8ce48233448445490f9272e046473449518932485c009494f8b3a253a3fec277169d0f9e1f387fc929f0b5ca1282af03712536050809d00c9252e18391ce92931c4c3c149478ea623424a2ca8b257627fa206c40d152925061ec8a86927f0bec09a941e83734a3c04281b8882702dca3a43afa2ae0ebc209493b87aa354249cc4a1151924de5578849140d14c629892e291c316642ce8a0a9197128c16243f387da0fca313c2fd0c4d14e624b853884c7098c99947d78ea623823dbc7510fad1b8605887b68db71d5c36d450b8eaa142a36ec2f711951b563a886d4894b1d5425246a78d4e1b7206ec7530dc1000606e80008bd3141c2f4460d85ce1832236c75108d924d617b92ec83170b9c0c5421785e6085a494c2f505f20bdc512492585ea0bdc50f431986321032491c7530c220bac397810108ce1cb42d981050a124b3248fccf707aa339a48dd28f16bd1cbe17581010e5d24561ec8d0c922734341ec8cf6921b020c0498064920b0bd4482457b8b3215ea3d0c7a1002924263a88370920b16842bd490385ea4dda480c3b51a2523fe17586710e591b46368946a896f0b6c25b48fd8bb63432335c65b0cd6013a47dc2df18a123e617384be91ef1484999486589561e7c432426389d20d74131843691b3121446c48f587b60ed2479c4970686104a476c8ed0add23c61d88f7691df31dc6cf912f1b7523960a888e4831f0fb40c748ed86ae149c21b4099858e026427248e9888e367a473c4ab2255239635f8274833f067c03d406786b2019a3b5c0030ed63d1c0b0905a8ed705ac79a412f825e1dac7a9816920cd046e08d87b891c71e64375852b22aa10da470c6110a12013c2f585fe87030e341c08f5691bf34cc2238d1891af0b9c46b48d987b20ed246bc11b1171235667384451a0d193e24c864e91a312ac8bc48cf81664e1a466c5330a4e0e62207c2d9081d22ee3a188ba88630fb421880632449232e17c82f3149123265408a8b24322a22463c32b0799231624d84ec9187190495248bb83421422453c09b270d229626a851a913f1bb46b9489da6fe4d3c9c3489989561d4486b48979512112c53046e987da12ac35586c50eaa1ba42ff4893a546312a42bc4350dd310c406686e88d5f1abc42b45bf87662b7a1f9c2ed08ce0fcc39785bf228916e62dc946a91230f54447c4af0c67214442c87810c65186e17686630c35223617b946291170a143bc4887894650ba442ca891107111c540488197c2111c5ec4877894629c2439c3d906a121c69409153038921be17c884f25fe2162436c6ff0dfa159c3af485d88ce467a2e0c589009d16c62e085b1009d2106420802a8ed71dac097485b8cce1da217fc2f906060bfa2adc55b0ac6013a42bc3ed09c21a9442ac34328fd21062728f22906b0fcc31a4829819e10b2413c447180d1fa606687e8904b343c33ec4471a0d16fe2df867c904335ec40fc4471ae51ffe528844714b1120e241848514e51fd61f6849715d51fa6064802a8fc70bb473a47d7a54e0f1a239c2d908e518ee1e3946c8c571f6c16a82f503264ef49fe41118222044c3b843eb813e1c74262863b07d61a1c31545058ea214123e7c0c50f9b08fc00a46c78b7e16bc0274597894212e229fc53f0b2e183a32ac65504ed18ce16d87bb246d09ae13586330d8d1f0e16f80e88f7f162c95047b7868a105a3bfc75526d51dde42086de8ee704ec12947718b4e1b7a3b6c4a315051dae0b893908ecb15a437d4759891a5002329c653111e19322c3c2f905ee2a8a004c0090b0d019600480648aab00242aa463d801218f20eac00903a904ee004813a8e4f00243b640158012005238ec0090eed1c4e00487648def00243ff46df8012209a34cc009250d131600484c48c9b002440f46498012216a2d3c0090ee51616004876a8b030bdc17a8a1a8a9f22ac38387fb0e390b262e882c884ff09fc38f454d908a443494245438b1622b226fc45f00e24adc11044c385464bd225dc80704ed12e617c877f1f4d12d62d3916c8963153c25c860a88470b9ca244421900e168a204c05501120cde88e88ab066d0eb640288a906260d6e36f873a866f00241738495269a03a48718093006e46ba190c3050e1243e43d9937d00e10c7e34192ac8293080414b814885a70024254830505aa0c5440287b30e821cfc28c871b0af6169c31f864906b50b3e2d39370858b0b1494a42b189260c14399928328810a06160835e848f0adc1af41198012) (ReplayFast.packedGroup 6 0x3640c187e706120824139941703e60b1c7918143055a1a069908c7e855b088c10f81091636191c586420989361aec2a58773034a1cd407a83cc829b004c24d82f7100a43e416c809b100e447499180f1016e03640c187e718ea36cc145814c83070c243a886ad262a218434082ad22890536184809b0026060c139827503e60824111863710ce16b42de804f029a07c20c1c3090136126c3b987350c6e088c0f9826f0bc607c40c183cd073245aa3b9c5ad0b7a10e23b8c6a905ae12e46db47658b7a2312399c193120649ec9cd46df87e61a1e0f680128c7b1944660462999b619446e845df82e62c7a1f9c01303ce004c1f985df18622cd417c942481d720144038071223a1f6c0f980ea8bbf18bc5c745238eae1d921f9c3f3171d134630887530a450fce1f992b509a1148e4a487d70a46142432e90fc89a3134436a929303de4b82268c4d125250fce30887530f3e03744b581050a260fcc2d3cc21185a152621f8c168a272eb45d2843f17350fce1f980dd09e5041630887530dce02d42d989ad020913ce63a82f527964a4a249c753092513460f78fb6892713cc49143f38c221d4c4bc91f90d7623fa009c0131aed08860ea84c50c7a07e4110421b850a0bdc23c81f5013a075438587730d1a1312009c0131a1507fe1448c748027004c17c851303fe2aa42a48aa483ff004c28981ff03c2134424982f907e507fe00984a90a261a1c0f4821b13b207fa10dc2f909260b6425c821a8a830b644cd4473892611ca289cd0b00261ccc2a0851305f250940f08baa8a272a140e181e10a2512ee16c82f90e120ef4403806d0975144e4a782d905f22b0448883150976201c1478289050644745d68b4516a6256428945418ee2276455281ff9856043c58c417385b22622087c2d909520be4384831527722014403880b1302144c87c87b30fa601fc041939701e6439c930809300aa00242ef85dd039207342d380150f061dbc19086290dbe07fc087828902ea05cc2a0806a8ee32a1417c84a905b20c5425c8805100e24b487c911d272e03cc4c0890d0a251cce0f18732897712a416c849305f20ef4a2f89350c2a2014041809321f2019407940fd85b203ec07e89db12c21dbc25d4733802607a43434281858e0a02353c2d909711a1e34386a7133a2eaa353c2d9097212a41a78a048d0f267459a43d385be0f4c323939e8cef10fc690460b8ea21a9a2ffc9f3050629022c7cfaf05162c6a2bec1931329145621b885d0a2a4512298c30922de4824298874e8a0b0a2c45040698b0a01a2273c0a9015e00aa125d0f90495004e68580131b622a1417b84e68437086c61744e78926086c6da44d197564aec6f443f39b6a0a4676f8b8e8027342c6db8db100262a1201ec75124b2199c15185af0f6e1bf2009c77100261d443f182f7007a0a448dd86ab057e0b646608d9d07e64474403830f04f609f437e866718e90fce28992a30136205463a42918ea21f8c6d38cc11b3a1a6ca1387b918ea447423682a30a260afc04d81ea807b1d4486b86ad0d020a7c23285050a4a1c02009c77103c215f417b8771007a36cc3e08c0b198209dc142880b0e661df4009935503d22c1c4328545026a182c83e90670ba23bbc2ff401389560bb41f98c750b1e126400984e7129213441488676807b1e7c01e457d8ee207843b886870f8212ac17b82ed181636cc6608277050a2014403880b10121ccc0cc911d0fa61df43bd808300fe144c04d857d18ea193c0f48d9d160e151409a860b26ae05d42e88683020e1d3c15f82c1262208f22bec9af0afa25423e0cdb31b4e26c466046878ee200f40bf82930d0e1b1a01ec2f705b2302c6d989af1b4e129c18a8805100e202c40490f9223a1f4c3be877b01e603c44c085130112020c00487c1007a0a3c4a8c1e9160d00f60d581e9160e151430589a1039a00f40ba47718ee236c24a4c3ed12a11fbe26a91768ee3253c5c746a7a1ae1ab4340829f08de11942f985f10d4e013c331940707ed1cf614591048e57125476f458fa57208349e8858f0e5609dc12887330d8e20144038a911392020c03f8199223a144c2be81e916191cae16c89a5240a144a2c7c2d91796163c66444e785da004c2d784e68afb1b5c40587d304fa151409a857d02e91b1e6168a1d182e2ef414592a3223e50b2343c8e70ba20a4c0bf82d905ea0c54403880b223a1df44c08513134a07a43058ad125462c32305c5450c15163e39e92a288cf119c2d786c70e561edc31a457d813a1fbc235810f017a1a1c3468770873f02f44a4924483330e7c2ea858f033215f24d9c08516c926c61428626862748dc18982f5143926b621c90ec9357372c64449a7851e2b424d2cc8b014a37324d0c4250dc51e863d080a6933f03ec07e8070933b26745ee894f185526761a7862f1a55266e147910293330a3c18849958f8e4394454436b8bb60daa4c9c75521ad03ae9a480ea87cf12a438483e7252d016e17a805a8bef0b9c2fb4991851e124c17c8733010601fc1de8615100a43e43d9897fa68625fa4c6c28f2861262e1459292838f071c4024989a5460a249024987810a4d84947447985ea09f40fa84791145057e13e81f502bd260e9e993d69303124ca20497fa72e39a4930809301161a2c3e7460b8c160ee489146558d1619521c1d0c107063db24bec39b0a52)) (q (ReplayFast.packedGroup 6 0x1cc215cc8a3100e447407742979a5a19dc68b42799b1e360421f8d88849b32841f98cb6849734c41f98d92838f0b740e388a2848b30b41288c16820b1d4c308896b020908e65a28b3515822e6c17a8172844b2b440fa8ad881872d944d980c2843f0b8c8a4421b83ba36da104d3591815044e1f681130956146c45286b50cba02a20fec647014a4a8c3d6822483bb176c60540699a1636c40348b8e835f04244f941ad85d651cc36041518622228417c8c3082971a0c41441018ea24f0c3e5866525d20ae415b918f0b5a0f1c02787490a4a1be2034ca8500d21aa417b815126ee201c88e88050f6643e40a5810103860b6407980f1035a1c2439f806d0d06193c4148d9d1982123c05c80e702f603a20d6c2f700d205449bb880521f203cc0788807223a052c08081c305b227843278dd1091e039c0748183812605ee051806482a301a4354814b02020bdc00982d903064ddc402880721f21ecc88e80f10e821cfc05b85d10d0631d4077843702a233040fa827d0d1605ec3508db282a3069473181510bea454a0c1c0691b6d052e080806905ee004c24d818302964ddc40290f90f6603c405b81ad0e7e1a0c2168da7268a33020d6cddd0d36336c1838299040210b40f19331273205443339240830712a49e4414b820201a40098c7505ee126c6db93771b4e2014403833328ce43e43d9911d198236cc07887410e7e03bc18381e3053e199405b85d10d060d7c4348861034a1bfc15c81510d96156c93b410180d21dc460540e5a23a4b5c072845b0c5502a69bf885680d302a400980690202048609085ad0b7a2294284865f07c5048624d944f224a231433885f30a35040616c8101102e0bdc9e8830f100a201c87c911d01de12ac1f6814b0136039c22c80f1016e04820a5c3ed09361054479865d1149048691286b5114a044e33788548203126c47386bd0be217cc0898201020213b441a85bd1149044e17b9377100e44740bf80ee8217027c3e740ef98ea4a8c6ce406981520bdc009849b05b2052c034875124d631d48dd8209056e0c3c3e580b5900e4f8c6ce406985ee01a49bb8805198202d46054069822636cc97382f726ee201c404877b10161f4c4028cc11816193c6ce848f223a039c04f80a301361f7c87c84db135e022c38e818301e2117c07781f303fa01a45838545127e04d42ea85d902ea042c262406985d6126c0ae82a1024201a411c8f171ea61c9421387e88307123c88e80e701461f7c4d78183160e151449f813526ae17542ec8175049a042c1f54183816e026c911411385ee0824187880521f2044c079845f18ea330423c8c0a82270bdc104830f100e1f9c88e88050fda126c6d989af18ea136c9518cc11b3a07d41f6817b0136028420a86372706302c089808b08f21c3410d417b8fce447407380e5043e088c22d81b3035a1fea0a5c0a911320a4c17b9377100a1f7c47385d10d7a05fc06786c703260744099853504e902a605482f702964dda05ac193049502a6054801305b202d40bd827b05ee036c05b9377100a43e433d417b85d60bdc187880521f205ec31d80f1016e18c42168671093905ee40290f905ee0a640bd80b70cf505ee10082eb061205ec0969331002e134a0bdc2eb061225bc14b817b222502d60098183029a02d40f182ac816b18ec17b82d9061e0acc17b818305b20c3c404877b10161f4c403911d048a31d405b8013016a152c6d340b58576078c15c814d06122c6c95181091b9a09b40ba8133035e09e40ee862d0d7617c405a454b857202dc00983090936152c2a28109134205d431b8133035e09e43b983f68a97078c583424598ea02dc17b82d9061e20243bd880b0fa6201c88e80130306152c1228da68a97078c0a6830916364a8c0848dcd102609b40ba81330d3a127624d854b034a10e2122c0b703c60c2421f8245160e151408489a102ea18dc09988671cc609e42de867e84db14ec1368004848b126c35d854b0ee6069439a8637016a26842a28b0c83070bdc009858f04f6060c05b86810ea21ab486b8c75278e12741228d9c8d0302dc6d982f705164ddc3618c84830709ec184849b0d021ab40c14681a79631d20c1d3bf030519ee078863b894e369a2c7c2f705b20c3c40290f90152369c25380f125aa14d614e81f089b702246054329842a4ff20a6c30b0ea24f0c19484db0572053426a81a5009d05363a88657231d02a605482d9029a004a194c4cf0be618ea137d4211885053604d82f709360534104926b016609bc247942301cd09be6e68cc913623712104d40318e9053617b830f0297201487c8da70d363302054c2f726ee052c05482eb03c6182c156814b05b2026c00980a905d6201c88e880521f20bdc99180f10576182c05b880b0fa60ae406c81e301360b648f5907f02660534340820925463732104d2a30cf62c320a5c0a905760ae400982f726ee0bdc6d384a7100a43e407880b70612036413782730d5a36cc21f8d9d029a052c0f8414d9e46050a054c2f726ee004c04d82f705b2201440390f9223a4c8c07880b7029a0c2424d80b301520a6499892090a6a1adc2a587730652451427687450746218a0a6c2f7100a43e416c809b100e447499180f1016e004c24d80d9030605340f18209055b163c4d38c8a8413201487c82f705b2026c403911d264603c405b81e30936) (ReplayFast.packedGroup 6 0x160c2e681a90a0600841cd914d0246002a077c1e903de172a061c6870185016680d8059202d030e03485cb03de437430f861d03ce184c0ac80c301de147c1b88fb702aa1c043418f3713e62b641128255162503be03485cb03de437430f861d03ce184c0ac858b01d603bc16180fc818701a42e581e70c2607bc0ac80c325e63edc0aa81490a02135c2e6414980d2172c0f790dd0c3e18749b583471e6e2c745688b0d15da192c1be40c380d2172c0f7861f0b9e052418480c2829301a42c585cb03de079c075861f0c260b0c30e80fd8e9243743888f3726764424134802105de4c4c16840ef80523cda075cb1d15c22b445648b1b05ea443a061cfb700be42e205acb1d15822b4457e83e9161901a603481ed016a030c00980ef00d20bb42e1919710b6052403487690c6e0bb42e181e1079a03f48b484a9038236c46608209032203aa0a4c0ef00d21da48c386e50de60bb42e1919710b601a417685c303c21cdc1e6916903820b1c1608273016e03f445a828104361eac4d540fd94aa27cc5178a9105f205ca077c1e900d103ae17f81dd0e8222e445e911d0fc203ac0e882b9177903ae68b92a31899030e05a873700d2100c00940b59a1602d403482ed018603ac42d85c30ed2461c8cb86370ea2374431e8c8e81d701a4009875704b203aa061c0b500d20bb407e80c3150a36cc03481e1181601a48c3876105da170c0f0876901de4e5433881e925c23304313942d1b4e202c6d88d9d04122c1c1fa88bb0fa615140ba8449020e352c0e0930909ca0cf41e640ef85b201a48c3876105da170c3b48637257205249e884ab198250b4402880718ea43e488e87e703ea137c07880ef016e06e626e922481fb004c0f68068816b02d403480fd230e1d446db40fd80260374075c6df1b2502d66d9806905da1b3407580fd0ed2461c06180690ec20784473829302fe02d207ec0130dbe13c46c940eb8d9a01a417680eb01862a1403481e10ed218dc0dc8c2101fa00c42a440fd984218ec36682d9177a1b1c145831301fa24d20dcc0690ed218dc0a480311b4e10fc6ce41498c761b3416c8da718ea0a2c21f8505126a367407ec8090ef626840f4826c81d7004c36f8d93020a09e205ad1f1044e17e2034cb8f1a160524542841d03fa01a405a81b9093616dca39939501d603f46e68655199103f60fe824b0e120be405a81b9093601a42db947301fa088c1228c2c8497079c034424580d202d40dc81fd0e120be424d85b728e603f4111865503ce2f2a111c2e30326240c4028321021503ae03480b5037216dc9ca8d9d00d202d40dc8299019e0914120841d03fa0bac247822301d6092a122c2eb26ea197c33885b705e223940d288c484470be4171892d062a042e24782e3100a201c87c911d1cd24e5ca2080e700aa020403e810a829307f417c8069016a06e424d85b728e64e541118149199e4de49304149816a0a640a44223954e0914548414983fa0be403480b50372126c2db9473272a088c6e68dc50d1221ec38a88c1051e1e0458689030292305a111c069016a06e4111824b893616dca398db28447123c0fe8069016a0bac075843f03ce3082075c2f905c61c240c989032772201440380eb01ce43e43d9806d010201f44bf41fd816a01a40dc82eb01871f146db40b580d202d40618b6503fa51c40f381ef047107f60618b6507e62e0a061cc75016a088c034801d0d0651ac2c594710a5a092c3ab85ed0da20ef452a8cfd194207f40fa83050e120b740c980c2877b0fcc53b8d890d1e32da15ccbcb0ca2305a111c069044607bc6858b0705f205cc6ce422380d202d43ab81b9093616dc1fb8637044609343148d30849b126c3ab85b707ee195c98582b7278618441e3935d009d088e03480b501ba07bc6e88d311556177a0dccd0b07e635da05acb8f18ea342c03481e700d202d4111824d038e06e466b8c2d02be37b20e3c5b70ea618443e286e7056e17ac3a485270c4506e611193d11b6e06e46db82231796260c50e41b98e124ae416e8311100e01b440290f92206071c9fe8a4103ee06e2126c069049a0fcc6c78a771306075c12584d11b110a5e3fc83cc82f30e240bc4223844601a4128c1e71815088e6d993c5016a088c6854207840e02ac43f422380d204146db870926be064c12082dd2206228c402880721f201c403681f7150a06e616e8e6901ca4e5c045808901021f3a07ac2e3037102d663a82dd016a4f4407a82511a5a345c6988a551942191c05281f50d16088c9b987e484a303d405a93d104a237346f689a50f91094614b825127ae260c40393e31991094666d82511ba103d60348753057203d46968d1717ba234433b40f5857202d407a4245887e2a6a07ac06901ea251c1228bca81eb01a43088753077a16dc39c87c523e20adc07a43bd87e609e215cc2dd016a4f440348193057234b468b8a551942191c24780a505fa07d411183d30fca1fac4d98071100633f423084050b6e231a15cd3d105710a5e5208251152102d663a829700d20f8c05a81fd83ce2f7205ac0b503ce30b205ac1fd051602d41de41fd9bda3744618828b0c8e10fc0fe93f51bba2c7c0f980cf053a4a221f1c75303ce1e7c2d34297852e0f8c68582dd277203ba1f1d35f05ba34c46f68dd105164f8214bc0690ea61e7c14b93cb057103d67be83cd01ea))) (q (q (ReplayFast.packedGroup 6 0x7b414b81e720460a9c061861711b60eca010c28900d207b48fd81e70016162c309861f0b6a16ac28b92b50622201c3ed8021175e25cc6174021851201a40f691fb03ce002c2da861f0c2616ac28b92b50622201c455883e803701a46da40139efa264a005c01303ce07bc0f680690016188430e829500362c745608ad115fa27cc56487bd02ce1c1c17088490b42064c45490e52099006e0f681ef00160a5430e862100a2079c034801b03fe342a00dc0fd00bd002e0f381ef03da01a4005801b163a2b045688afd13e62b243de870705c215f4424401b8036041c3ec84e902d605b47b08f6d07320dbc010401b81d60a246468b4518ce03645de400b80a2002c0f681ef03ce01a402f81672766204402c87f9025604a412184cb098e132400c801b1bfe04bc0d4875d01ee01a400b852107360d840ef802081ef0c34105816280b307bc0f38f3709d2180402c8efc80a309ec0f381ef03da1804005806901ee14ec310861d0c2e0a5402f816702a62aac8fd8311100e202c3ed87d3024e090414f81350212000c7968175026601441b9837f206a497c8154135975e2e0c0d88bac80a304248268f2d20a2404c0c280510a3a20c441b85fd0f16051c035802f26dd049e14a853b04f60a9c2b3855702920554093837902122cd45a98135071205da093c00307123cb207bc1e703de07b400580f7024e01a4274829f0eba0e641e2802082a72d9408480ea824f07bc0f380f709d207b4034815502a6131c00b8399024e052207bc1e703da002c07b81570ff20a7c0ac40eb96ca03ac67e415980d21d741b1839b0041055e07b806903da07bc0f3827b001605bc14f875c81ef079c0f6806901ee1fe41cd80ef029103de03481ed03de079c13d816702ae002c153806904f605bc379805f02f20564366806900be1b748fd8311100a1ecc0c88149039a03dc2778161021200a41098baf17062d4c5d890e724c21a5c0ce85910c7e14643bb8450839b000c1c481cc83231b74366860100d20d940c8883d10562e3c0c2c0690212000c1f283b90309064622b8455033a37bc2458cd882b32d940c88cfc82af079c0f781ed00d2187c0ac81dd09d2055c00b83990042226c1b141dd80d207b40f790dd0c3e09ec0f3816e839b0e1c792416f8766059e58e8ac115c22bf425b8ac882c70bbc168416182c2058c0b78f3c82c341ec0b08f7481ab03540e6816702e23ce20e6d07902ca3dca0d9c1b3039a05ac0b68f72839b3d2c0b790a68367407482181711e4d06be3008f371dfa13a49d98058830b0b7408485a11a5e061461741918b4234ba0c2c8a324f64dba0bcd1c1021200a45d78b8316ca124417082f71dc103be0778381070503be1bd838707123d62005c00b002503568538f4b02d2417a05acf6d06ea3d7a014c1af140900866b48b7517da3504a308cec8017008403481ed03de079c00580290c420a5406a80b501de3ebc07ed023070a04245c140d58052185c0f681ef052a188400581e7004201a42b3855725e60dc47db814902aa4804583876b290203545c781b31f2a058477b40d59e3e0dcc80b40298016079c0f781ed00d200a43fc812b076e04a4263801701fa02d407780691f5e03541ca81df1ad2299c6b38d4119da124411640fd8eaa1bec35586ad229a3edc1ca81df029103be62682ad00bd00a6005802903de079c03481ed016a3cdc27486011dfa2e3c63a8faf0212016602c80028053002c0f381ef03da180401087550c46179c2f58b0718ea3bf479b8b8f09d20554971802902121ab443080030df6138c02c850705120d9c1ca8cec81d72f7469780d983261f1a05acac101d62bf202fcc8d168a319c5de84b71899002e077830903ce07bc0f680690016188414a86170f3e0ea48bf92f308de1194132842b01fa017c28980b501b2319c5de84f318990366084904f201e3ecc0e68c0a801703bc0f381ef03da008403481910c3217ac3cf8d77160e31d414f80d901ae06140bc87f922760e6c20b800a832303bc0f381ef03da008403492f311ce036406b8c751aee061407581790ff244ec095839b082e131c005c00b2402048a0bcc10902f213a41ae81fd07321b3c6ae40eb963a16840754185975e2d9418e8bac82f3042410d91c107723e2c7c881691de903be01081ef054e1d5413d81e703da01a406b80c30c2e17ac0bc818511b603ba0c2c7f92276061435586f882f32d146338bbd189a310c17d929281df01a447d819101de2d9467e8bdd0212064c4c340ef80d223ec3aa860125720c3c402880721f24474077814902f21ba40ee920103f903be6fd86cd0e2201a41b2839b01de1aac25591e510ba17a437c40ef83ba000c8e092a308ae20f441583e507722602061c7550c461bd437785570abe1d243a382bf058211bc23886350b810086343806901de030c2e581590c26079c30f802100520d743a4402180420824061421b800602141b6420980d2172c30f829f0c3a03bc86e827b076606420eed3b303b907f6444800283bb09bc517419195822b8457e92b9252505e611c830f0212202c00187d3070e05e20c2c39b2402048c0a4cd6916ea316c6558bed19da02b63838478804301a407780c30b96187c3098711054e02b4184879f075211bc2328069004203f606c93f10d45008603480ef054e172c0f381850c3a01a40ac82ef04ba) (ReplayFast.packedGroup 6 0x5540008c1081770b6417b919a80030a8c0b482a3037e216c244932702ae2f5c17b800103be089405d8bcd268a308a05dc4a301764a545fc843b17f502ee38482d905ee128c427885110de43e488e806d178e2f2487980f321ea510405d817a80030a8c0df885b09124c9c00081df181a1c2416c82f70946084c427885110de43e488e806d03062f1a109d29517ed077e61b841f180906fe333875124d611b492c92a708ca0afc2d78467078e1bec292874682af216c24493271422287c50a82d907b200f4a248a2482ab06740aa80b3263e05043369157244e02dc0df8a2317c643cc3dc911d02ae4a6c3fa8bf30882309a0dfc141263e455c91380b705d61f2c3278031037e516c17b8212837f28440df89f6830b0a8c25291db06e2179c3354155833a285c0aa8c1d091206120e2c1ef0a4106165f182f71266128c0c28805100e43e488e81838da643cc07981832881055633382eb0546077c9ba86db0eae148c36a936b28b6071410a934502aa2c9c4fa8bc2842b307c2228bf4838b2fec6148b33038a2f220efc48917ae077c113821b042a00041168b3717fe2f3461b81c5810a0ac2000c66705d60a8c10092810d660714986823700021bfa116c2d9094608b45968b27167621bc94a422d85ee0da44a78805124230140ee8bc2842b199c17588670b7a16b410a422785ee10ec60f9345178e089620782aa84370bdc2448c29182a2ccc4958369100a0774085421585ee0a8c32d86a50dfe013c2948437016e084e3d790f283bf199c15187510456476c0ef843b166230644a78bf883bf308c599894f17f5074e01986fe837f28944948a1b141e4de424541b183fa03ca0cecc0f033a285c251848703620bdc02982db075a111c87c90f301e602dc221844b03a606fc05981de837f121c02984a305b6111c17b83ad21f243cc07981d3026a06fa0e9c2db183e249c60a81fd052644743ba8bc6836306740d8844b1102074c5e988cf17aa4aec0f68b28836306742438a17094606c44988be105ee0b6c97e90f301e607fc105c1fd0413447421041ff85b604e20d8c19d142e128c24381b1125e2f7c17b82db075a111c87c90f301e607f488e87b5100e22cc1ad824883fb01544bd80e68363067450b84a3090e110c225844703620bdc16d92fd01e203cc25f80b7180e02cc0df81df8532036a0dfc1df037e03845f541df80aa0b6c5e1892100f202e4403911d0aa906fe1f680b3119e0d2c5e08637111506c644081d317a60b9c44e84bf17a906760d881bf182206740e981df184a10ec60d8175006230ec9a28bce83bf110c2238c1502ea00c461486551791077625190f9272643cc079945f0c2a02e40c841cd8f561b649b941bf9442288c22184471436193c50c41b1836206fc0ee81cd1872110c61341dd9866110c61141cd89460774221844108762fc460d930f006230040e68bce83bb074c612844b088e2fac60a930f00622fec2ac8bc883a72f842218bda839b12140bcc3d902f106fe5108443143506c650b84a3033a30e45f18c350896111c5f98c1d119e300c94a884f10b243e43c090f3085202dc9138aca835f0a6406786bf04ea14dc21b419d8c9e209c6074191806e01920c2cbe306d22ce20bcc0c100b905de21d8d0682eb1d4c42341738886343a0b7c7bf1c6505b66928443088233c20b4c673272a06fc98e416791564474173934d0e42026c2c583d082c703846a441619b7622746a6415b85b231f42508c7d02b312e463b4095812a1932097c2eb025d055e2ce8c0282ab22e4245843b178d054e174810882a305446c58965095d054624f8da8829335f40a3c62f172904fe6cf8edf171504de16b936e826b0b6424484730bca0ee48ce412f8ce6211c9ba87608257110c6074129888610ec6d04127888636fa084c2a30cda1f5490787030dfa08149d440fd8eae03de24d8354815312ac13386ab099a02a2075c4950e0e1c6402393cf28bd036624b83fe80ef0bdc0b9400b8016342a02fc0c727b1016617b916d100a201c87c80f3081203c2028c2f70e55002e63a800b0035004e8d2833b07460f349c285388017004c00581e903c60b549698315100e1eec9698db10a9a2e3a014c30706bd00862c59172801700840f092d30042004c00582d5062a201c455911d100a1f7c0d58707075601b46d88e330fa2482c9a6858d0b2a18fc01b809d042a01c403b80870f1a1c4c3248767027e17640e9808b15090086009802105aa0abc17b8a0513e62a94014815b0b3611fa010c01305aa36c4010879b171d004e63a8d0b03de004c5834021a7b60c52009c0691b6a07b45c7828900262aac38381e700d207b48fd815110161f4c40388050fbe002c30083ab021209440c9854f0b16164c2cf85c5004201b49fe81f907c220ac37b4021826e07442888174802731d40f78b071a16006c00581ed00420a5c14481e700a21d54310861900be004c59a8bad05ea190a009c309001607b414b828900d247ec084805900260bd4451819d10121dec7be83cd0e9e189413086830d7609940618dcd27421b8c80781691e51030e1e69173068611f202fc6210eaa079c0f781ed054e06ba028c02103da01445c78309001607b414b82890212408c7be87310752099430b83b280270a240f38a1d05ee0c44403801311564fe2028c021051207b49d9800b03de)) (q (ReplayFast.packedGroup 6 0x4be10d822c82170894097816101fa05a402b87f503da12240c282d9038a088c383824525224ee438f810b232a2e2a085c3010326240c4028807064201b40858cbc848b36941228b968447368c5ca89bf0446370a122c18b120508960b0812f00ae05a407e82a30fea0614683844503da122418084a31a2634446738b5f11ae1cfc341886d0c6e090ca23412f84ea05a40b08057025e0a840f682810482033c14c822505b20c042518489052a09e407990f327720224045824501ce03a44818093247200dc48587cc8543015c0b0816904ea04bc14981ed05030c04244828107da125c05988cf082a18dc95282979b7e112c6a8428189120b6418084a3052a03cc8798281048b201c122911d134607f46d1429585b20c043dc90f9223a22ac4028903052a0eb439d8875173d0a565d08447176d04be249812f03da124c244849b0b6e09e41e78f7d073a0e8c1f388c5100a06bc140c9030ffa2e4a13ccda5088e370213ac825119e09be687826d8896339a113cd39089633ca0b4ca8300ae05840b487f502c2015c113816884a3280422289fa844f015c52780fd04a207b411342519502062c5454227920627fa0c2c755030905a60b48a828437071c0974169844e0fb410d816901660d2c31b82f50e362a2a113c169043607b4a1588071156232210dc16914b629643ff889d0896292a0b4c5b7272a22120b0c16902c2015c541830104ca34220b4c05702c205a4686826d150d05a60b0805702d2094411384a305ea086c13781ab064a0f646be899700b109be24482d906a20f644ab421b89460a8c333821b05b20c9425c83d91afd089e13782f5044d09be13982a30cce193c10d8483127209ba139c3d914e109be17a945484a30944136c2f504c909a60c5916c84cb0a8c130c2d904bb0c5440290f921e602dc12ad3410da509463fa82f504a204e654082d902722a2a128c85b045624e454684b905ae27fa0b4c16100ae293c0b484a31226094467b88f91a21094615186670c9e086ca1f890082d3015c0b08a4f02d209443fa8d111a0e344c46b90f684a30bac33388670b1616f42d686a505461bfc29d8d130bb6106a0b4c3010946196c11586ab05461fd46888d07088a339c12188450fa22d7c200841302d1090e45488b121f20c5c0788f01269908e62cd82e506d5086e3a891da82c3015c10d81611a120c04251848905b21b4c18a8805100e43e488e80f321e65104044808b012600dc11683f9014e1e744d48712845b366c2238daa82c3015c10d822d048608e418084a31b7636e422588e902c204d46bc42398602128c24482d9064a1b4c18a83d907b6201440390f9223a03cc87994410112022c04980370471092e02880588473201c04d8489048a029c11c879d0e26265c1f68497270e17dc6a84245888e062c6df42439a1a128c6888d0f05ce111c22584bf1a0e339c44e8cf6845b086c11682431b72111c3278d9e8487090c327832507b2207c877424380ae0eac18084a309120b6436983150136201440390f9223a03cc87994410112022c05b8093006e193c11c844713721c9c3c880db010e0a843ad423993461e8211bc3d912a508b6687864f0cf9086e5418057042e293c54382f50436089e538857b1515086e17a888507da1b4c44b809b229d085e327888484170b642cb41ff953201143534155941218bc53d411d950e02f61ed8a60812f111c5444057977600060ce800102aa082c5eb892900ae025c0f680bc8213109487940bd83fe128c16d82e90e2e1d7c05e8109183e0b3c60c40bd823a2f1c5e687f5097e2f0a04bc15503da0674000820b17ae24a402b81ff09460b6c04b8217044d025e000819d02aa082c5eb805712521c5c3af81ff05b60a8c980873b0c6e1bf438181e90d06025c8fe878705064e4c05c80bd11d61eac2aa4217986e307c25f87f51809047616685210ad621c202bc20b033a00040aa8bd712520b6c17484870d9a234c51284a1042e2864059931f0cda1f54a2984c3023a483c1638205141e27b490a877900ae484c2c5857909d620142e885890f66013ca26850f0d26194a10bc2db031610ec02b8a1b03d214844f642158316085a105c19d0002285c5eb82f705b6128c24382150336086c48e92fd21e6082c079421b833a000450b8bd70336086c113c2f705464bf4879869b016e3054112c0b301b5086e0ce8001142e2f5c0cd82f709464bf487980f3016e02e405e86c5124e08242aa421585ee079405b881c84274bf434d4169a3ca217421b83cf06ae16c20abc4010da505560008487033a0a8c0b4815717ae0bdc0aa931f028219b48ab81ef0e2e1d7c967802516563b7c5f7415582ae0674000816917ae0bdc0aa8213042a2cc460f8c150e3243e43d983c321e5085610a843b1665085617b8487033a0a8c21d8c29088a2fac2b383990e32010c5e485e310d1084e24381c503362cc460f8043178d055e0ce800102d2121c50889f712523b7c50f81571432077e98f8141037f07bc8ab4169942e128c5eb82f702d24c7c0a091571032489a0b4ca1717ae0b6c25182a302aa1d540c2817b02d230545e380c1126a0a0c0c1c1ef158d05ee3aa82010d5a0c242b4416988760bdc0ab8b3282ab2f5c17b848702d205545eb416996623b7c60c415585ee055459b815783164dda0aac2f7090e3b7c5974001833a) (ReplayFast.packedGroup 6 0xcc04b80ed171a045621d934516a103b65d1843b175102ee5b0843b16c5025e014807903ba128c0198b5f0176025c5a782d905ee070c076409785462e8c5da844503a64a545c44079806605a2022cb6908862d8a019c1e7022a122401482e300f2046c0ee80970dba011409080f7129e00cc539843b14e903de549843b153900ce175866710ce16b414a80f728ba077436e82a3055e1b4c402809b0f6607ac102804f00661bfc3418fdd1519048636e82a3024206b4a128a78835b253c5384121849e074c5344045888a2a4c02283db2339025e03c82a3022a00a4090809728ad0486014811500f2046c52b91e3058a293204bc24f14a211145254079822a00a40e68a8f00f2253ca14812109361d840d685ad0e5e06bc15788050f660bc404b82fe839b0454527419b85ee4a3c0e69292822b079c0cd408f8f6649843848055064202e43498195011e1e5c1d085850d32118c197811507f613da0cdc22303f6066a0eec2a305d61c3c17082aa81db03b407dc48905ee077407d83208337088c0e1820d0336090e24482f709464ddc3698805100e43e488e90f301e64b5c02a8093010201f4053808f0f2a1e720cdc19b0447341c24484a30052088c151843b088a090c6918cef049e33fc947911d10a22454257424f8cb6199c175829510ce16b4352855b0dfd090e0148223088a10ec15184a3058a342467b81d38cb6199c17580f7052a219c2d6804f0d4a074a111c4471a1d066e0e1844705ee122425193770da6201440380a3013e43e488e90f301e64b5c4dc806482370c2c3a882a30cce49ac0a6825708ca4c6c1d44029805227fc0f38243044600a408d819b17460b3c5ce414b8d06052a08dc22305ce090c014848903862db45b3890716c21c8c0e7811b01d2028c04f830e8487088c014824303362e2a121c02905862d84151843b088a2d8c1888b5a844700a45ca418b8546196c35582670be617c426a866b27161bfa014c1e700522a2c01482230316089454c88b30f021064528418b8052088c223843b1512090c529818b0b0e4dda121c31303160abc527422395022214151843b088a2a0c1888a60829721b41218ffc827f47f43c3822324c100a60f38489005204fc68882f704c900a609f814b0546093c68382f700a21c646eb80430052332a127c2a30876093c1008307062609540288d0884ab348c6f182f706be1c62127c4a304aa211412782fd048509560c583691a19052e0a581fb85ee1c6487c90f3016e0a8c12a414b8546341c21d844519ce0c44684413f827e07ec0a583551a29052e1ad882505ee014438c8df30f66010c930814b19b90d6e2238d0700a2014c6eb413f827e34541aa8da3088e10ec6f2435580a20d546e9843b1bbd0d5622384431b8d04fe14981fb027e093c66e8447199504fe17e882500a204fc2238db8868f10ec5c54029840200a2189c6b310510c4632d86ab04ce4afc26a430fa72e0194734430d8c6e4b6217fc40d15310bc6522844714790bbe17788f11ea50bbe17793a520450bbe0b583b1208d0b8610084d909ce037c4a542c396c2111c5b441038bde125c25591890d6a1ae408191250a1219d41a19146849f00b4459824f1939073e24382e7039d0ae61ed84ae856312bc428911d28a10abe36e9376855b25f41cd856f09f613e495e41a383463c8a150c49f0ed90a5626384c90ec90a0624b947f28f20f2413cc3ef020509d617587ca84d335241ed8da884af1d4492c424585c61224073422d9bb24d146664225952600b45004223a6c607f210fccf307b634d210dcd19266e347a10bc7dd043d08560fe80f083f736fc2238da2839f1c8c07341bf955e2adc47a8a6c82172a342ed8a8680f32ab42238a92808f015c0b080470216342403c81bf039e0a8c1758667264e1d5c423872d26d6162c4568b99088a2dca0dfc1bf154224140f68a02837f0bac33393270eae1cb42a18a0283630b6425182f512061c64403818b21f244740d890f28217011c0b0805700f2042c54181bf039f128c17a81351b5906fe0ab94450459055e3178b8c8217011c6844079808e042c6ba40478216058402b8047037e0bd40ab81850db601e425181ef027204d44df810f161504e617a81351b8501e636d807905ea04e20dfc1570db607b4097c12f1a21055e67b86db00f207140f78d73196a35f410a8af680f30a8c33686450166159c06d92fb085e0e62023c04700f2015c0b08157037e07b418084a30c5e04d45ca41bf83da193c31781699726111c5c54157808e01e4085816102ae07b441083f909120b6402b8301094605a487c80f321e60b646be899716fe07f488f890282d320144818b87075a2e120abc64f104101e6085882502c201e467b413b99ea112c69d407983da01e4097d2bb16bd01e63278d10808f058410b804703da2512023c10b00ae0584527815707f204bc10b943905ea29ec46e805314fe0a4c51c828528be011c0f689fc808f0b6c03c8807223a4d3401b82f5050a4e8c31c804709d620143f687df032603ac2c9807d03f6029c09d879d039e0024324868d04ad055e097821728720bd44418a9502ae4a92097c2171515042e0b08057021604bc6848169263e05040f681be82d305a41348d9a82d303f46d641638ace0e64380918b01b5046e173811a825f042c0b0812f045a36b46d5844b02c5)))) (q (q (q (ReplayFast.packedGroup 6 0x3b61068029008e0004018803308760114151841d0ebe372405d80b30cda495c37e92cf0e0619142ae93cd069502ee03c822d014f240c88f827e80670834014800106020114023849f083a00cc05381e50d5a02dc078844121f220149f382a301762d6c9639256814f00c4106802900020c0402282a3008e127c20e84410876029c08182d903be03b45b88ba1121e03f2081c20d0052011c21d84410062000418080450546127c5b5890716da2d6c17380fd829604fa053c2a30ebe029c16c80fd0cda495c9678b7b16ee12d45be40fd81da12e45ce40a781762d6c336941524ad018e123825a806708340148045008e018c019850b068d00ce018820d005200041808045008e127c20e8441014e02cc336925700660b6491380b70e9500ce019929b16b5029e21d841d01762e841098b5080c701141068029008e018c0ef80a680c700c41068045054600a4023875f014e19b492b8441244e1bf4a0a80b70d0647f45be403189120114333820d00520004151804700c600c44ae86d50eae03f4291936b0876110408a807880630834014804700020114031843b08820a8c093810300620aac04d94510f5644743d988071206086a093c66705d609d43a8822b24d6095c381846522c60ea415f944b261a4b4467481158c5e34fa081c06305c6083401480470002011421d81930602127c081931f24ae4e5491381070b1602dc07887b90fb606da081c0791206201487c869b197901e603c8c9e80c70114333820d054600a402384410876018c4ae875726d62dc2031c20d0052011c21d8045093e10740008063006206f405d8b9d0d4e03b2031c20d0052011c220804500c608ac053930f169a4d145be4063841a00a4023843b008a1074019806304ea2e74068c41f1701018e022820d054600a4023841d014e495c94692270c8a080c068856b00c60e62053c41d022a03b2022c127008a040c1068029008e059c05381fd1565049e0818673008a08340598029008e00042218441082e29ac19d815514b10116244820d0052011c221804500020c04081841d02ce049c38382e502ea240c402899f036105d60b692bb01c234020b3c20d0052011c09bc44317250116106802900020c0408180470ce64e54018858b08861104022813712061ccc402810721f24c7434d827b195e4a4c9878cba826f110c018841d02da329498789710d3501161068029008e11042218103006210740228b5516f24d149878bb9170a05d420f8bb28253240c93d8136820708340148129008d029e10680290886011a014c029039a00a40538167043e040c0f582050052040c0f580a702f1088e2218aa08207087c0b38029014e040c0bc820595662a7c0fed2bb03fa29ea0bcc4431505040e0538a8900520fb410f8167040a0b6424480a7016605e408182f304ee0a1418c9293100e088c2fb849714e1040e24480b3148e4aec0298a3902062922111cab7020629f20bcc21f02ce081405381e313de05e4523879b148505e60b382050ec600a41f6821f05b2029c05982f304ee0c649498807115605e41a58a7d0f3629e20bcc6370cea19843e88179156d087e05389fe82cf079c014864f272a211c33982eb09321c3c05981e302cd08160538a4e83fb110c2208ab301c229aa053c029014e07360f19256835b244c25741219a6a087c16293e91a0502e645488b121f20c5c11140a783ce00a410681e30242029c05c8031053206b41fc81c3048506b624482d905ee128c10680b307f24b6431b811b0e3e095413288a88237046c5d340b9814e083401483f90386090c053820d0052073416c82f703c6128c1fc81c3091202e40d690f301e609540fdc2f7094607ec0fe83ad122d073609081e3005202cc387849905d619cc423939502cf1d841858417082a455c281846f08f60fbc68d823d09aa1d3c13583dc814f048401484a3014e00c42448167095e07340b680e11225059e01481e30242029c0188299008a122442888ab1a22511c01686371092059c67f40a7824200a40228489014e07340b692bb01c234042218cfa814f00a4090804503c6128c05384af02da4c3c48940a790a61df4428911d109e43e49ca858b09460fe410682e3251e03a4073808100fa029c17e8ad51946329464d884b261e0f6c64c40a781e603c402a8093014e1e74389895b018225d2090c1e3041a00a40e1864f03d60484127820484ff121c17b84a30e3209960fd860284ab02cc88e87b5100e22cca16873b04f60c32127c3f90485081616c82f7091206b487980b909460bdc1fc85a303232014403911d03f502e625182f7035a03cc879848916ae246456182830172517c0c886d283d702cc0eec29924c90486014864f09120fb425180b307f204840ee82e503d622a44588317041a122425190f9040a088e0fd80f0840b0bf464e41fba1f21c1c079899f03f907aea238849005a18dc1a58cfe83bb34d41628d03270e089a090c4a316d22dac1738969089604820e9c2e5109200b413f8cfe839b349c2218d38835f337c13b8df0835b43e440292fd176e09dc5ab417989561fba0b4c2c519ed04865ad938716b9046e2218bb6812f24dc53c4079a68a10ec68f403396ce2d2c5ae817916c500a601989ff005201e408d802900f2077433382a30066025c36d875701da00949b5811516e5025e014807903ba) (ReplayFast.packedGroup 6 0x1ec488e882f10a202ec25181ac817727e452b8a4d010a0f0204fc0bb01a500ce00a8d07002a12242228a4f013e00cc673409f8946111c21d81c30002313c5b388df05ba4a8c89787ab1a6a43e40a68d37011f0c147348115272d00ce25184470876068c1d581c3000200cc45c87b910a212bc625896d16be342468782dd254644bc3d587b51a2205346898e69272e439c93080b70ba2175c2e986070c0a1a0c21b81a5011e0d5c64e830703c60a7c430805f283a013c2ad833d0cc616f42864033a23a224a00ac0ed01a2005409f8044802b0bdc04f8127002a00cc07481e717f222dc0c1403385ee079c07d803301ba2fe44c58c1a806700cc06ec62f1ae500ce5fc80332576037460e40fb9b0e18bc60f4015824e122430082f709460eac00a81e701d204a460d946728c6112c05cc0b9100903a607d870905b2122417b84a312064ee440286d301d243e43d9899f0142027403e90f301e61cfc212808b0f9a48e2094c01501f6049c0f382f7178e1c6417b84a321f21ecc879873f084a071460a40fb82be028a05cc80d001e50da051c2d90dae03ec40240158756049c16c860105ee128c0f38c071206201440383250da643e407280a1013a43cc079807d011636944d181d5002a20dc11f83df0882112c0628da1012a09346d1409585b207d404a409f813e00040f380570c5e318a04fc00118e20eac16c860105ee128c222843b0172240c0c98805064a1b4c1ef90f90fbe027c0518833106243cc07987a310f2015404492390b0a0c8407c84c1097a17840e8400f85b243e407d800e822b1ecc02a87090e821cfc28c811500e2039c19081f9045104560ca81970261003e17b84a321e6003c07940e78e120c8403881f7018903460768115091204a40738b91024e0342073c0ed022a1224094814b02aa360c31780e71831055624481270251052e09482f7129e227a094c2d9000204a45a08873168d04a60008c77129e318a08ac0ed022a04a409fc127171504a60768115024e367c09382d909120bdc2518369100a201c19286d321f244741ed809b0142027487980f301d202dc02a80750252052c09f413d81f211e409e870b0e1a04446fe414b934616143c280db00d607c40c0829d030e32f423c870b0e1a38046fe813d022104fe49380648253070c4d1806481cf273416c848905ee128c0e18369100a201c87c911d21e603cc073894d01d1049e17b86ec801f01541ef88310f2a1e8c007411580022d0c000812718e231dc223843b00a20da408a8805038643e487980b718e631e40718c7a824f0b642518001024e320c64084b90485049e000815b022904860008c76822b0b6424482f709460da440288070da643e488e809f014643cc07980e912860192071c7510d5624249e191bb01c60adc28a4103950e29c44a789fe81db03ac08180ec820f0bd450b410381d6040c540912f088e10ec5418a8b102e2a22081ca81254644744ff80fd900e4ddc07bc2f9151903b650b8a8105ea1bb2075c0011455034e9518b3c81774a3c1228cf9014a312205cc1e700ad017e14f9417060e017c01540a7892e12041d280d8812f11046b5409584fa03aa03cc665257a0cec4be85bd01a501160008b4280672cc45e3869f17f100c62458d0880530b5c4cc4001891200c41068045054600a40238001006601e404a84410876029c1068029008e110404a8079000200cc0c98031008a127c059866d263e514c285810701720bd416b8903233a1ccc09488070b160ee44559173012e3b7c53e40b994b6292c3e3929b1499029e54b8a5114c60bd43698edf01362a4c3aa8162812b01e4019820d008a0a8c0148047000210ec220812680f300cc018820d008a0a8c0148047000202e403c81df0876029a03cc20d0052011c0008031006602e4220804505461d7c03c866d24ae1bf4a0a8683149602540df40b98062083402282a30052011c3338441087602e43ab895d26d6298a05cc20d0052011c21d803300620114151849f083a000405c931f272a4a34083858b03e61ccc52e839114ad02e652881ff01ed029e220807914a22a645318a9705ea11349528567063d02562268a6e80f3107421d80f715322a5c112859b0bb60c0c17284b0806700c4022820d0052011c24f800100f227e40198a0b05b6025450080b30cda142c50384bf008227f41ed929b13f5025610680290876011a019c20d005200c40228079008e0bac3e5803280f300c4022820d0052011c0008a0d00f2282c4fc84b5140e10ec0ef8a0080f308340148001006201141518047093e199c4fc82d90972281c3ab895d26d60942019c43b140100c6244803300f20834014804708761104018800106020114151849f083a372404a92570a16489c05b80f10f7243e44558805109e240c2578121108a074c67740958602025405c87d1108a18dc0538ce90efe346204ac30101da347203cc03300f209041068029008e10ec2208001032600c4180849f1b9202ec95d80b90fa21c8431b859f0b26029c38380311b920834014800106020114023849f01fa341c92b9227016e03c48fe94750f721a54348806d012a1dba07ecd1f1a0a4a7c67a40bb841a00a4023800106020114151849f017603b648186d3100a026c87c940a817700c46884079806600c4022820d0052011c00080ed03be10ec03c82d90175)) (q (ReplayFast.packedGroup 6 0x201c08080c38c1a36ea05ec441088635340708db9020236ea022c045012f30343178d78808b125c02280bd012e027c19d83a50795025e0228d4d0896025a05ecc23190e03a46f14097817a025c63b40bd80ae30cc6048c3710e2028c5e64045888611040688d4d01c2011404bc0e91b79011661980791821004e007808f002a004c0718045012e02c45b78b8d01570cec1c9871107da12ac9c3809f06b202ac053c0df014d02c61ed8324812f0114221844116de03845ca81011725011616c84a3165e12e45cb4013802a023c00782d909120bdc2518001129e0da43698805100e026c87c87ed223a43cc0799441016e0154040807d0026011402f80db04f607c40ae829d030e024c05b82f717ee318c6ba8cb5132e0fb4255843503ea0e7c341813d04a5017e2518bf7097235fa022d0f3016e110c34d80db03e20a9414e8cba80270da440290f921e602dc17b86d301360c941ed805105b2128c05e93b11fd212e41a180131aa635446a483ed095610d435a86b90a1216b4061401381364ec425184430026353c0808d50802712e46a9400f811e0054022801317220bdc02f8121001e025c0588cc302fe362c4c58dde8163037407381e302fe2c5445b8d8a812f0c2c16c82f70946090413e86d7012a24d494988071b2e02dc6c5911d07da1b1425590f51b2a200421a809b089614cc34186b5031e350c235833f026603fc165400f824212240e182f701da330c07d81e3016203f404b93d7033610cc007880481fb0d9422588711b2a22dc59040fb85ee50946c540ed85ee09f405192931b31039e65c92bb19bd03763058cc280bf0004221805f0666025a067c2d901cd02c66cc88b71649025e661809721de0c9204bc2f7053e098202fc2f7284a31a2009c045172201140478015019e03740098da90616125c1f684ab02fe02a43b194130e6217c4284834311e6104404d8637048a4bac88e8807035d004e0908013066611040d18097195a1ab402f80b10019037617b81010226037420793b081bb025c6ef844b1abd025e2218096819f068c07680cf01ba038404f8de081bb033c09080fd019e03b4090844b038636f405180dd198621c46dc40dd8912128c6f08269111d033e24b80fb01da068c09084970386000406e8d5f1ade0fb40518cad019e21c410381e30ec203645778575075e053c1d940dd81da04842258db90912068c0e182f70cca1b846de80a301ba040e20786c881bb09a406e8cd081db048422080ed002603f60e18d6f1ada263c16940ed892e03b407dc33b00f225f41cd876101ef21340f1856e81db11046a640d1888611046488c5d01c201e46494045811e00541fc804501a2038e16c82f70946466c07140e7926a109438a40e3a52a2dfa068c48903860bdc2518243129e0da43698805100e028404e90f9223a43cc0799441132e0192022c08f002a03440e180bd0346038c5cb80e7008a2dbc070809f174d011602284890946112c1ed84af0c662e9c5db80a987da02a2073c1c3017a0344220801316dd038e2448b9501c2108c1ed8b6e81bb017c34188be81a3070c05e81a301a204040898b8d038602f409b40d1817a00040688b9716862e34051809f169e2dbc438844b172503462218441172601e45b740bd89120bdc25183f904860da419286d3100a201c1ed809b0142027487c911d21e603cca2080652762261204fc33b270e0e4c1ac8142811f0054000808f017a28c45038925143e0b542449425062a1b4c53c88070136027c557870706524a9204fc09f153a4e1c3648a6908962ab205ec103017a12244ff81071dbe2a2a05ec0d1017a041c3698a83114e225a069c2d91272285c25c8a8c817b040449c80bc81a3127c2218a89017b12240808079125202f4a2a408f802a00040478a31140e040c244849701a22abc0708a6908822a741f6844b0bee2a2405480fc81a3027c54e848902262ac40688aad0516112c30a88a714d1034603c86c910e2026c3f88a42813f110c2208aad00f229a2047c103002a27fc047809f05e603dc068844101a6112c1f6817f01522912069c2a10e0a2a82068ca8b01c2298204fc0f70202044c54184431511023e16c84891dbe1b4c04d8a8b011e027c9c38896813f0a848ce83db276229942218a6a811f01e436482a1017a4672019ca29088228b200ac0151a0e005401980d10946122400084450876111c069809f0f56447442884af03ce000448f8c4b225e343c68885670eae4c64047839b0b4a1e643fc81ef0b7d023e0008c4b05be247c3d98601011e344c67b8b5f1a1e439c0c985670eae0b2407a408f8002312c87c84a316be023c68940d3894600040f38c4b05be4a8c89787ab223a21442578d110f6643e41d5860101a60c0407880f316be343c1ef8055032609344188d130f46039a069c5b717c22f4c2b3824d0eae2f949a8862281a300045138a51225e111c52d8a590eae10ec52984451496159c98c839b059a0d5c1ac87f903de27c444a83b28067005401980d101a6128c06e8d1916c20b1467c40dd802a00cc06880d309461224000809f223a21440d640d393f2295c526834f1421034601980151a0e10ec2238a4f1a1a000405dc4a318964a8c89787ab21f21ecc6848d0f17ae344418083bb01e2344c05b80e28067005401980bb14a234645b088cb19f102ee2448001013e) (ReplayFast.packedGroup 6 0x154428f86e91a221c1c0188bd7193a3424180819303ea0ad434d4031800200cc623401f8026007c01680011a261c24527830516be0b8c5eb8cf7189625b448d8193010a1eac3d8807121f21ecc3ee81f703f239a493090e7036a022c04485190bba0442011c12f19ed007e009800f002a008c13780e1003e3442011c015001e004c0168a4f000251c447d855128e2125c6898bd716be34446738193088234244388c9d06421eac45487f6803f0cec4be84970b6e097c95e401d949e004e0078015002600b400e801f004600c4317809f00762e4c3a68b95088613440ab403b85ee128c2968135029100c6597805705ee4aec949828b181e14b4608402396fe0b6401882f7094618040008903064a1b4c402880718c6265c05090f901ca43cc079807d001220c41ef8365017214b4011403185ee015c596803118021d34601844309a22fea018c52d0a3e300c04a8bc2803f00b400f8a170c5e27fa00fc01314e1007601689290026003c00a801f006200740f78079094600ec046862f0272242c0878abc811b50945974079928a29c2018c031007601e43178b9312162e5c4c881ef157901e66098b2f0336303a01dc0bd0002318a018c00114e2028c04289fe803b126400e875728d61b4498c88cd1cea16cc2d484ad229a0af4193808c803f00b4009801507f2000400f88fb091200c4251803b015602b405e403b891200c4251803b013e01e43178b6f11222e5203cc92900f2304a04fc00100ae18bc5a1403b925200ec5bf8d7f01d201e201dc00100762d0200fc02d1252004c0078015003e122444b84a3013e02f407184af07aa2fa43178b6e81c7214442c911d0f024a3ca318b92817b2fdc6bf80e916fd02e62258d7a813f000405c401f803a1d5c36886830bda0a84244809f01c612bc05e83d5003d038e42788590f661e04a2686d712c502f6a3585a90eae17b400e800103de17248a590dd07662bda04fc001013d02b605684af07aa24ec95d8b6e815b0bdc42888590c6644743c0928f28c62eda055c4a3000202ac05684af07aa3152056c2f709460004427885121f2447487980f3251e07ec5a440ab98a6112c63540a38912510488e880714562a249eb8a8c807712246368c6f18a6010c2208c3f10e23192018c9ff127200c401d8a5f257629b201dc3d514e100c62578851223a4a3c01d8a7e8027003c00a80010026071c016803105ee028c19d855101560e6c4be82810ac219e41f7914f0136038487a94230235028e01881c70146008e0568023052e0c746a7402385ee110422582971726025401140ad8dd2147c0568d490666329a056c441181236b465f80ad1719028e00080a3017331542258c7881470004374809f98aa00ce2208c728063071c0188551015603841118ab28063225c374851f006200cc220858114062a8404a8a3e806727ec536910b012a28da018c0010065008e6d5817f1989004e0078015005a008c009833b0736187496d40138c0200040098031013e028c2258c5501d22dba051c00118f203a45c9409f9aa6112c6e040318912128c1d58057006204ac04f8bf101724f5a04fc44b181d00c661d844b17e9004e16c84891252125c0009471006201e49dc81ef013e004c0748b8d172a4a443fb409f894611040678c5505122b9a03cc057014601e46048871178901e602b844116562fcc4078719289a43e408440319826354c2208b971b8636bc03c890280470054007802d1252008c018889680470cec4be86d30136008c13c914e806300b40758015001e125ca3885510062027c3848a8310e227fc50b84791475027e4af8aa3156e01e6306880680631104530402d83ce003a009cc7b18e62d0c63e804310e23102007c00f1a1a00b4009800f013d00b60078d0d001e2d7c0168013001e005401884a300f204040738d1080f305cc13780ab1a1100c6000848918962f5c689803104723442018c4a305c62f5c689838b0bb617ec24b8031067601e41cd897d0ec221342b7818d031242d410790508063122425180dd095e214488e8245013600c468486c904dd00c625180dd095e213c20e80e302da199405e829f0062105ca2983ef00f60d0c16382c1034e051402782330dfd00b6007802d1a1902a622184411a6633bc03c80e11a6900b6009800f005a027e5af84a302d100b6007802d16bd02062208b5a805b004c251800f002a00b404080a9013d039e070870519cd027e04f8d08815302ac05480dd0672089a04fc441012e339a040c101022605cc684402d8346070c0008081013e039c220802d012f0384688402d85c612246258cf519e6073c0168723241600dc04e80971151027e251809f01ba0ce468840e79a4e038407340818346125c0e180ed0ec202040b6833b073625f407b40818912128c04f80dd095e020409d40ed8386128c03c866501da039c2208ce681db125c244910101ba026c15840e78912128c6948ceb01020ae2071c44119ea4d1464c40dd87b6339a068d0f90d363272040c84f21f24e5c428911d09120b8c12292d70102024c04b40bd8cca0d2a04bd0f90e120c144cf830e80631ecc87c86650d921b841a583f10056023c64e80310d3634a2047c29f0196036a022c5e3072d004e527800f80262e4400a808f001e004c0008045012e02f40688d4d015636a2068c497089630344818db91b52))) (q (q (ReplayFast.packedGroup 6 0x107416c800f00a600040558007092e07b42fd81a10d5e01e4020875f00d609ec91b80c3100d01ae38086fd0cb213842ad8529078a3532003c00f00e2001c1b28079083a014c1fc82f705b2128c3668489000207b40f486d30ebe098447b845304f620ec4218935220a517c3c58055012601d401b806b0b0a03e47a04007864a00040f6800680f30bdc081805280e3003c029800100e201e4300875f02a60784020c07f0c02014c02083db0102020e0ec8c551aa2208c6a9404185b2128c2448041095e015c3198c1080ff0c941ec8d7d059e35fa02fc3d900bd01e603c800f05ee1b4c03f809b276101fe00081ed1a9a11046d4407980a6003c17b82d90946122400081ed04c20c5413d829f101a20e40a880cf0c4e331a038c05300020bb42dc91970b8601c40f082d9094601e494a805e80f3122425182f700a60544130827b053e033c3138ce080e3213c428885921f244743c0831b21e5003e00081e103da01c4527800100a6003c191807f142e020c17a811d0da601e404d8a2b276202ac21d8a8080ff0004191807e81071224083945481030cec29c91a5079a25f432c852e80e3293c00081e103da01c203fc49f054202ac54580cd145644bc5404079951644bc0708a8080e3014c038849f054221dc0558a17150e28ac17a86d30af6026c0528a8b0d922a02038c2d90912285c5438273008101960bb8d0880a700040f080651a1e034c0388053018e02ac2518065000202b44dc8db9083e01646bd8dbf08760ff46d0405380ca31e4032807901a6343c038830100ca014c19290ef0da6026c05293b11b4101e60328c0e80e32a24032c07100f2019400081e900fe015c223844318960c0416c83150da6201404d90f921e602dc6398c7101b605fc153407980e2110c0558a2a80e30204041830100ca034c22382df0912000405681e900e2341c145807928be1b4c0458089014202746cf89a30e26107c8d640718602128c16f80530912025404b8913095e221c427885110a6022c044911d0fce1df4686896d19ee2b7c7d5853d03aa066429f828d2246088426281c904221c2c038409780a60254180820d08860c9413082a702fe25946ba4083888e301c032808101a608342218bd700a600040f4809505ee0c9413082a702fe25945fd408181a601940298443142e293c2238a8109120bd4a318807223a3eac04d882d0fce201414582df00024ec404082ed09322a0c53891ff02fe0fb44a08041065628ec20a845d077e07d431b858b09bd020652782f5010501960698001015a1d84040806500ae110c0558c4b0946122416c8097192a2554020805907b2325c8c38c6e812f128c0ac4065810200b4069844300ca344c0698081005a110c0328761000200b42448097230e02c6489881b010b23f45eb406585be08342518489000202b4446828b00f22014403880d126a517c03a81e9223a20e405b80550da6019404d80a1013a036c1538241018a1e943c78585010e4a544f2408181a6020402b80b11462289c1058a328103036404080d31252021206cc08101a60364042ca571422297452d8085224103660418081810224a452e83031421020606987610002461c244808123c6244c257884f0f6629743a088fd14210206a3188050f662a3425080810e81025e4b680971a21020e3218a8a80ff110c055405380020784029407989460bdc39e405380f2353c069889700f2014c056807f0106311c058c44302c1020e02b84a3088602ac62e8c5f127a016203fcce70e9a0a5a029c07900a6110c0558c5480a701e46738897088e0b7c00080d3094601e40298489111a0a2c221880d126a20e405b84af1a9212ac6a381b9000d01f63a1885680f3112c687807901a6112c0588db880f3112c54440538002078406c8d5301b2034c250805317e233c43538d6a80a7036489a80d30ec2000403e8443015601fc03c918700a6259c623809719e5014e250848905b2014c25c8bf280f3122422180ab094201e416f8083076a12e411b408397a62f9c14584ba80ff110c4c78cef18ba025c03f8d6d230e350a03ec0d30ec20364244800114d201f48c3808281b300040f080d301b2112c69d8df307b6038a06cc0d30912112c06c8be111ea34ca06cc4a105b2037406c80e500ad036606c83db1b71039625c8db881c70c9455a40dd955a296425c8a2080cb1ecc87c870909120b7c3e18fab133e01d401b809d12fe0192041ca4b00a629b203fc6550912110c16c84a10e120a2c9eb945f0c2a24d4882880500fe020c04e80552472267c3e640d985be12241a840d383da0002066c71109560fb436280c9019a029e05380d8805b0bdc0164047883a011a063c20d033902f6251863a81731d5c12c40ad83560002055c20d008d028e24688c2813f05742e34097889e046204ac33b055902364be856f0735021689683ba8103042c50b407d94be29bc46c8a1280f3314c02b8c5d11b2318201dc0dd1a1900ce88e88931a0d00c62518489110e12bc1808851223a0052016c30506022f9200fc09701b900768978d10802b015c9518bd88027031c103400f81a62a1a000c01d003e004c0078015005a00c4011800109a204146258d0f1a12075c64e40318a5a008a016c01d003e004c0078015038e00b401985510dd200c40408b628067344468780e104d900c600081c711f6) (ReplayFast.packedGroup 6 0xb600582e9041a0094046812f276201241fc81ed03d20784098841515d618dc01980410532004c00e811b0376036c24a80cb0056037c81e8015005a4a92098c00b05d208341fc81ed03d20784203920f00660a8c06d80b7015700940f681e1008202ac08d8001017a1e9a019c0250082007408d80bd002a03fc019408d825e07b40f484170016050433a808c80930d04024800a825f04c40f681e90932125c097800a826300940f081ed0082001c00a8001003a1c1c16d8315100a201c4cf8037092a092c2fb83ed017904be322812b8aea1d8c0028f7721b204a61c4801e824f129c10a41258c02040c2e590df02430f5c01d40a1804a0282031c29b040220140318806823b23844fe859b14f903169c4823a815702ec05680e7018a13d4012805d115608640f680aa823701ac05d80bf092a166400085e48233039c14380a8822b0004089c2db1dc10446074828300fd030e045828f012502c606180b0821f08249a640c3802a0bdc66a801a8163009403580bb269a44743da88071166030c058884522da02740f080fa818702ec16c802500d612549a687b51166002c88e88070e3e18dc19580c30172190408840c38176002c195814101c20244061832d017e043c04e890303ce03ea088d29d01c1043e2dd83cc80030004969410b800217fa084c0011365041e00084b2800b0004002410580021ca2081c0011b19040600092b881ff000497040fd80024ad207dc001143903e60008c2e81ef00046f540f380023642078c0011b1d03b60008dc481d700045e540e9800232da073c001194103960008cd681c700046c040e180022a4206ec001199103660008d1681a7000460b40d18002373a067c0011ba103360008ba4818f00046c440c580023482061c00114cd02fe0008a768177000452a40b980022a9a058c001154902b60008cfc8157000469540a9800234b2052c00116a502860008bae813b0004502409780022d9204ac0011735024e0008bac811f0004564408b80022b02044c00113e5021e0008ad8810b0004570408380022c72040c001161901fe0008afc80f300044d7407780022ff2038c00117b901b60008c2c80d700045544069800234c2032c0011b25017e35c931680bb0004697405780022c1a02ac001017a0b6c383942d100a267c02c8c210002129c16d8935285a02fc4028807066e43e426d92a880a7000496984950521011e0008b8e808300046d8403d8002367200dc001003500ee0008d76806f0004605403385ee125416c942d032224d2018c0011b65002e000800a804b0004034401f8002352a00ec0011b6900560008d0a801f123476f400780022a12001c2bb1e45000600081e1003e000c003800f00a61b34000801503da00946868d0700ca007421d8047017500960008323230e126c3b4861b0bf61bc432b81a10732013c1ab8064802b007c0018007001e128c0298489000207b400a8d11004a214488e88ab269a1f442008d06802b128c24483231a260054012c03b095d005642788510f66447487388fd0029007e001805301020004029800f000607b49f28497000e122468880251a26033400f884f006200cc068401f8002014c9f28007001e128c24484af003e02a46914033892e214488e88ab0bee4d3423b816f01360d1402a4025891200049f28d11092e128c39b8ce70bf61d7c0d08025193a4d1401884af003e3432018c8510c1a3422012c29f004a18dc33484e10fa2051445487010a5621aa001c007001e014c0008003006e344c0198d1100ba0b9c3838007001e128c24480ad095e00c4427885121f2447400a83010112022c078899f01a60cdc68640338946122400080b9007a244c257803310a1000e001800700a6000401b80411a22015c02ec1ed1225015e0298007001e128c2448001095e213c42890f9223a22ac9a687d1013618dca2984170682344c02a8c9d00ba1a6c05b86c51a110156009808f0056139403d404185da1f2c6894037800e003c24480d3060a02c2001c00711aa003c2518489000e247c25788511156447402980010c8a00dc68887d1269a18dc04d84170f12000c10e8c4a806f128c244891f095e213c3d982ed0b721f2c689808521cd001e0008053000e003c020832307560bdc16c84a3091202b43698315100a201c87c911d21e603cca20803700ea021c3c6800900da1c1c4df40418002078417b82d900a60004056805503da1b4c18a880504c243e414f90f3016e017c02086c500ad017e17b82d9062a201419284a300be1c1c09a899f00b235e202fcd7d07b236ea02bc2f705b20c5440290f9203243ca02ac05300020bb405c803d0f9607a4192805507b22bdc63180771ae501565848d9f00ee31da020c057014a301a003c00103c2001c00782f705b2128c2448001015a01041d5805f06ca01ac0f6875f0da60c54402880721f2447487980f32882015403a8037010e1e343c780090f0a1e4c036406b80020bdc16c8053230e1da4379825c80bf003c0038041064a000417b805303da017c035820d008e0a8c3f98609024901ae04183db11dd017e17b82d900a600048c385c30ed20f34379916b01b602dc34240418082107405582f705b20004192805f03da0c54403911d1b3e4a8c63b4041800207b424482d9064a017c17b8315101a20e46cf843b02a1001e00081e100e2)) (q (ReplayFast.packedGroup 6 0x39c04382f50122004e151800c802300b4003804103de000c005801505f61234008827b0546076c018401185f600362f292a50b1618dc0624007800e00b400a82f700950026459878122da0052001c025003a005400181ef0082078c000802d0e56025c02980a08007000c01e4005804a01740a380f8800700b4008800500160094001806703ce002401d800d0026011a006c05705260122004c02d00220014012800300ce079c006800900ae005c00980f1015a01942a080c6802f025c06680a10126027416c807880270094009942500b9004e03488490b4222bc45987dd0f02004c014811700d9003600d805b00d21254053800d1092168445781150fba004e038806f2191003604b80a5019a189c04e4009801602cc016802500ce0a6496c800b0532004c059800503ce00b433a800901b6032c8f49157068208d4015807b08e20e9c01940098cea0c241008009008604b400c8017001a14c435d857306c20232006c71108ea0b448ad81a9099e15cc04640098cea0c24100823100120034138920909d2018491e8036801b1d1435d857305dd0026298887d0d7615cc79b910906920232001c011000600b4005800503ce187c31080250eba479c01380b3001200dc06d81cb0f5212ac01c4003802200140f3800b005a02cc004802100b6080400980db001a032c09680030055008600580b3214a3d4c9d88128801309ec00d802100d2005400d80091141008607d8071049200260108806800b002c012802d00821d8c031808104f60a6405980d70012013c2ba800500be4362004c0230206172c16c82a902023b8c7d48fbd1fbe3dfc86f8fff100a267c0178075009a04a400487831d01017e7bb807d00be431c86a915725160eca027c33b009d020601680250016010403187630166020402793b122ae0cfc08185cb05de4d4c89c4081804a010403187630aea0014855801500a30a3c06180f700a202e2031c08b01060214028808880b703fc04f8084808708048ab91072225004602d800b005a0044012809924ae034406c809501ba038402180ce80b7002c02d8025005a0204020925701a2025402880e080b7002c012802d03ce016c00a829b02f6015c16c9257062a0344067806301c1016e01681e70016016c040d25701b1016e024801b00d2495c07080d301ba020402d80ec814f012403f80ad01d201dc05f80c700b7129c06082b300b5027e07f8118812303944c680dc803f151c00f407d86fe007a02fc373003d010e24a80428023002c151801080b3010419a81030eb2038a025c72b008d004600a81850022062c14980490082009400e872b008b00b40234011804a026c00883110526012400a8cd500390046008802d0956017c13385f10cd6196c26a86ab01221d5404d802503c61bfc2bb84fd0082007c02580b10242040c8614011815e02cc04887550d56027c02286f10526238c3aa802509561aac2b281e924fe00443a7818928950046020801f0956107403e926d2542048402c810321b6004483a885f1edd027e37f916b015502461b8801f004a1aac0c287010dfa0104292916b0cd604342bf91c3005a21748788124808b00b40f8403987da10c491280c9014d00d60168025006a159c048931903ce13a404f808b0106023c4bb807e806b009401683650b96040c0338045007200d2022c1b301aa05f40224039804a00b403381030b9600e47bf90af02d602d482640398ac6009401681030b96002c1b286cd0dd61bc400880b50476520405785e3069a00e408380b7213100e67938f7b007204147ad40b782ca05ac083900b0bc640c205ac02d02fa4b4400b91e8806b1b347d483531df23e6c0be81711f3e3e8c01a86f1020a3e92055c0ef0736007a051c3d7003d02661898520806f0e6401b801e811b0e54091801e8043125c24a88ab0bee38cc23b802080f30c544028707133e125418e8807223a43e409390fe80e70bd4051403f802a001c01d803f003901be08480ac80d30b6c172809680cf020c04592bb00fd01662e581032141015e4948071060601a202ac06322d9012e2b8927709fa0f3201bc03707120e1c1b78f60807f0b6c0254037816a0e341bb90d0806710e4298402d83da01040f08037000e07a40058057004a00cc0168301002a01e400e803d05b6123c125898d009602f435485e5254a00c401d83f50d56162c31b93090d622102019c01f03c207a40f680250256002c174802d03560154019856d09fe15c4294806f007e047a019c1ed03d206ac0f0802d00160ba4012812b00aa01cc02b82a3008201643af86f10066512c255874f24e210f202cc3c509d20e3a02ac0ef0ada0a8c02b8f3711ee00cc020404b8662168a024c10100e20c0405d4033804a015c00a8001006603e407d82db00aa0a0c18a80eb04b6201a019c00700f2007405e8058805b00b4059800a805b07b40f481e1025e01240168469092e002c174804b01b602dc0cf87e9006619b490780aa8067083424b83f90066013c2058630809700b4005820d092e11a409783f903da07a40f082a30532035c019819f009e098c033804a809f105c4be9175073500b600582e9025e023419f804903da07a40f0802d07da0fd420a8aeb0cc20774999804f01ae3b4c03388ed01320704015938f0a5e01ea027c1bb01b61fa403d8471074e013c4668357045d) (q (ReplayFast.packedGroup 4 0x2634078400b802a0034004c00f0016002414c8015000e009401681e703c6010408185cb0ec6019c02890ae801f002c0048299002a001c00183f9004a00b400781e703c60c4c020810300b2019c01a88af003e1df430780a30075003e00580090532011400a8007004a00b400781030b4205ec05f807700aa0192007c015001b0004001848d0bc9002600480bb00120034003802d001e02fc04e810b109207bc0f188af0082085c07d400f805a00240068003091a001c007804103ce03f408980110b42011a008c0070075003e0068025023a0404089400d804a01aa004c02d0006001c022800d0022002401281030326003c07a80f2801f0104180800e80130094081804100ba02b424682e500121c82008c045001a001c0f7801500360044a3081108023006c25b803a801b01140038003001a07bc0f3801b011e01c4000807701d6123414185a1022500360038025007e0102004c217115d001e012801d005a001c02081e703de000c005800900e2023c24680fb0002043c4c6809b002601b2004c009013600b4034801505ea4bda004c00b005a001c02081ef000612341fc8011002e0a6400c8009017601cc05c400980d21234180800d015200242a94019802a00b40058003091a001c02081ef07f2079c0088017053205ec02b800c802f) (ReplayFast.packedGroup 1 0x940038015008a0004079800303ce253c0204003800e009400080f3005a0012000c045002a001c0018025005a003c00480010016040c2d081ef00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31523 : (runProg 6 (evenMask 217) (s31523,get4 s31523 0) p31523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h72 h76 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7490,(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),(R Z5215 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2152 44),Z5556,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2840,(R Z5979 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z264 14),Z3825,(R Z7626 u64 64),(R u14 Z264 14)⟩,⟨Z1417,(R (R (R Z5285 u39 39) u79 79) u103 103),Z1417,Z1417⟩,⟨(R u109 Z2328 109),Z5634,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,(R Z6446 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4308,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5387,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),(R Z5722 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3103 u108 108),(R (R Z6742 u68 68) u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u88 Z1020 88),Z4553,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u44 Z1832 44),Z5474,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2713 113),(R Z5797 u112 112),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3339,(R Z6878 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,Z7520,(R u65 Z24 65)⟩,⟨Z1329,(R Z5232 u79 79),Z1329,Z1329⟩,⟨(R u44 Z2197 44),(R Z5572 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u88 Z2884 88),(R (R Z6028 u64 64) u68 68),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u14 Z476 14),Z3860,(R Z7707 u104 104),(R u14 Z476 14)⟩,⟨(R u76 Z1453 76),(R Z5301 u79 79),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2385 45),(R (R Z5658 u96 96) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3024,Z6552,Z3024,Z3024⟩⟩,⟨⟨Z923,Z4385,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5412,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z5738 u96 96) u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3182 u64 64),(R Z6797 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4619,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),Z5492,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2754,(R (R Z5820 u39 39) u103 103),Z2754,Z2754⟩,⟨Z3417,(R (R Z7010 u70 70) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3730,(R (R Z7545 u64 64) u104 104),(R u1 Z45 1)⟩,⟨Z1360,(R (R Z5253 u79 79) u112 112),Z1360,Z1360⟩,⟨(R u44 Z2247 44),(R (R Z5590 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2958,(R (R Z6166 u64 64) u71 71),Z2958,Z2958⟩⟩,⟨⟨Z531,Z3886,(R Z7742 u104 104),Z531⟩,⟨(R u93 Z1490 93),(R Z5322 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2501 49),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3046,(R Z6620 u104 104),Z3046,Z3046⟩⟩,⟨⟨Z957,Z4434,Z957,Z957⟩,⟨Z1753,Z5434,Z1753,Z1753⟩,⟨Z2644,(R Z5756 u112 112),Z2644,Z2644⟩,⟨(R Z3235 u64 64),(R (R Z6817 u64 64) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z4642 u39 39) u103 103),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1948,Z5522,Z1948,Z1948⟩,⟨Z2779,(R (R Z5836 u39 39) u103 103),Z2779,Z2779⟩,⟨Z3488,Z7204,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,Z7584,(R u65 Z128 65)⟩,⟨Z1393,(R (R (R Z5269 u39 39) u79 79) u103 103),Z1393,Z1393⟩,⟨(R u45 Z2307 45),Z5616,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2982,(R Z6370 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z688 14),(R (R (R Z4223 u39 39) u79 79) u103 103),(R (R Z7816 u64 64) u104 104),(R u14 Z688 14)⟩,⟨(R u29 Z1507 29),(R (R Z5368 u96 96) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z5704,Z2522,Z2522⟩,⟨(R u44 Z3072 44),Z6684,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z992,(R Z4493 u112 112),Z992,Z992⟩,⟨Z1815,(R Z5457 u96 96),Z1815,Z1815⟩,⟨Z2666,Z5777,Z2666,Z2666⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z6850 u68 68),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z4705 u112 112),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5539 u96 96),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2808 u39 39),Z5858,(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3540,(R Z7291 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7495,(R u1 Z7 1)⟩,⟨(R u93 Z1293 93),(R Z5219 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,(R (R Z5560 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2852,(R Z5992 u68 68),Z2852,Z2852⟩⟩,⟨⟨Z314,Z3830,Z7630,Z314⟩,⟨Z1424,(R (R (R Z5289 u39 39) u79 79) u103 103),Z1424,Z1424⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5643 u112 112),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3005,(R Z6504 u104 104),Z3005,Z3005⟩⟩,⟨⟨Z894,(R Z4326 u96 96),Z894,Z894⟩,⟨(R u93 Z1592 93),(R (R Z5393 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6754 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z4559 u39 39) u103 103),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u44 Z1836 44),Z5480,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2731,(R Z5802 u112 112),Z2731,Z2731⟩,⟨Z3357,(R (R Z6882 u64 64) u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7525,(R u65 Z31 65)⟩,⟨Z1346,(R Z5237 u79 79),Z1346,Z1346⟩,⟨Z2229,Z5576,Z2229,Z2229⟩,⟨(R u49 Z2908 49),(R (R Z6072 u70 70) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3873,Z7720,(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),Z5666,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3030,(R Z6567 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z930,Z4394,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R Z5742 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3200,(R Z6803 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z1091,(R (R Z4625 u39 39) u103 103),Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z5498,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2762,(R (R Z5824 u39 39) u103 103),Z2762,Z2762⟩,⟨Z3430,(R (R Z7030 u64 64) u70 70),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3739,Z7557,(R (R Z87 u68 68) u70 70)⟩,⟨Z1370,(R Z5257 u79 79),Z1370,Z1370⟩,⟨(R u44 Z2256 44),(R Z5599 u96 96),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2964,Z6212,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z3943 u39 39) u103 103),Z7761,(R u76 Z542 76)⟩,⟨(R u93 Z1495 93),(R Z5335 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R Z5688 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3050,(R (R Z6628 u64 64) u104 104),Z3050,Z3050⟩⟩,⟨⟨Z967,Z4442,Z967,Z967⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨Z2648,(R (R Z5762 u39 39) u103 103),Z2648,Z2648⟩,⟨Z3259,(R Z6833 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z1164,(R Z4653 u112 112),Z1164,Z1164⟩,⟨(R Z1971 u104 104),Z5526,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2783,Z5841,Z2783,Z2783⟩,⟨Z3498,Z7217,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3793,Z7588,(R (R Z162 u8 8) u12 12)⟩,⟨Z1401,(R Z5273 u79 79),Z1401,Z1401⟩,⟨(R u109 Z2315 109),Z5621,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,(R Z6398 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4246 u79 79),(R Z7847 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5375,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R Z5710 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3082,Z6704,Z3082,Z3082⟩⟩,⟨⟨Z999,(R Z4518 u96 96),Z999,Z999⟩,⟨(R u44 Z1820 44),(R Z5461 u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2672,(R Z5781 u112 112),Z2672,Z2672⟩,⟨Z3319,(R Z6854 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4722,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u45 Z2084 45),(R (R Z5543 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,(R Z5864 u112 112),Z2817,Z2817⟩,⟨Z3566,(R Z7312 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,Z7499,(R u1 Z15 1)⟩,⟨Z1315,(R (R Z5224 u79 79) u96 96),Z1315,Z1315⟩,⟨(R Z2183 u108 108),(R (R Z5564 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2867,(R Z6008 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z406,Z3848,Z7695,Z406⟩,⟨(R Z1437 u12 12),(R (R Z5293 u79 79) u112 112),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2337 45),Z5647,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3011,Z6520,Z3011,Z3011⟩⟩,⟨⟨Z900,(R Z4349 u112 112),Z900,Z900⟩,⟨(R (R Z1628 u24 24) u64 64),Z5401,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6763 u64 64) u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1042,Z4578,Z1042,Z1042⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5484 u39 39) u103 103),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2742,(R Z5809 u112 112),Z2742,Z2742⟩,⟨Z3375,(R Z6953 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7534,(R u1 Z37 1)⟩,⟨Z1351,(R Z5243 u79 79),Z1351,Z1351⟩,⟨(R Z2236 u108 108),(R Z5580 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2933 113),(R Z6092 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3878,Z7727,(R u76 Z500 76)⟩,⟨(R u29 Z1476 29),(R Z5309 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2490 49),Z5670,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3034,Z6584,Z3034,Z3034⟩⟩,⟨⟨Z934,Z4409,Z934,Z934⟩,⟨Z1733,Z5424,Z1733,Z1733⟩,⟨(R u113 Z2614 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3207,(R Z6808 u68 68),Z3207,Z3207⟩⟩,⟨⟨Z1112,(R (R (R Z4630 u39 39) u103 103) u112 112),Z1112,Z1112⟩,⟨Z1930,(R Z5502 u112 112),Z1930,Z1930⟩,⟨Z2770,(R (R (R Z5828 u39 39) u103 103) u112 112),Z2770,Z2770⟩,⟨Z3455,(R Z7090 u71 71),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7563 u64 64),(R u1 Z91 1)⟩,⟨Z1381,(R (R Z5261 u79 79) u96 96),Z1381,Z1381⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5606 u96 96),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2969,Z6260,Z2969,Z2969⟩⟩,⟨⟨(R Z564 u79 79),(R Z4194 u79 79),(R Z7770 u104 104),(R Z564 u79 79)⟩,⟨(R u93 Z1499 93),(R Z5347 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z5694,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u44 Z3055 44),Z6668,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z980,Z4462,Z980,Z980⟩,⟨(R Z1787 u39 39),Z5447,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2652,(R (R Z5766 u39 39) u103 103),Z2652,Z2652⟩,⟨Z3291,(R Z6837 u68 68),Z3291,Z3291⟩⟩,⟨⟨(R Z1170 u24 24),Z4666,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1975 u70 70),Z5531,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2787,(R Z5846 u112 112),Z2787,Z2787⟩,⟨Z3506,Z7238,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3800,Z7602,(R (R Z166 u8 8) u12 12)⟩,⟨Z1408,(R (R (R Z5277 u39 39) u79 79) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,Z6416,Z2990,Z2990⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4280,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨(R u49 Z2530 49),(R Z5714 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3089,(R Z6711 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z1009,(R (R (R Z4523 u39 39) u96 96) u103 103),Z1009,Z1009⟩,⟨Z1824,Z5466,Z1824,Z1824⟩,⟨Z2677,Z5788,Z2677,Z2677⟩,⟨Z3324,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R u88 Z1249 88) u96 96),(R (R Z5197 u79 79) u96 96),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u109 Z2116 109),Z5548,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2828,Z5869,Z2828,Z2828⟩,⟨Z3575,Z7323,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7514 u104 104),(R u65 Z20 65)⟩,⟨Z1322,(R Z5228 u79 79),Z1322,Z1322⟩,⟨Z2187,Z5568,Z2187,Z2187⟩,⟨(R u88 Z2875 88),(R Z6020 u68 68),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z455,Z3854,Z7700,Z455⟩,⟨(R u76 Z1442 76),(R Z5297 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2361 109),(R Z5653 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3020,(R Z6532 u64 64),Z3020,Z3020⟩⟩,⟨⟨Z907,Z4361,Z907,Z907⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5408 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R Z5734 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3175,(R Z6770 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4590 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5488,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2748,Z5813,Z2748,Z2748⟩,⟨Z3385,(R (R Z6970 u64 64) u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7541 u104 104),(R u1 Z41 1)⟩,⟨Z1356,(R Z5249 u79 79),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z5584,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2947,(R Z6132 u71 71),Z2947,Z2947⟩⟩,⟨⟨Z524,Z3882,(R Z7731 u64 64),Z524⟩,⟨(R u93 Z1485 93),Z5317,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),Z5676,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3042,(R Z6600 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z944,(R Z4426 u96 96),Z944,Z944⟩,⟨Z1737,Z5429,Z1737,Z1737⟩,⟨Z2626,(R Z5750 u96 96),Z2626,Z2626⟩,⟨Z3228,(R Z6813 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4637 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1940,Z5507,Z1940,Z1940⟩,⟨Z2775,(R (R Z5832 u39 39) u103 103),Z2775,Z2775⟩,⟨Z3462,(R (R Z7127 u64 64) u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,Z7579,(R u1 Z101 1)⟩,⟨Z1385,(R (R Z5265 u79 79) u96 96),Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z5611,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,Z6288,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4206 u79 79),(R (R Z7807 u64 64) u104 104),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5358 u112 112),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2516 113),(R Z5700 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u44 Z3062 44),Z6676,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z986,Z4467,Z986,Z986⟩,⟨Z1800,Z5453,Z1800,Z1800⟩,⟨Z2660,Z5770,Z2660,Z2660⟩,⟨(R Z3311 u112 112),(R Z6842 u68 68),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u88 Z1179 88),(R Z4693 u112 112),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2044,(R Z5535 u96 96),Z2044,Z2044⟩,⟨Z2794,Z5852,Z2794,Z2794⟩,⟨Z3527,Z7246,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3818,Z7618,(R u1 Z206 1)⟩,⟨Z1412,(R Z5281 u79 79),Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R (R Z5629 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z6432,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4288,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5383,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R Z5718 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3099 u108 108),(R (R Z6726 u68 68) u70 70),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4543 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,Z5470,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3331,(R Z6874 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u29 Z1261 29),(R (R Z5211 u79 79) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,Z5552,Z2136,Z2136⟩,⟨(R Z2836 u103 103),(R Z5968 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3586,(R Z7361 u64 64),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7491,(R u1 Z4 1)⟩,⟨(R u93 Z1286 93),(R Z5216 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5557,Z2156,Z2156⟩,⟨Z2841,(R Z5980 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z265 14),Z3826,Z7627,(R u14 Z265 14)⟩,⟨Z1418,(R (R (R Z5286 u39 39) u79 79) u103 103),Z1418,Z1418⟩,⟨(R u45 Z2330 45),Z5637,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,(R Z6448 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4311,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5388,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),(R Z5723 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3104 u108 108),(R (R Z6743 u68 68) u71 71),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u88 Z1022 88),Z4556,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u44 Z1833 44),(R Z5476 u112 112),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2714 113),Z5798,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3351,(R Z6879 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7521 u64 64),(R u65 Z26 65)⟩,⟨Z1330,(R Z5233 u79 79),Z1330,Z1330⟩,⟨(R u44 Z2198 44),Z5573,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2887 u104 104),(R Z6036 u70 70),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u14 Z477 14),Z3861,(R Z7709 u104 104),(R u14 Z477 14)⟩,⟨(R u76 Z1455 76),(R Z5302 u79 79),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2386 45),(R Z5659 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3026,Z6556,Z3026,Z3026⟩⟩,⟨⟨Z924,Z4386,Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5413,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z5739 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3183,(R (R Z6798 u68 68) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4621 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5493,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2756,(R (R Z5821 u39 39) u103 103),Z2756,Z2756⟩,⟨Z3422,(R Z7022 u70 70),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,Z7552,(R u65 Z69 65)⟩,⟨Z1362,(R Z5254 u79 79),Z1362,Z1362⟩,⟨(R u44 Z2248 44),(R Z5593 u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2959,Z6184,Z2959,Z2959⟩⟩,⟨⟨(R Z533 u12 12),Z3911,(R Z7743 u104 104),(R Z533 u12 12)⟩,⟨(R u93 Z1491 93),Z5325,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),(R (R Z5683 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3047,(R Z6624 u104 104),Z3047,Z3047⟩⟩,⟨⟨Z959,(R (R Z4437 u39 39) u103 103),Z959,Z959⟩,⟨Z1755,(R (R Z5435 u39 39) u103 103),Z1755,Z1755⟩,⟨Z2645,Z5757,Z2645,Z2645⟩,⟨Z3242,(R Z6829 u68 68),Z3242,Z3242⟩⟩,⟨⟨Z1148,(R (R Z4643 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1949,Z5523,Z1949,Z1949⟩,⟨Z2780,(R (R Z5837 u39 39) u103 103),Z2780,Z2780⟩,⟨Z3489,(R Z7207 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7585,(R u65 Z129 65)⟩,⟨Z1394,(R Z5270 u79 79),Z1394,Z1394⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5617 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2983,(R Z6372 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z689 14),(R Z4226 u79 79),Z7835,(R u14 Z689 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5369 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),Z5705,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3074 u64 64),(R Z6687 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z993,(R Z4494 u112 112),Z993,Z993⟩,⟨(R Z1817 u103 103),(R Z5458 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2668,Z5778,Z2668,Z2668⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6851 u68 68),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z4706 u112 112),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5540 u96 96),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2809,Z5859,Z2809,Z2809⟩,⟨Z3559,Z7307,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,Z7496,(R u1 Z9 1)⟩,⟨Z1304,(R Z5220 u79 79),Z1304,Z1304⟩,⟨Z2179,(R (R (R Z5561 u39 39) u103 103) u112 112),Z2179,Z2179⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z5996 u68 68),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z317,Z3835,Z7688,Z317⟩,⟨Z1426,(R (R (R Z5290 u39 39) u79 79) u103 103),Z1426,Z1426⟩,⟨(R u45 Z2334 45),(R Z5644 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3006,Z6510,Z3006,Z3006⟩⟩,⟨⟨Z896,(R (R Z4337 u39 39) u103 103),Z896,Z896⟩,⟨(R u93 Z1594 93),(R (R Z5395 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6755 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1030,(R (R Z4560 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1837,(R (R Z5481 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2734,Z5803,Z2734,Z2734⟩,⟨Z3359,(R Z6946 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R Z7530 u64 64),(R u65 Z34 65)⟩,⟨Z1347,(R (R (R Z5239 u39 39) u79 79) u103 103),Z1347,Z1347⟩,⟨Z2232,(R Z5577 u112 112),Z2232,Z2232⟩,⟨Z2916,(R Z6080 u70 70),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z489 76),Z3874,(R Z7722 u64 64),(R u76 Z489 76)⟩,⟨(R u29 Z1472 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),(R Z5667 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3031,(R Z6568 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z931,Z4397,Z931,Z931⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3201,(R Z6804 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z1095,(R (R Z4626 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1924,(R Z5499 u112 112),Z1924,Z1924⟩,⟨Z2763,(R (R Z5825 u39 39) u103 103),Z2763,Z2763⟩,⟨Z3451,(R Z7084 u71 71),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7559,Z88⟩,⟨Z1374,(R (R Z5258 u79 79) u96 96),Z1374,Z1374⟩,⟨(R u44 Z2259 44),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2965,Z6244,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z546 76),Z3947,(R Z7762 u64 64),(R u76 Z546 76)⟩,⟨(R u93 Z1496 93),Z5338,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z5689,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3051,Z6656,Z3051,Z3051⟩⟩,⟨⟨Z970,Z4446,Z970,Z970⟩,⟨Z1762,(R Z5443 u96 96),Z1762,Z1762⟩,⟨Z2649,(R (R (R Z5763 u39 39) u103 103) u112 112),Z2649,Z2649⟩,⟨Z3260,(R Z6834 u68 68),Z3260,Z3260⟩⟩,⟨⟨Z1165,(R Z4654 u112 112),Z1165,Z1165⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5527 u112 112),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2784,(R Z5843 u112 112),Z2784,Z2784⟩,⟨Z3500,Z7218,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3794,Z7593,(R (R Z163 u8 8) u12 12)⟩,⟨Z1404,(R Z5274 u79 79),Z1404,Z1404⟩,⟨(R u109 Z2316 109),Z5622,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,Z6406,Z2987,Z2987⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4257,(R Z7848 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1533 93),Z5376,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),(R Z5711 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3083,(R Z6706 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1003,(R Z4519 u96 96),Z1003,Z1003⟩,⟨Z1821,(R Z5462 u96 96),Z1821,Z1821⟩,⟨Z2674,Z5783,Z2674,Z2674⟩,⟨Z3320,(R (R Z6855 u64 64) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u88 Z1240 88),Z4727,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2089 45),Z5545,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2818,(R Z5866 u112 112),Z2818,Z2818⟩,⟨Z3569,Z7314,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z7500 u64 64),(R u1 Z16 1)⟩,⟨Z1316,(R Z5225 u79 79),Z1316,Z1316⟩,⟨(R Z2184 u108 108),(R (R Z5565 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u88 Z2870 88),(R Z6012 u68 68),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3849,(R Z7696 u64 64),(R u1 Z408 1)⟩,⟨(R Z1438 u12 12),(R Z5294 u79 79),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5648,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3012,Z6524,Z3012,Z3012⟩⟩,⟨⟨Z901,(R Z4350 u112 112),Z901,Z901⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5403 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6765 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4585,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z5485 u39 39) u103 103),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2743,(R Z5810 u112 112),Z2743,Z2743⟩,⟨Z3380,(R Z6954 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7537,(R u1 Z38 1)⟩,⟨Z1353,(R Z5246 u79 79),Z1353,Z1353⟩,⟨(R Z2237 u108 108),Z5581,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z6098 u64 64) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z501 76),Z3879,Z7728,(R u76 Z501 76)⟩,⟨(R u29 Z1477 29),(R Z5310 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z5671,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3035,Z6588,Z3035,Z3035⟩⟩,⟨⟨Z936,Z4413,Z936,Z936⟩,⟨Z1734,Z5425,Z1734,Z1734⟩,⟨(R u113 Z2615 113),(R Z5747 u96 96),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3208,(R Z6809 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z1114,(R (R (R Z4631 u39 39) u103 103) u112 112),Z1114,Z1114⟩,⟨Z1936,Z5503,Z1936,Z1936⟩,⟨Z2771,(R (R (R Z5829 u39 39) u103 103) u112 112),Z2771,Z2771⟩,⟨Z3456,(R Z7092 u71 71),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7565 u64 64),(R u1 Z92 1)⟩,⟨Z1382,(R (R Z5262 u79 79) u96 96),Z1382,Z1382⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5608,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2970,(R Z6264 u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4197 u79 79),(R (R Z7775 u64 64) u104 104),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1500,Z5348,Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z5697,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3056,(R Z6670 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z983,Z4463,Z983,Z983⟩,⟨(R Z1788 u39 39),(R Z5449 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2653,(R (R Z5767 u39 39) u103 103),Z2653,Z2653⟩,⟨Z3292,(R (R Z6838 u64 64) u68 68),Z3292,Z3292⟩⟩,⟨⟨(R Z1171 u24 24),Z4671,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5532 u96 96),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2789,Z5847,Z2789,Z2789⟩,⟨Z3512,Z7239,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3801,Z7603,(R (R Z167 u8 8) u12 12)⟩,⟨Z1409,(R Z5278 u79 79),Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,(R Z6420 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4282 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5380,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),(R Z5715 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3091,(R Z6712 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4527 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨Z2678,(R (R Z5789 u39 39) u103 103),Z2678,Z2678⟩,⟨Z3325,(R Z6869 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z1254,(R (R Z5203 u79 79) u112 112),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5549,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z5870,Z2831,Z2831⟩,⟨Z3581,Z7343,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7516,(R u65 Z21 65)⟩,⟨Z1323,(R Z5229 u79 79),Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z5569,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2877,(R Z6024 u68 68),Z2877,Z2877⟩⟩,⟨⟨Z459,Z3855,Z7701,Z459⟩,⟨Z1443,(R (R Z5298 u79 79) u112 112),Z1443,Z1443⟩,⟨(R u109 Z2363 109),(R Z5654 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3021,Z6536,Z3021,Z3021⟩⟩,⟨⟨Z908,Z4367,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5409 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z5735 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3176,(R (R Z6778 u64 64) u68 68),Z3176,Z3176⟩⟩,⟨⟨Z1065,(R (R Z4592 u39 39) u103 103),Z1065,Z1065⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z5489 u112 112),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2749,(R (R Z5817 u39 39) u103 103),Z2749,Z2749⟩,⟨Z3390,(R Z6987 u70 70),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R Z7542 u104 104),(R u1 Z42 1)⟩,⟨Z1357,(R (R (R Z5250 u39 39) u79 79) u103 103),Z1357,Z1357⟩,⟨(R u44 Z2243 44),Z5585,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2949,(R Z6136 u71 71),Z2949,Z2949⟩⟩,⟨⟨Z525,Z3883,(R Z7733 u104 104),Z525⟩,⟨(R u93 Z1486 93),Z5318,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z5677,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3043,(R Z6608 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z953,(R Z4427 u96 96),Z953,Z953⟩,⟨Z1749,Z5430,Z1749,Z1749⟩,⟨Z2628,(R Z5751 u96 96),Z2628,Z2628⟩,⟨Z3229,(R Z6814 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z4638 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1941,(R (R Z5513 u39 39) u103 103),Z1941,Z1941⟩,⟨Z2776,(R (R Z5833 u39 39) u103 103),Z2776,Z2776⟩,⟨Z3463,(R Z7165 u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R Z7580 u104 104),(R u1 Z102 1)⟩,⟨Z1388,(R (R Z5266 u79 79) u96 96),Z1388,Z1388⟩,⟨(R u45 Z2300 45),(R Z5612 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,(R Z6292 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4211 u79 79) u96 96),(R Z7809 u104 104),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u29 Z1504 29),Z5359,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R Z5701 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u44 Z3066 44),Z6680,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z988,(R Z4469 u96 96),Z988,Z988⟩,⟨(R Z1812 u103 103),(R Z5454 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2662,Z5772,Z2662,Z2662⟩,⟨(R Z3312 u96 96),(R Z6843 u68 68),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u88 Z1181 88),(R Z4697 u112 112),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2047,(R Z5536 u96 96),Z2047,Z2047⟩,⟨Z2796,(R Z5854 u112 112),Z2796,Z2796⟩,⟨Z3528,(R (R Z7271 u64 64) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3820,Z7620,(R (R Z244 u70 70) u71 71)⟩,⟨Z1413,(R Z5282 u79 79),Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2995,Z6436,Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4300,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5384,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R Z5719 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3100,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4546 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u44 Z1829 44),Z5471,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2688 49),(R (R Z5793 u39 39) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3333,(R Z6875 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1266 29),(R Z5212 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2139 44),Z5553,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2837 u103 103),(R Z5974 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3589,(R (R Z7376 u64 64) u104 104),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7492,(R u1 Z5 1)⟩,⟨(R u93 Z1287 93),(R (R Z5217 u79 79) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z5558,Z2161,Z2161⟩,⟨Z2843,(R Z5986 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u14 Z267 14),Z3827,Z7628,(R u14 Z267 14)⟩,⟨Z1420,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),Z1420,Z1420⟩,⟨(R u45 Z2331 45),(R Z5638 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3000,Z6496,Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5389,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),(R Z5724 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3105,(R Z6751 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z1024,(R (R Z4557 u39 39) u103 103),Z1024,Z1024⟩,⟨Z1834,Z5478,Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z5800,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3352,(R (R Z6880 u64 64) u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7522,(R u65 Z27 65)⟩,⟨Z1333,(R Z5234 u79 79),Z1333,Z1333⟩,⟨(R u44 Z2199 44),Z5574,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2893,(R Z6052 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z478 14),Z3866,(R (R Z7711 u64 64) u104 104),(R u14 Z478 14)⟩,⟨(R u76 Z1459 76),(R (R Z5303 u79 79) u112 112),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2394 45),(R Z5660 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3028,Z6564,Z3028,Z3028⟩⟩,⟨⟨Z926,(R (R Z4390 u39 39) u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5414,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z5740 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3195,(R Z6800 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4622 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z5494 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R (R Z5822 u39 39) u103 103),Z2757,Z2757⟩,⟨Z3424,(R Z7028 u70 70),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7555,(R u65 Z70 65)⟩,⟨Z1368,(R Z5255 u79 79),Z1368,Z1368⟩,⟨(R u44 Z2253 44),Z5594,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2961,Z6192,Z2961,Z2961⟩⟩,⟨⟨(R Z536 u12 12),Z3923,(R (R Z7747 u64 64) u104 104),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5329 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R (R Z5684 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3048,(R (R Z6626 u64 64) u104 104),Z3048,Z3048⟩⟩,⟨⟨Z960,(R (R Z4438 u39 39) u103 103),Z960,Z960⟩,⟨Z1756,(R Z5438 u112 112),Z1756,Z1756⟩,⟨Z2646,Z5759,Z2646,Z2646⟩,⟨Z3243,(R Z6830 u68 68),Z3243,Z3243⟩⟩,⟨⟨Z1160,(R (R Z4646 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1956,(R (R Z5524 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2781,(R Z5838 u112 112),Z2781,Z2781⟩,⟨Z3493,(R Z7214 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7586,(R u65 Z130 65)⟩,⟨Z1395,(R Z5271 u79 79),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z5619,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,Z6378,Z2984,Z2984⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4234 u79 79) u112 112),Z7844,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5373,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R Z5708 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3079,Z6696,Z3079,Z3079⟩⟩,⟨⟨Z997,Z4506,Z997,Z997⟩,⟨Z1818,(R (R Z5459 u96 96) u112 112),Z1818,Z1818⟩,⟨Z2669,(R Z5779 u112 112),Z2669,Z2669⟩,⟨Z3317,(R Z6852 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u88 Z1234 88),Z4717,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R Z2056 u8 8),(R Z5541 u96 96),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2810 u39 39),Z5860,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3563,Z7309,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,Z7497,(R u1 Z11 1)⟩,⟨Z1307,(R Z5221 u79 79),Z1307,Z1307⟩,⟨Z2180,(R (R Z5562 u39 39) u103 103),Z2180,Z2180⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6000 u68 68) u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3843,Z7691,(R (R Z322 u8 8) u39 39)⟩,⟨Z1428,(R (R (R Z5291 u39 39) u79 79) u103 103),Z1428,Z1428⟩,⟨(R u45 Z2335 45),(R Z5645 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3008,Z6512,Z3008,Z3008⟩⟩,⟨⟨Z897,(R (R Z4338 u39 39) u103 103),Z897,Z897⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5398 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2574,(R (R (R Z5728 u39 39) u96 96) u103 103),Z2574,Z2574⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6761 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u88 Z1033 88),Z4562,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 Z1838 44),(R (R Z5482 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2736,(R Z5807 u112 112),Z2736,Z2736⟩,⟨Z3372,(R Z6948 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z7531 u104 104),Z35⟩,⟨Z1348,(R Z5241 u79 79),Z1348,Z1348⟩,⟨Z2233,(R Z5578 u112 112),Z2233,Z2233⟩,⟨(R u113 Z2921 113),(R Z6084 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,Z3875,Z7725,Z495⟩,⟨(R u29 Z1473 29),(R Z5307 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5668,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3032,(R Z6572 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z932,(R Z4401 u112 112),Z932,Z932⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨(R u113 Z2612 113),(R (R Z5744 u96 96) u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3205,(R (R Z6805 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨Z1101,(R (R Z4627 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1927,(R Z5500 u112 112),Z1927,Z1927⟩,⟨Z2768,(R (R Z5826 u39 39) u103 103),Z2768,Z2768⟩,⟨Z3452,(R (R Z7087 u71 71) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7560 u64 64),(R u1 Z89 1)⟩,⟨Z1376,(R (R Z5259 u79 79) u96 96),Z1376,Z1376⟩,⟨(R u44 Z2263 44),(R (R Z5603 u96 96) u112 112),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2967,Z6252,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z547 76),Z3951,Z7763,(R u76 Z547 76)⟩,⟨(R u93 Z1497 93),Z5342,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z5691,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3052,Z6660,Z3052,Z3052⟩⟩,⟨⟨Z971,(R Z4450 u112 112),Z971,Z971⟩,⟨Z1763,Z5444,Z1763,Z1763⟩,⟨Z2650,(R (R Z5764 u39 39) u103 103),Z2650,Z2650⟩,⟨Z3261,(R Z6835 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z1167,Z4657,Z1167,Z1167⟩,⟨(R (R Z1973 u70 70) u104 104),Z5528,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2785,(R Z5844 u112 112),Z2785,Z2785⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3797,Z7594,(R Z164 u8 8)⟩,⟨Z1406,(R Z5275 u79 79),Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z5623,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2988,Z6408,Z2988,Z2988⟩⟩,⟨⟨Z742,Z4266,Z742,Z742⟩,⟨(R u93 Z1535 93),(R Z5377 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),(R (R Z5712 u96 96) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3085,(R Z6707 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z1004,(R (R (R Z4521 u39 39) u96 96) u103 103),Z1004,Z1004⟩,⟨Z1822,(R Z5463 u96 96),Z1822,Z1822⟩,⟨Z2675,Z5784,Z2675,Z2675⟩,⟨Z3321,(R (R Z6857 u68 68) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5194 u79 79),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2110 109),(R Z5546 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2820,(R Z5867 u112 112),Z2820,Z2820⟩,⟨Z3572,Z7318,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7512,(R u1 Z18 1)⟩,⟨Z1317,(R Z5226 u79 79),Z1317,Z1317⟩,⟨(R Z2185 u108 108),Z5566,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2871,(R Z6015 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),Z3850,(R Z7697 u104 104),(R u1 Z414 1)⟩,⟨(R Z1439 u12 12),(R Z5295 u79 79),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5649,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3016,Z6528,Z3016,Z3016⟩⟩,⟨⟨Z902,Z4354,Z902,Z902⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5404,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),(R Z5732 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6766 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1050 29),Z4587,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5486 u39 39) u103 103),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2745,Z5811,Z2745,Z2745⟩,⟨Z3382,(R Z6960 u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7538 u64 64),(R u1 Z39 1)⟩,⟨Z1354,(R (R Z5247 u79 79) u96 96),Z1354,Z1354⟩,⟨(R Z2238 u108 108),Z5582,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2942,(R (R Z6100 u64 64) u70 70),Z2942,Z2942⟩⟩,⟨⟨(R Z510 u78 78),Z3880,(R Z7729 u64 64),(R Z510 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5311 u79 79),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2493 49),(R (R Z5672 u39 39) u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3037,Z6592,Z3037,Z3037⟩⟩,⟨⟨Z941,Z4422,Z941,Z941⟩,⟨Z1735,(R Z5426 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R Z5748 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3209,(R (R Z6810 u68 68) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4634 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,Z5505,Z1937,Z1937⟩,⟨Z2772,(R (R (R Z5830 u39 39) u103 103) u112 112),Z2772,Z2772⟩,⟨Z3458,(R (R Z7094 u64 64) u71 71),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R Z7566 u64 64),(R u1 Z99 1)⟩,⟨Z1383,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1383,Z1383⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5609 u39 39) u103 103),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2972,Z6272,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z594 76),(R Z4198 u79 79),(R Z7786 u64 64),(R u76 Z594 76)⟩,⟨(R u29 Z1501 29),(R Z5352 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R Z5698 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u44 Z3060 44),(R Z6672 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z984,Z4465,Z984,Z984⟩,⟨Z1789,Z5451,Z1789,Z1789⟩,⟨Z2654,Z5768,Z2654,Z2654⟩,⟨Z3295,(R Z6839 u68 68),Z3295,Z3295⟩⟩,⟨⟨(R Z1173 u24 24),(R Z4674 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2041,(R Z5533 u96 96),Z2041,Z2041⟩,⟨Z2791,Z5848,Z2791,Z2791⟩,⟨Z3517,Z7243,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3811,(R Z7607 u104 104),(R u1 Z195 1)⟩,⟨Z1410,(R Z5279 u79 79),Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,Z6426,Z2992,Z2992⟩⟩,⟨⟨Z830,(R (R Z4284 u39 39) u103 103),Z830,Z830⟩,⟨(R u29 Z1555 29),Z5381,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),(R Z5716 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3093,(R (R Z6717 u68 68) u70 70),Z3093,Z3093⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4529 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u44 Z1826 44),(R Z5468 u112 112),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2679,(R (R Z5790 u39 39) u103 103),Z2679,Z2679⟩,⟨Z3326,(R Z6871 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1255 29),(R Z5205 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5550,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2834 u103 103),(R (R Z5956 u68 68) u70 70),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3582,Z7350,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7517,(R u65 Z22 65)⟩,⟨Z1327,(R (R Z5230 u79 79) u112 112),Z1327,Z1327⟩,⟨Z2189,Z5570,Z2189,Z2189⟩,⟨(R u88 Z2879 88),(R (R Z6026 u64 64) u68 68),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u14 Z465 14),Z3856,Z7702,(R u14 Z465 14)⟩,⟨(R u76 Z1447 76),(R Z5299 u79 79),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2382,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2382,Z2382⟩,⟨Z3022,(R Z6540 u104 104),Z3022,Z3022⟩⟩,⟨⟨Z920,Z4373,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5410 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z5736 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3180 u64 64),(R Z6793 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4593,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5490,Z1871,Z1871⟩,⟨Z2750,(R (R (R Z5818 u39 39) u103 103) u112 112),Z2750,Z2750⟩,⟨Z3412,(R (R Z6991 u64 64) u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,(R Z7543 u104 104),(R u1 Z43 1)⟩,⟨Z1358,(R Z5251 u79 79),Z1358,Z1358⟩,⟨(R u44 Z2244 44),Z5588,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2950,(R Z6148 u71 71),Z2950,Z2950⟩⟩,⟨⟨Z529,Z3884,Z7735,Z529⟩,⟨(R u93 Z1487 93),(R (R Z5319 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2498 49),(R (R Z5680 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3044,(R Z6612 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z954,Z4429,Z954,Z954⟩,⟨Z1751,(R Z5432 u96 96),Z1751,Z1751⟩,⟨Z2633,(R (R Z5753 u39 39) u103 103),Z2633,Z2633⟩,⟨(R Z3233 u64 64),(R Z6815 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z4639 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1943,(R Z5516 u112 112),Z1943,Z1943⟩,⟨Z2777,(R (R Z5834 u39 39) u103 103),Z2777,Z2777⟩,⟨Z3465,(R (R Z7166 u64 64) u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,Z7582,(R u1 Z103 1)⟩,⟨Z1390,(R (R Z5267 u79 79) u96 96),Z1390,Z1390⟩,⟨(R u45 Z2303 45),Z5613,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2978,Z6350,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4217 u79 79),(R Z7810 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5363 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z5702,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3067,Z6682,Z3067,Z3067⟩⟩,⟨⟨Z989,(R (R Z4482 u39 39) u103 103),Z989,Z989⟩,⟨(R Z1813 u103 103),(R Z5455 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2663,(R Z5774 u112 112),Z2663,Z2663⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z6847 u64 64) u68 68),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R Z1200 u71 71),(R Z4698 u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5537 u96 96) u112 112),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2802,(R Z5856 u112 112),Z2802,Z2802⟩,⟨Z3531,Z7285,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3823,(R Z7622 u64 64),(R u14 Z255 14)⟩,⟨Z1414,(R Z5283 u79 79),Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,Z6440,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4302,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5385 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),(R (R Z5720 u96 96) u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3101 u108 108),(R (R Z6734 u68 68) u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z1017,(R Z4547 u96 96),Z1017,Z1017⟩,⟨Z1830,Z5472,Z1830,Z1830⟩,⟨Z2705,(R (R Z5794 u39 39) u103 103),Z2705,Z2705⟩,⟨Z3335,(R Z6876 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u29 Z1267 29),(R Z5213 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2150 44),(R Z5554 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2838 u103 103),(R Z5975 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3591,Z7390,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7493 u104 104),(R u1 Z6 1)⟩,⟨(R u93 Z1292 93),(R Z5218 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,(R (R Z5559 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2846,(R Z5988 u68 68),Z2846,Z2846⟩⟩,⟨⟨(R Z270 u8 8),Z3829,(R Z7629 u64 64),(R Z270 u8 8)⟩,⟨Z1422,(R (R (R Z5288 u39 39) u79 79) u103 103),Z1422,Z1422⟩,⟨(R u45 Z2332 45),Z5639,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3003,Z6500,Z3003,Z3003⟩⟩,⟨⟨Z883,(R Z4325 u96 96),Z883,Z883⟩,⟨(R u93 Z1590 93),(R (R (R Z5392 u39 39) u103 103) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6753 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1026 88),(R (R Z4558 u39 39) u103 103),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u44 Z1835 44),Z5479,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2720 113),Z5801,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3355,(R Z6881 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7523 u104 104),(R u65 Z29 65)⟩,⟨Z1344,(R (R Z5236 u79 79) u96 96),Z1344,Z1344⟩,⟨Z2209,Z5575,Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R Z6064 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3868,Z7718,(R Z483 u12 12)⟩,⟨(R Z1461 u96 96),(R (R Z5304 u79 79) u112 112),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u45 Z2395 45),(R (R Z5664 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3029,(R Z6566 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z927,Z4393,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R Z5741 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3197,(R Z6801 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4623 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z5497,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2759,(R (R (R Z5823 u39 39) u103 103) u112 112),Z2759,Z2759⟩,⟨Z3427,(R Z7029 u70 70),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7556 u64 64),(R u65 Z71 65)⟩,⟨Z1369,(R Z5256 u79 79),Z1369,Z1369⟩,⟨(R u44 Z2254 44),(R Z5598 u96 96),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2962,(R Z6204 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z541 76),Z3927,(R Z7758 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),Z5333,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R (R Z5686 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3049,(R (R Z6627 u64 64) u104 104),Z3049,Z3049⟩⟩,⟨⟨Z962,(R (R Z4439 u39 39) u103 103),Z962,Z962⟩,⟨Z1759,Z5439,Z1759,Z1759⟩,⟨Z2647,(R (R Z5761 u39 39) u103 103),Z2647,Z2647⟩,⟨Z3258,(R (R Z6831 u68 68) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z1161,(R (R Z4647 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1967,Z5525,Z1967,Z1967⟩,⟨Z2782,Z5839,Z2782,Z2782⟩,⟨Z3495,Z7216,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3783,(R Z7587 u64 64),(R (R Z139 u68 68) u71 71)⟩,⟨Z1396,(R (R Z5272 u79 79) u112 112),Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z5620 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,Z6387,Z2985,Z2985⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4242 u79 79),Z7846,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5374 u39 39) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3080,(R Z6698 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z998,(R Z4513 u96 96),Z998,Z998⟩,⟨Z1819,(R Z5460 u96 96),Z1819,Z1819⟩,⟨Z2671,(R Z5780 u112 112),Z2671,Z2671⟩,⟨Z3318,(R Z6853 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4719,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2083,Z5542,Z2083,Z2083⟩,⟨Z2815,(R Z5863 u112 112),Z2815,Z2815⟩,⟨Z3564,Z7311,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7498,(R u1 Z12 1)⟩,⟨Z1309,(R Z5223 u79 79),Z1309,Z1309⟩,⟨Z2182,(R (R Z5563 u39 39) u103 103),Z2182,Z2182⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6006 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3847,Z7694,(R (R Z323 u8 8) u39 39)⟩,⟨Z1431,(R Z5292 u79 79),Z1431,Z1431⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5646 u112 112),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3009,Z6516,Z3009,Z3009⟩⟩,⟨⟨Z898,Z4341,Z898,Z898⟩,⟨(R (R Z1627 u16 16) u24 24),Z5399,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2575,(R (R (R Z5729 u39 39) u96 96) u103 103),Z2575,Z2575⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6762 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1039 u68 68),Z4573,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1847,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1847,Z1847⟩,⟨Z2737,(R Z5808 u112 112),Z2737,Z2737⟩,⟨Z3373,(R (R Z6951 u70 70) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7533,(R u1 Z36 1)⟩,⟨Z1349,(R (R Z5242 u79 79) u112 112),Z1349,Z1349⟩,⟨Z2235,(R Z5579 u112 112),Z2235,Z2235⟩,⟨(R u113 Z2927 113),(R Z6088 u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3877,(R Z7726 u64 64),(R u76 Z499 76)⟩,⟨(R u29 Z1474 29),(R Z5308 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5669,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3033,Z6580,Z3033,Z3033⟩⟩,⟨⟨Z933,Z4405,Z933,Z933⟩,⟨Z1732,(R (R Z5423 u39 39) u103 103),Z1732,Z1732⟩,⟨(R u113 Z2613 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3206,(R Z6807 u68 68),Z3206,Z3206⟩⟩,⟨⟨Z1105,(R (R (R Z4629 u39 39) u103 103) u112 112),Z1105,Z1105⟩,⟨Z1928,(R Z5501 u112 112),Z1928,Z1928⟩,⟨Z2769,(R (R Z5827 u39 39) u103 103),Z2769,Z2769⟩,⟨Z3454,(R Z7089 u71 71),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,Z7561,(R u1 Z90 1)⟩,⟨Z1380,(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),Z1380,Z1380⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5604 u96 96),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2968,Z6256,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z548 76),(R Z4190 u79 79),(R Z7767 u64 64),(R u76 Z548 76)⟩,⟨(R u93 Z1498 93),Z5345,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R Z5693 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3054,Z6664,Z3054,Z3054⟩⟩,⟨⟨Z979,Z4458,Z979,Z979⟩,⟨Z1765,(R (R Z5446 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2651,(R (R Z5765 u39 39) u103 103),Z2651,Z2651⟩,⟨Z3263,(R Z6836 u68 68),Z3263,Z3263⟩⟩,⟨⟨(R Z1169 u24 24),Z4662,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5529,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2786,(R Z5845 u112 112),Z2786,Z2786⟩,⟨Z3505,Z7225,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3799,(R Z7596 u64 64),(R Z165 u12 12)⟩,⟨Z1407,(R Z5276 u79 79),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z5624,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,Z6412,Z2989,Z2989⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4277,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5378,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2529 49),(R Z5713 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3087,(R Z6710 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z1005,(R (R (R Z4522 u39 39) u96 96) u103 103),Z1005,Z1005⟩,⟨(R u44 Z1823 44),(R (R Z5465 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2676,Z5785,Z2676,Z2676⟩,⟨Z3323,(R (R Z6858 u68 68) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5196 u79 79),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u109 Z2115 109),Z5547,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,(R Z5868 u112 112),Z2822,Z2822⟩,⟨Z3574,(R Z7319 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7513,(R u65 Z19 65)⟩,⟨Z1321,(R (R (R Z5227 u39 39) u79 79) u103 103),Z1321,Z1321⟩,⟨(R Z2186 u108 108),(R Z5567 u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u88 Z2873 88),(R Z6016 u68 68),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3852,Z7699,(R u1 Z415 1)⟩,⟨Z1441,(R Z5296 u79 79),Z1441,Z1441⟩,⟨(R u109 Z2360 109),Z5652,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3018,(R Z6530 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z906,Z4357,Z906,Z906⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5405,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z5733 u96 96) u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3158,(R Z6768 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4589 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5487 u39 39) u103 103),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2746,Z5812,Z2746,Z2746⟩,⟨Z3384,(R (R Z6963 u70 70) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R Z7540 u104 104),(R u1 Z40 1)⟩,⟨Z1355,(R Z5248 u79 79),Z1355,Z1355⟩,⟨(R Z2239 u108 108),Z5583,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2946,(R Z6128 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z512,Z3881,Z7730,Z512⟩,⟨(R u93 Z1484 93),(R Z5312 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),(R Z5675 u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3038,Z6596,Z3038,Z3038⟩⟩,⟨⟨Z943,Z4423,Z943,Z943⟩,⟨Z1736,Z5427,Z1736,Z1736⟩,⟨(R u113 Z2617 113),(R Z5749 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3211,(R Z6812 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4635 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1939,Z5506,Z1939,Z1939⟩,⟨Z2774,(R (R (R Z5831 u39 39) u103 103) u112 112),Z2774,Z2774⟩,⟨Z3460,(R Z7122 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,Z7578,(R u1 Z100 1)⟩,⟨Z1384,(R (R Z5264 u79 79) u96 96),Z1384,Z1384⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5610,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2973,Z6284,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4202 u79 79),Z7789,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1502 29),Z5353,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R Z5699 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3061,Z6675,Z3061,Z3061⟩⟩,⟨⟨Z985,Z4466,Z985,Z985⟩,⟨Z1799,Z5452,Z1799,Z1799⟩,⟨Z2659,(R Z5769 u112 112),Z2659,Z2659⟩,⟨Z3301,(R (R Z6840 u68 68) u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u88 Z1175 88),Z4686,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2042,(R (R (R Z5534 u39 39) u96 96) u103 103),Z2042,Z2042⟩,⟨Z2792,Z5849,Z2792,Z2792⟩,⟨Z3521,Z7245,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R (R Z7611 u64 64) u104 104),(R u1 Z200 1)⟩,⟨Z1411,(R (R Z5280 u79 79) u112 112),Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z6428,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4286,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5382 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2548,(R (R (R Z5717 u39 39) u96 96) u103 103),Z2548,Z2548⟩,⟨Z3096,(R (R Z6720 u68 68) u70 70),Z3096,Z3096⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4538 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z1827 44),Z5469,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2680,(R (R (R Z5791 u39 39) u103 103) u112 112),Z2680,Z2680⟩,⟨Z3327,(R (R Z6873 u64 64) u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u29 Z1260 29),(R Z5208 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,(R (R Z5551 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2835,(R (R Z5960 u68 68) u71 71),Z2835,Z2835⟩,⟨Z3585,(R Z7352 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7519,(R u65 Z23 65)⟩,⟨Z1328,(R Z5231 u79 79),Z1328,Z1328⟩,⟨(R u44 Z2193 44),Z5571,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u88 Z2881 88),(R (R Z6027 u64 64) u68 68),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u14 Z466 14),Z3857,(R Z7704 u64 64),(R u14 Z466 14)⟩,⟨(R u76 Z1449 76),(R Z5300 u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2383 45),(R Z5656 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3023,Z6548,Z3023,Z3023⟩⟩,⟨⟨Z922,(R Z4378 u96 96),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5411 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z5737 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3181 u64 64),(R Z6795 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4602 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),Z5491,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2752,(R (R Z5819 u39 39) u103 103),Z2752,Z2752⟩,⟨Z3413,(R Z6996 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7544 u104 104),(R u1 Z44 1)⟩,⟨Z1359,(R Z5252 u79 79),Z1359,Z1359⟩,⟨(R u44 Z2245 44),Z5589,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2953,(R Z6164 u71 71),Z2953,Z2953⟩⟩,⟨⟨Z530,Z3885,(R Z7740 u64 64),Z530⟩,⟨(R u93 Z1489 93),Z5320,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2499 49),(R (R Z5681 u39 39) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3045,(R Z6616 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z955,Z4430,Z955,Z955⟩,⟨Z1752,Z5433,Z1752,Z1752⟩,⟨Z2639,Z5754,Z2639,Z2639⟩,⟨(R Z3234 u64 64),(R Z6816 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4641 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1945,(R Z5521 u96 96),Z1945,Z1945⟩,⟨Z2778,(R (R Z5835 u39 39) u103 103),Z2778,Z2778⟩,⟨Z3467,Z7202,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,Z7583,(R u1 Z104 1)⟩,⟨Z1391,(R Z5268 u79 79),Z1391,Z1391⟩,⟨(R u45 Z2304 45),Z5615,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2979,Z6360,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4222 u39 39) u79 79) u103 103),(R (R Z7811 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z5365 u39 39) u96 96) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2521 113),Z5703,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u44 Z3068 44),Z6683,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z991,Z4486,Z991,Z991⟩,⟨(R Z1814 u103 103),(R (R (R Z5456 u39 39) u96 96) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,Z5775,Z2665,Z2665⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z6848 u68 68) u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u88 Z1228 88),(R Z4702 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5538 u96 96),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2805,Z5857,Z2805,Z2805⟩,⟨Z3536,(R Z7286 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3824,Z7625,(R u14 Z256 14)⟩,⟨Z1415,(R Z5284 u79 79),Z1415,Z1415⟩,⟨(R u109 Z2326 109),(R Z5633 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,Z6444,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4304,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5386,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),(R Z5721 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3102 u108 108),(R (R Z6737 u68 68) u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1019,(R Z4551 u96 96),Z1019,Z1019⟩,⟨Z1831,(R (R Z5473 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3337,(R (R Z6877 u64 64) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z1278,(R (R (R Z5214 u39 39) u79 79) u103 103),Z1278,Z1278⟩,⟨(R u44 Z2151 44),Z5555,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2839 u103 103),(R Z5978 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3595,(R Z7391 u64 64),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31523 ok31523)
