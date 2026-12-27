import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s37772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 9076861023945032040484) (lf 57349)) (node (lf 15637880969) (lf 1144009973803499566) (lf 15637880969) (lf 15637880969)) (node (lf 99135754527527676485877828) (lf 9371954891426951331886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016101) (lf 1108015258960576620) (lf 16712016101) (lf 16712016101))) (node (node (lf 13355835527) (lf 3522881) (lf 1153040265822011472) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 10603446288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761491) (lf 9372026976508780085344) (lf 1761491) (lf 1761491)) (node (lf 1657386792527921232) (lf 1153022669072302092) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10134659219) (lf 3342711) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 117659287601196) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117015867454570696) (lf 140754333843470) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672243) (lf 8781587005880947834894) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14966579351) (lf 13423370312) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 9371729701549977747484) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675216444) (lf 1153049058022850582) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1138823) (lf 3293463) (lf 1153055656166457382) (lf 1138823)) (node (lf 11068532865973856059428) (lf 1008906383028650038) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906121) (lf 8855401024664405458996) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 7231862342004387381256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 3359063) (lf 9076897090125446414440) (lf 1006739467)) (node (lf 134702859493557) (lf 783713199668314128) (lf 134702859493557) (lf 134702859493557)) (node (lf 134154915823764) (lf 1130504670667014152) (lf 134154915823764) (lf 134154915823764)) (node (lf 9445818464107210014928) (lf 7305586271203111387150) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 99516339626117) (lf 1335363) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 100067638165556) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 1130494776001740822) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957162926262) (lf 7305649324896429572116) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351843) (lf 16913031292) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 9150548917749667250206) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1130522266879852612) (lf 7852564517) (lf 7852564517)) (node (lf 141304358953199) (lf 1153012775078117412) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 9076861034940148318264) (lf 2483134469)) (node (lf 34637770711055) (lf 1008916278633300040) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966988999) (lf 9371846809433940754486) (lf 14966988999) (lf 14966988999)) (node (lf 69826572574827) (lf 7674737322161552801800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293049477) (lf 3490145) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 1144024264971190288) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 140747891343368) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250681444) (lf 9002749776382260445198) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 118208171532423) (lf 117658683621392) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 139650191573046) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130504672546062372) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 7674584207470803320854) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8412526040113556504708) (lf 819741998096760862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 1144008871808335916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 1130534361642156102) (lf 7047274535) (lf 7047274535)) (node (lf 141304224751841) (lf 8781532974780047196196) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 9076861041537218084932) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 1080987066810892384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1144037459110920256) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 6051207673089068548108) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 3211631) (lf 10671480967) (lf 10671480967)) (node (lf 100617327796375) (lf 94568603549726) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 738675560569667598) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 7969822180245194080270) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 136353804124246) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 140754334023716) (lf 942181) (lf 942181)) (node (lf 9445854497302812360920) (lf 1153029266813255702) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416508069) (lf 94568939257900) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 7896026214343152943150) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1130533263338471512) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 9002947946860493013028) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 90119) (lf 3293455) (lf 8707691956389057855526) (lf 90119)) (node (lf 7181017131) (lf 963869282075697204) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 1130538762373087342) (lf 16712016073) (lf 16712016073))) (node (node (lf 1122313) (lf 3260741) (lf 9076897076931306881104) (lf 1122313)) (node (lf 64324987412517) (lf 12214255632) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 9298276037806919712880) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 5534689832924518449166) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161436819) (lf 3375485) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 138550008840236) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 1130504671472320532) (lf 778267) (lf 778267)) (node (lf 140204444672215) (lf 9076770939857856561166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9298059818845317169180) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851)) (node (lf 141304224653501) (lf 1153055655092715542) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204363) (lf 3473693) (lf 7969930289725995352120) (lf 1204363)) (node (lf 11611234469) (lf 1116992774085738550) (lf 11611234469) (lf 11611234469)) (node (lf 8560262138234951729288) (lf 9371954894725486215220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177963) (lf 7231871349203642138632) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476770955) (lf 3178841) (lf 1153056760375722092) (lf 11476770955)) (node (lf 134702322458773) (lf 819750793317302288) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 1130512367248523272) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896947) (lf 8707538820807587446798) (lf 7986896947) (lf 7986896947))) (node (node (lf 810733704834072708) (lf 548880) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 123157382692916) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1130522263792844822) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393817) (lf 1153022669609173012) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1351717) (lf 878288799225069596) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 9298167906335885885470) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638241477) (lf 1130534361507938372) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099734106334) (lf 7969822192339821985828) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 1153055657374416952) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 1135017068199903304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966988943) (lf 9371909859828724056118) (lf 14966988943) (lf 14966988943)) (node (lf 69826438291503) (lf 7969930263337716285448) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907278172292) (lf 3195235) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633258007) (lf 86871887822876) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1130494775330652172) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114419) (lf 7231871352502177021966) (lf 16712114419) (lf 16712114419))) (node (node (lf 963857191810515078) (lf 131954482479120) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 16107044928) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1130512369127571492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775456473) (lf 8781388851895389683734) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10847144912193109418018) (lf 1008895937332641822) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503794375) (lf 8265105209906579554348) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 140754334302278) (lf 7986798663) (lf 7986798663)) (node (lf 1157564759124410608) (lf 7674737337554715590692) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 8560226107782356140102) (lf 1543626759)) (node (lf 1974445) (lf 1117015865977405536) (lf 1974445) (lf 1974445)) (node (lf 1513271053890756680) (lf 9150666034429723279432) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773452463) (lf 7231862344203410636812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9346855575561) (lf 3375473) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322647) (lf 109961766567966) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987498056) (lf 1130504671069667342) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440377399) (lf 7305793436785970806798) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10478164998020038606868) (lf 13087653934) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1130512369261789222) (lf 843843) (lf 843843)) (node (lf 9445854497302006923448) (lf 8707754997987748134934) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1908903) (lf 1008900880973979692) (lf 1908903) (lf 1908903)) (node (lf 48933166964745) (lf 1008901980485582894) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738633) (lf 140751985139800) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 8707836070477622345764) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3358995) (lf 9002893904764476096550) (lf 155659)) (node (lf 15772000427) (lf 1008913530995081268) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 1135006070465888308) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 140754334679156) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205138888510980100) (lf 3211591) (lf 9076843038133824847960) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 15033171984) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 138005084799003) (lf 14161584277) (lf 14161584277)) (node (lf 141303419347177) (lf 7674512145478718750734) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182836931262867980292) (lf 3539325) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 11677466670) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 9076861011850404134926) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15033680028) (lf 16107462768) (lf 15033680028) (lf 15033680028)) (node (lf 175926223028284) (lf 8264916051025648255006) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 140749836845083) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 7305658340891777351716) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3408159) (lf 8560262128882793775160) (lf 1597587)) (node (lf 15906218149) (lf 117658683621440) (lf 15906218149) (lf 15906218149)) (node (lf 14027366541) (lf 9298276004821570879540) (lf 14027366541) (lf 14027366541)) (node (lf 16980517101) (lf 1153022668803866632) (lf 16980517101) (lf 16980517101))) (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002839869819446395028) (lf 98960341893136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 1130522262853320712) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 94568939094032) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 139650057355316) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1130537656955863062) (lf 17114603743) (lf 17114603743)) (node (lf 66528440164409) (lf 1153035863748902932) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10773348927598900822020) (lf 963856087936163868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646789) (lf 810742495222071340) (lf 1646789) (lf 1646789)) (node (lf 15906676901) (lf 140754334285892) (lf 15906676901) (lf 15906676901)) (node (lf 9408965512754617893054) (lf 9002839860469435924516) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 12819226791) (lf 1008923970718318659) (lf 12819226791) (lf 12819226791)) (node (lf 16040648847) (lf 9371954895824997842998) (lf 16040648847) (lf 16040648847)) (node (lf 13503584176538450182190) (lf 1153040260990173192) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 25840603750411) (lf 3178857) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 10469507100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1130531059214909452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980582645) (lf 8560036925811680657422) (lf 16980582645) (lf 16980582645))) (node (node (lf 7896026205551422750854) (lf 10940022812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 117661166649416) (lf 4094074909) (lf 4094074909)) (node (lf 17248821471) (lf 1130522264732368932) (lf 17248821471) (lf 17248821471)) (node (lf 141303956283609) (lf 7305658333195195957270) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282355879) (lf 1134993975838007326) (lf 12282355879) (lf 12282355879)) (node (lf 14430036103) (lf 9150593961442522431532) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 1130531063778312272) (lf 16577798375) (lf 16577798375)) (node (lf 1157563659344281824) (lf 8781541981979301953572) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 8560262136579375169606) (lf 4764917767)) (node (lf 7717953587) (lf 1117024659922944112) (lf 7717953587) (lf 7717953587)) (node (lf 1974481) (lf 9372062992111659581512) (lf 1974481) (lf 1974481)) (node (lf 1974385) (lf 8560027917512914272268) (lf 1974385) (lf 1974385))) (node (node (lf 1224988445433233416) (lf 3539313) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 136350046027806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 1130517865209397262) (lf 16711885015) (lf 16711885015)) (node (lf 66528440148023) (lf 7969885230639977381902) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861581) (lf 12215148598) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 138554572243056) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1130531060959739942) (lf 1892581) (lf 1892581)) (node (lf 1040507) (lf 1153030366324899862) (lf 1040507) (lf 1040507))) (node (node (lf 1515685) (lf 1144008874291871788) (lf 1515685) (lf 1515685)) (node (lf 44535120437257) (lf 9298059828740921819182) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 1130537662458789992) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178761) (lf 1153040262869221412) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1153035864956862502) (lf 1138821)) (node (lf 1417261) (lf 1144013272338382900) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9150485879449511854132) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1153002877594271752) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3342663) (lf 9076897081329353392216) (lf 13490004103)) (node (lf 101716973740181) (lf 17046683664) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449493) (lf 1130484879457419272) (lf 16443449493) (lf 16443449493)) (node (lf 141303419314385) (lf 6051207674188580175886) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243022086335799300) (lf 3441023) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1007677) (lf 131953073193006) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 1130538756333289492) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363734) (lf 7674521155976508391444) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 303139) (lf 16643981379) (lf 303139) (lf 303139)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130512371275055172) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902529086) (lf 8707610890496253411364) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1153040264211398712) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 131952334995520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13960249484) (lf 7896107283534492270646) (lf 13960249484) (lf 13960249484)) (node (lf 15906676909) (lf 8560172030501967134728) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997285959254020) (lf 3375457) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772796967) (lf 136347495432208) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 1130534357481406472) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415221) (lf 7674584203072756809742) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 100060054863888) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 123157516910646) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 140754333909014) (lf 14967038111) (lf 14967038111)) (node (lf 66527500640313) (lf 6125057705276382412822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12148056197) (lf 1144021518205829148) (lf 12148056197) (lf 12148056197)) (node (lf 1876165) (lf 8264961094718503436332) (lf 1876165) (lf 1876165)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 7674728330355460833316) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 1153035866970128452) (lf 11074183301)) (node (lf 16040583343) (lf 1117010363385823299) (lf 16040583343) (lf 16040583343)) (node (lf 130855843971214) (lf 9298276005921082507318) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194343) (lf 1153055654153191432) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938911371) (lf 3309929) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 131951865233436) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 140747891376140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114357) (lf 9076545759876487626766) (lf 16712114357) (lf 16712114357))) (node (node (lf 221195) (lf 10603749406) (lf 221195) (lf 221195)) (node (lf 8389107741) (lf 138551887888456) (lf 8389107741) (lf 8389107741)) (node (lf 17248821457) (lf 1130534359360454692) (lf 17248821457) (lf 17248821457)) (node (lf 141303956185305) (lf 7674674279463350894614) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 100617059360903) (lf 783720904101576748) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 7379508373079091216430) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 140751448268880) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 7969930278730879074340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 1153055658313941062) (lf 11208302727)) (node (lf 12148170899) (lf 1144050655733727352) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 9298167937122211463254) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 9076536751577721241612) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 3342709) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 1130533258372415502) (lf 15101272265) (lf 15101272265)) (node (lf 69826975162423) (lf 9076689875064563744782) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960982613777399830) (lf 548928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 139654889193596) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1130538757541249062) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 9002947939163911618582) (lf 2056427) (lf 2056427))) (node (node (lf 15637717129) (lf 963865983540813870) (lf 15637717129) (lf 15637717129)) (node (lf 57730333810761) (lf 9371909855430677545006) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 1130534364192292972) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326217) (lf 9076843009546522525732) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 1153051257985663012) (lf 90117)) (node (lf 1044936279761125512) (lf 819754099167117364) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614661) (lf 9372080992216517935150) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 1130538762238869612) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11208417415) (lf 3547567) (lf 9076843033735778336848) (lf 11208417415)) (node (lf 1482805) (lf 11543085072) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 9298276029010826690656) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 1153030365653811212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262908980) (lf 123156845821996) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 778333) (lf 1130485979774369812) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 9002947934765865107470) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095695) (lf 14362632278) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 7896017197248293535772) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1130517868027969592) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 9076861016248450646038) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204359) (lf 3326231) (lf 1153029269094957112) (lf 1204359)) (node (lf 11068532857727317475340) (lf 1008913531129298998) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262142083443769540) (lf 8855446060660679245876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792429613) (lf 7305649318299359805448) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2885787659) (lf 3424599) (lf 1153055660595642472) (lf 2885787659)) (node (lf 134702591025301) (lf 900806791724777488) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154513055892) (lf 882790748243132424) (lf 134154513055892) (lf 134154513055892)) (node (lf 1990771) (lf 7674521152677973508110) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 123156241842243) (lf 10537312389) (lf 10537312389)) (node (lf 417835) (lf 12080119860) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1130504671606538262) (lf 8523620447) (lf 8523620447)) (node (lf 9372058511608756486326) (lf 7674584206371291693076) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 17046986878) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 9371909846634584522782) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1044942876092203076) (lf 6778560549) (lf 6778560549)) (node (lf 141304358953183) (lf 7231952429390097743908) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 1153051259327840312) (lf 4630618117)) (node (lf 61026049777679) (lf 1080973872671359048) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730823) (lf 8265105215404137693238) (lf 16040730823) (lf 16040730823)) (node (lf 62129856929839) (lf 7969885227341442498568) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10537246853) (lf 3514795) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508503) (lf 1135039055815114768) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 140746616168456) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936103172250681396) (lf 9076536752677232869390) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 118209782210711) (lf 117653516083216) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 13422362688) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 882795697320525860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956300009) (lf 7969732112650693017622) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1368103) (lf 89620801388574) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8855337969871575646252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1130537660177088582) (lf 7986864231) (lf 7986864231)) (node (lf 141304224686305) (lf 9002893903664964468772) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1543577607) (lf 3178809) (lf 1153051260133146692) (lf 1543577607)) (node (lf 1433773) (lf 1080987063388209219) (lf 1433773) (lf 1433773)) (node (lf 53331750363153) (lf 1117024657037197376) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485231) (lf 1153003977374351372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 3244399) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 95668115193886) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882121) (lf 1130493675953225742) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298276040563618513076) (lf 8560117990604973473806) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286173) (lf 11677319203) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 138552827412566) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 1130504672680280102) (lf 827459) (lf 827459)) (node (lf 9445854497302812360888) (lf 7674737329858134196246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15637733541) (lf 963864889196724268) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874311) (lf 8264961095818015064110) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130534362850115672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 9076734923155465437220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3408145) (lf 8781478932684030279718) (lf 155655)) (node (lf 7181033515) (lf 1008905279020367907) (lf 7181033515) (lf 7181033515)) (node (lf 119311039013063) (lf 9150404814656219037748) (lf 119311039013063) (lf 119311039013063)) (node (lf 9150666052579048063176) (lf 140754334629998) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 40133315338247) (lf 3293509) (lf 1153055658985029712) (lf 40133315338247)) (node (lf 31339638464533) (lf 524304) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 137997836312584) (lf 14564352197) (lf 14564352197)) (node (lf 16175194345) (lf 6051198666989325418510) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 139649520484396) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 1130512368053829652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672183) (lf 1153040261392826382) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15100797085) (lf 15033172035) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702584) (lf 9150548916650155622428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819)) (node (lf 1153060609606975724) (lf 1153056754604359702) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335435) (lf 3490077) (lf 8560226100085774745656) (lf 1335435)) (node (lf 11611234445) (lf 1135007172595253302) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443769480) (lf 9150666023434607001652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980484331) (lf 7305658325498614562824) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3211609) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 1116988373152940048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775720983) (lf 936833943771676680) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577896691) (lf 8781325797102559870990) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1597456) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 131953475846196) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130531059885998102) (lf 8523603999) (lf 8523603999)) (node (lf 66528440393785) (lf 7674737328758622568468) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773132750418740527108) (lf 819740898585133084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940559313576148996) (lf 7379481350381815316524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 1130537660042870852) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099734106302) (lf 8560118002699601379364) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 1153056756886061112) (lf 9463472261)) (node (lf 11745452199) (lf 1135017070347386952) (lf 11745452199) (lf 11745452199)) (node (lf 16040730767) (lf 8855446061760190873654) (lf 16040730767) (lf 16040730767)) (node (lf 110621361578709332567834670) (lf 8560226073697495678984) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1171471) (lf 3228003) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 94568469331996) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 1130504670935449612) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 7305658328797149446158) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870386419851410) (lf 136350381572112) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575901) (lf 16643981376) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 936838892849070116) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775456441) (lf 9002749780780306956310) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10847144907794593103878) (lf 1008893184392585246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512007) (lf 9150548925446248644652) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 972891879123910736) (lf 7986798631) (lf 7986798631)) (node (lf 1157564759124410592) (lf 7969885242734605287460) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 8781587036667273412678) (lf 2617368583)) (node (lf 16107552940) (lf 1135030262339436640) (lf 16107552940) (lf 16107552940)) (node (lf 1513262256791027728) (lf 9298239987019668127816) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16040911023) (lf 7305649320498383061004) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 3408241) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 117658348077086) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248956297288) (lf 1130511268139532302) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 69827109511271) (lf 7674728318260832927758) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10478164998020038606860) (lf 12080930868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 138553498501216) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 936839992360697894) (lf 843811) (lf 843811)) (node (lf 9445854496202495295672) (lf 8781541974282720559126) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416508041) (lf 1008913530458210348) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 1144009971319963694) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 140754334449752) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 8781623046772594769956) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3424531) (lf 1153029267886997542) (lf 548883)) (node (lf 11745452171) (lf 1080962877555081268) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 7896107282434980642868) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 140754334695542) (lf 15906726059) (lf 15906726059))) (node (node (lf 1188989884648439812) (lf 3227975) (lf 1153049062452035672) (lf 1188989884648439812)) (node (lf 93089501971846011145191444) (lf 16107044880) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443400341) (lf 17181925403) (lf 16443400341) (lf 16443400341)) (node (lf 16175177961) (lf 7969660050658608447502) (lf 16175177961) (lf 16175177961))) (node (node (lf 1243008891726479364) (lf 3359103) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516157) (lf 109962840309806) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1130533258775068692) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 1153051256509267982) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1835166) (lf 16107044931) (lf 1835166) (lf 1835166)) (node (lf 175926223028280) (lf 6715398556030482104350) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 140749837656120) (lf 7852597349) (lf 7852597349)) (node (lf 2089087) (lf 7674593222366639472676) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8781623057767711047736) (lf 7158066364012550996100)) (node (lf 12684992653) (lf 117653516083264) (lf 12684992653) (lf 12684992653)) (node (lf 15906513037) (lf 900819985864589366) (lf 15906513037) (lf 15906513037)) (node (lf 139104396091565) (lf 7305793433487435923464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857884217955877012) (lf 1116992771199516688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 6789140487533087719438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256632915856606773254) (lf 95668450738192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564843) (lf 12214337590) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1130538756467507222) (lf 15101321375) (lf 15101321375)) (node (lf 66528306077785) (lf 1153040261795479572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88255274414894044026257412) (lf 1134992876326379548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369576645) (lf 7379508371979579588652) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 936857584546742342) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002361) (lf 9076626836764408348708) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 1153030369411907652) (lf 10000375941)) (node (lf 11745419407) (lf 1080981569252753494) (lf 11745419407) (lf 11745419407)) (node (lf 16040845455) (lf 9150666024534118629430) (lf 16040845455) (lf 16040845455)) (node (lf 140203907735787) (lf 1153049057083326472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961376916589078724614) (lf 3211625) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028021) (lf 8707610878401625505806) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 237595) (lf 10469531676) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 123158724870216) (lf 8389107765) (lf 8389107765)) (node (lf 141302345441489) (lf 1044925283906158628) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956283577) (lf 7674593214670058078230) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282290311) (lf 1135014319085289502) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 9298167914032467279916) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 1130533262801600592) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 9002902910864219226148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 1153040265150922822) (lf 4765048839)) (node (lf 3691405331) (lf 1135039058432458864) (lf 3691405331) (lf 3691405331)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 8707601870102859120652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851340) (lf 3178869) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 138549069316126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 972862741193359374) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260759) (lf 8560181040999756775438) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 846763051944411276) (lf 12214362166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 139654083887216) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1130533259983028262) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 7969930271034297679894) (lf 2072827) (lf 2072827))) (node (node (lf 1351817) (lf 819750800632234030) (lf 1351817) (lf 1351817)) (node (lf 57730333745221) (lf 9371846805035894243374) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757368004680) (lf 1130538761970434152) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 1153040263003439142) (lf 1204357)) (node (lf 59926403964965) (lf 100066497396790) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 9298059832039456702516) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 6124994647185017716744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490004101) (lf 3457353) (lf 1153055659521900632) (lf 13490004101)) (node (lf 99517816152213) (lf 711654505045000208) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 1130485978969063432) (lf 16443285653) (lf 16443285653)) (node (lf 17248952553) (lf 6124994650483552600078) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 136351119769646) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 140754333892628) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957968363702) (lf 6125057704176870785044) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 319523) (lf 16644595832) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 936856485035114564) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902398014) (lf 8781397866791225835556) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 9003056044246666379320) (lf 2483101701)) (node (lf 1433647) (lf 138549404860480) (lf 1433647) (lf 1433647)) (node (lf 129756332327052) (lf 8855337975369133785142) (lf 129756332327052) (lf 129756332327052)) (node (lf 16980484269) (lf 9002893888271801679880) (lf 16980484269) (lf 16980484269))) (node (node (lf 95118293049483) (lf 3408225) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772796951) (lf 139646432968720) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 1130537656016338952) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867109) (lf 7969732108252646506510) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 118208171532435) (lf 10939269136) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 131953610063926) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 747687708499165220) (lf 2089183) (lf 2089183)) (node (lf 141303956300021) (lf 6789140491931134230550) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15369412773) (lf 774708756708950046) (lf 15369412773) (lf 15369412773)) (node (lf 1613957) (lf 9150404810258172526636) (lf 1613957) (lf 1613957)) (node (lf 7449944167) (lf 1044943975603830854) (lf 7449944167) (lf 7449944167)) (node (lf 141304358969569) (lf 7969876235535350530084) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 8560262135479863541828) (lf 13221666949)) (node (lf 16040452239) (lf 1135024764781297750) (lf 16040452239) (lf 16040452239)) (node (lf 130856783577230) (lf 1080973869248479296) (lf 130856783577230) (lf 130856783577230)) (node (lf 17114734831) (lf 1153056753664835592) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480971) (lf 3342697) (lf 10671480971) (lf 10671480971)) (node (lf 101717107859607) (lf 136349911810076) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 140754333827084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 1153012773601722382) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286299) (lf 13087522846) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 139651399532616) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909264) (lf 1130537657895387172) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303956185273) (lf 1153022669743390742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 127005875364007) (lf 783720897659125804) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 140754334384208) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 8560226089090658467876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 1153056757825585222) (lf 13355786375)) (node (lf 16308936883) (lf 1144052854756982908) (lf 16308936883) (lf 16308936883)) (node (lf 16174948553) (lf 9371954913417183887446) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171752) (lf 1153011673955860492) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950553) (lf 1107970730014720014) (lf 16711950553) (lf 16711950553)) (node (lf 69826975031351) (lf 1153030365788028942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 1597504) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 7895918118056491204636) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 140748629696550) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 9076734915458884042774) (lf 2072701) (lf 2072701))) (node (node (lf 1515657) (lf 1008901984982138926) (lf 1515657) (lf 1515657)) (node (lf 48933703852041) (lf 8855446057362144362542) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 1130537662727225452) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195149) (lf 1153049058962374692) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 1153055656032239652) (lf 155653)) (node (lf 1400875) (lf 900818892459933748) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 7379517383576880857140) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712081641) (lf 140754334613612) (lf 16712081641) (lf 16712081641))) (node (node (lf 13355901063) (lf 3178821) (lf 1153049061915164752) (lf 13355901063)) (node (lf 31339638579237) (lf 11677319184) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 9372063005305799114848) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 1153040261258608652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058732695606) (lf 131952938975276) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1007709) (lf 1130493676355878932) (lf 1007709) (lf 1007709)) (node (lf 136905775538359) (lf 9076734911060837531662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14966579343) (lf 14362001475) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 9297969746852769595420) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 1130522266074546232) (lf 1925315) (lf 1925315)) (node (lf 114852565098911132447113276) (lf 1153051257046138902) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3375389) (lf 7674737348549831868472) (lf 1335431)) (node (lf 11068532865973856059404) (lf 1080963977066709046) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7969930299079227113608) (lf 9150593965840568942644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148749317144620) (lf 7674584199774221926408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885804043) (lf 3490135) (lf 9076870070726705397868) (lf 2885804043)) (node (lf 103915996881045) (lf 1134993975837704208) (lf 103915996881045) (lf 103915996881045)) (node (lf 134154915709076) (lf 1130511267736879112) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986913395) (lf 7969669057857863204878) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990677) (lf 286736) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558540946620442) (lf 109963242962996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1130511268676403222) (lf 6510338079) (lf 6510338079)) (node (lf 2039929) (lf 8560027921910960783380) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 17046683715) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 8855446048566051340318) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (node (lf 141304358887615) (lf 7305739405685070168100) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 1153052358839484472) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 1080973874818842696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027382927) (lf 8855401025763917086774) (lf 14027382927) (lf 14027382927)) (node (lf 69826572574767) (lf 8560181037701221892104) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11610988677) (lf 3539297) (lf 11610988677) (lf 11610988677)) (node (lf 30239992635415) (lf 1144046255204073488) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 140754333794312) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724918087124272316468) (lf 1153011674090078222) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 118209782145159) (lf 123156241842192) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 14362001472) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 1130511269615927332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956299993) (lf 8560027923010472411158) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 30239724199943) (lf 900827138461597726) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504384708614) (lf 9298059827641410191404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751)) (node (lf 141303956250849) (lf 9076680879959936892964) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 1153055658179723332) (lf 2617319431)) (node (lf 16174669997) (lf 1080987068958376032) (lf 16174669997) (lf 16174669997)) (node (lf 62127843385361) (lf 9150548940839411433544) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 6125057699778824273932) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 3285391) (lf 11745353871) (lf 11745353871)) (node (lf 105015642742935) (lf 98966650126366) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 747682759824424974) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 9076626824669780443150) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 11678277678) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 139652339056726) (lf 16980091037) (lf 16980091037)) (node (lf 827427) (lf 1130511269750145062) (lf 827427) (lf 827427)) (node (lf 9445854497302812229816) (lf 7969885235038023893014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1515687) (lf 963864884029186092) (lf 1515687) (lf 1515687)) (node (lf 44535120453641) (lf 9150404811357684154414) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1130537661385048152) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 1153035864822644772) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 3457297) (lf 1153022670817132582) (lf 286727)) (node (lf 11745468587) (lf 1008905283517022260) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 900818886352961588) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1130538762775740532) (lf 7449976939) (lf 7449976939))) (node (node (lf 40133315338245) (lf 3342661) (lf 1153056758496673872) (lf 40133315338245)) (node (lf 64325255864357) (lf 13422362640) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449555) (lf 138003205521435) (lf 16443449555) (lf 16443449555)) (node (lf 17248952559) (lf 6124985643284297842702) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 98967723868206) (lf 16711622839) (lf 16711622839)) (node (lf 1827027) (lf 1130517865612050452) (lf 1827027) (lf 1827027)) (node (lf 136905775440087) (lf 8781695092272004923406) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1294492) (lf 15033983072) (lf 1294492) (lf 1294492)) (node (lf 1441187619047702584) (lf 9371909845535072895004) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1130537659237564472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975676) (lf 6789149506826970382372) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597579) (lf 3522845) (lf 9076734934150581715000) (lf 1597579)) (node (lf 15906218155) (lf 1144014371850010678) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443753096) (lf 9298239976024551850036) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 1153012773199069192) (lf 15906726061) (lf 15906726061))) (node (node (lf 765696608578928779) (lf 3277145) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 9002857885867424759972) (lf 1135002771930857488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 1130517864806744072) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 9002686725987477143566) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 89620666875920) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 136351522422836) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1130533258909286422) (lf 15101321431) (lf 15101321431)) (node (lf 66528440295513) (lf 1153030366190682132) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10773348927599370608674) (lf 89620667170844) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940559313576148996) (lf 9297942734051098345516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099733975230) (lf 8707691955289546227748) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 7674737355146901635140) (lf 10000343173)) (node (lf 11745452175) (lf 1144024269602144328) (lf 11745452175) (lf 11745452175)) (node (lf 16040845511) (lf 9150593966940080570422) (lf 16040845511) (lf 16040845511)) (node (lf 13503521126143666995246) (lf 1153035862943596552) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17043571204107) (lf 3260771) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633159703) (lf 95667980976156) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1130512367516958732) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549875) (lf 7674593210272011567118) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 138549404860432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 16912449600) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 1130517866685792292) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 9076536757075279380502) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10847144912192639614982) (lf 1116979577060089886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 9371909854331165917228) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1130522267685158992) (lf 6912794663) (lf 6912794663)) (node (lf 1157564759124345056) (lf 8560181053094384680996) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 9076734941847163109446) (lf 4764852231)) (node (lf 1466419) (lf 1135030264486920288) (lf 1466419) (lf 1466419)) (node (lf 1712329) (lf 9372026963314640552008) (lf 1712329) (lf 1712329)) (node (lf 17114718383) (lf 7674584201973245181964) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361898505) (lf 3457393) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 123155906297886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 1130512367651176462) (lf 15101272279) (lf 15101272279)) (node (lf 69827109511255) (lf 8560172033800502018062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537312397) (lf 12080144436) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 139653010145376) (lf 4362592303) (lf 4362592303)) (node (lf 942147) (lf 1130517866820010022) (lf 942147) (lf 942147)) (node (lf 2056315) (lf 9002902903167637831702) (lf 2056315) (lf 2056315))) (node (node (lf 15637880999) (lf 1080958479508570156) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852101) (lf 7896107279136445759534) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487820872) (lf 1130533264412213352) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3547567) (lf 9002983975657512042532) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 7674737338654227218470) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 1116991674574110772) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 8265042163909842763828) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1152998479547695112) (lf 16040943787) (lf 16040943787))) (node (node (lf 1188989885118226438) (lf 3260743) (lf 9076861052532334362712) (lf 1188989885118226438)) (node (lf 93091568025198314593337380) (lf 16643981328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 1130480481410842632) (lf 16443449541) (lf 16443449541)) (node (lf 17248952557) (lf 8559955861018387841038) (lf 17248952557) (lf 17248952557))) (node (node (lf 1243022086335799314) (lf 3383707) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 499755) (lf 117659421818926) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1130534358286712852) (lf 1728667) (lf 1728667)) (node (lf 140204310323383) (lf 9076870019049658892302) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1835164) (lf 16107724912) (lf 1835164) (lf 1835164)) (node (lf 175926223011896) (lf 7379481342685233922078) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 140754334187576) (lf 7047258181) (lf 7047258181)) (node (lf 69826975227967) (lf 7969741127546529169444) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1089541) (lf 3522847) (lf 9002983986652628320312) (lf 1089541)) (node (lf 15906218125) (lf 123156241842240) (lf 15906218125) (lf 15906218125)) (node (lf 15906414733) (lf 1008906378532094006) (lf 15906414733) (lf 15906414733)) (node (lf 16175177901) (lf 7674728314962298044424) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887580933094851559428) (lf 3440987) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9002857885867424645268) (lf 109955995140112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1130531058946473992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7231862345302922264590) (lf 2007157) (lf 2007157))) (node (node (lf 10256777031044682629126) (lf 98966985670672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 109963377180726) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 140747554906134) (lf 1827031) (lf 1827031)) (node (lf 66528306077753) (lf 1153049057888632852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12148121765) (lf 1135014318951071772) (lf 12148121765) (lf 12148121765)) (node (lf 13490495621) (lf 8264952087519248678956) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 1130517868967493702) (lf 16443547813) (lf 16443547813)) (node (lf 141304359002353) (lf 1153022670682914852) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 7969930296323065118788) (lf 11074117765)) (node (lf 16040452263) (lf 1080981565829988419) (lf 16040452263) (lf 16040452263)) (node (lf 130856783577286) (lf 9298239977124063477814) (lf 130856783577286) (lf 130856783577286)) (node (lf 16175194347) (lf 9076861008551869251592) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 3228009) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730988573316399126) (lf 117658213859356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 1130537656284774412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 8781397854696597929998) (lf 16712114405) (lf 16712114405))) (node (node (lf 253979) (lf 13087506460) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 131954818023496) (lf 4094009373) (lf 4094009373)) (node (lf 15101272273) (lf 1130531060825522212) (lf 15101272273) (lf 15101272273)) (node (lf 136905641238745) (lf 1153012774138593302) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15503646887) (lf 1144003926154002462) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 9371954890327439704108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1130534362313244752) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 9076689887159191650340) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1153049061244076102) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 1135039060579942512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948553) (lf 8855446079352376918102) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 8781388846397831544844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851336) (lf 3195253) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651826838) (lf 139648580960286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 1044920335231418382) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975260727) (lf 8707754993589701623822) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 138555109113976) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1130534359494672422) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 8560226081394077073430) (lf 2089211) (lf 2089211))) (node (node (lf 1908901) (lf 819750794189783086) (lf 1908901) (lf 1908901)) (node (lf 48933166948361) (lf 8265105211006091182126) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044872) (lf 140753058881640) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3260681) (lf 8781695104366632828964) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 9076861025044543668262) (lf 1335429)) (node (lf 59926403915789) (lf 900819991971561526) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 9371846808334429126708) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478765) (lf 7305586267904576503816) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 109960357789828) (lf 3178833) (lf 9076861061328427384936) (lf 109960357789828)) (node (lf 134702322573477) (lf 783712100156669968) (lf 134702322573477) (lf 134702322573477)) (node (lf 134154915823812) (lf 1130493675550572552) (lf 134154915823812) (lf 134154915823812)) (node (lf 16175145169) (lf 6789077437138304417806) (lf 16175145169) (lf 16175145169))) (node (node (lf 10537312403) (lf 3506559) (lf 10537312403) (lf 10537312403)) (node (lf 516139) (lf 138550143057966) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 738675561106538518) (lf 8389369885) (lf 8389369885)) (node (lf 9372063017957968232630) (lf 6789140490831622602772) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 352291) (lf 16912769148) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8855337962174994251806) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1130517868833275972) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544365527102) (lf 9002758795676143108132) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 9076843020541638803512) (lf 4630585349)) (node (lf 25841409253391) (lf 139648916504640) (lf 25841409253391) (lf 25841409253391)) (node (lf 15839395980) (lf 9150485880549023481910) (lf 15839395980) (lf 15839395980)) (node (lf 9298240007368016167084) (lf 9076680864566774104072) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537246859) (lf 3440993) (lf 10537246859) (lf 10537246859)) (node (lf 34638441930791) (lf 1080973869248479248) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 1130538755527983112) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727597867061) (lf 8560027918612425900046) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782145171) (lf 109955995164688) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 136351656640566) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1130494776941264932) (lf 1826975) (lf 1826975)) (node (lf 136905775554793) (lf 7231862349700968775702) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413499013) (lf 783713201077731358) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1008900880973955116) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079)) (node (lf 141304358904033) (lf 8560172045895129923620) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 1153040265016705092) (lf 13221798021)) (node (lf 96218744414351) (lf 1144031964036055126) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783495310) (lf 1144024264971190336) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735727) (lf 6051171644292049518604) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 138548935098396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 698140415144149006) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 7305739393590442262542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 123159664394326) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130538757407031332) (lf 843877) (lf 843877)) (node (lf 141303956054201) (lf 7305793441184017317910) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8486322024707295297670) (lf 810742501865848876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 819750793988456494) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1044953871208480856) (lf 16577781959) (lf 16577781959)) (node (lf 3260675) (lf 8707800041680603316260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 8560262142076933308496) (lf 10134610055)) (node (lf 12282388627) (lf 1144052856904466556) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 9150666047623862812768) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 6789149493632830849036) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3422724115) (lf 3277175) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 11543248940) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 1130538755930636302) (lf 16711885001) (lf 16711885001)) (node (lf 113039213253971786519593014) (lf 7969930266636251168782) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10671546511) (lf 13423108168) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 7895990175650529263644) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887)) (node (lf 68727329366077) (lf 1153035863883120662) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1908921) (lf 1080959575597277230) (lf 1908921) (lf 1908921)) (node (lf 57729796874249) (lf 9150593962542034059310) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 1108015258624950299) (lf 16712016103) (lf 16712016103)) (node (lf 3244301) (lf 8781713118765142343716) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 7231952430489609371686) (lf 548869)) (node (lf 3154485291) (lf 963869287243235380) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 7896026217641687826484) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 1130537662861443182) (lf 16175145161) (lf 16175145161))) (node (node (lf 13356032135) (lf 3195205) (lf 9076861048134287851600) (lf 13356032135)) (node (lf 29140480991253) (lf 12080021520) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 9372081019704308629600) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 9076861010750892507148) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732695604) (lf 136350985551916) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 761883) (lf 1130494775867523092) (lf 761883) (lf 761883)) (node (lf 140204444672231) (lf 8560262105793049591822) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14966841503) (lf 14362894422) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 7896026204447548293148) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1130531062167699512) (lf 1925283) (lf 1925283)) (node (lf 141304224719085) (lf 1153052356557783062) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3391773) (lf 1153030368606601272) (lf 1597575)) (node (lf 11068532865973856010252) (lf 1080963973643788342) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560226109437932765320) (lf 9298167918430513791028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091627) (lf 1153011673687425032) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 3539287) (lf 9076897092324469669996) (lf 9597722763)) (node (lf 134702859460757) (lf 1135001672419213328) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 891797947497889800) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 8559964868217642598414) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147925125) (lf 1335312) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 117659824472116) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1130512368188047382) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 7305658332095684329492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1466531) (lf 17047249022) (lf 1466531) (lf 1466531)) (node (lf 1459221259681833026) (lf 9150593953745941037086) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16443580645) (lf 1130533261996294212) (lf 16443580645) (lf 16443580645)) (node (lf 140204310388927) (lf 7674674287159932289060) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 9076897063737167347768) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 1117002669690388552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040845521) (lf 9298122883533751631926) (lf 16040845521) (lf 16040845521)) (node (lf 69826438324271) (lf 1153030365385375752) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11611119757) (lf 3162467) (lf 11611119757) (lf 11611119757)) (node (lf 65424633258023) (lf 1144052852273938448) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1130484879725854732) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250566708) (lf 6789149494732342476814) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 819742003734659206) (lf 131952334995472) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 15033172032) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 891802896575283236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956299961) (lf 8707601875600417259542) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10846928735012479320070) (lf 963857187447791646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430052551) (lf 9371846803936382615596) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 140750777180230) (lf 7449927719) (lf 7449927719)) (node (lf 9482770506747171700960) (lf 1153029267752779812) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 7969930297422576746566) (lf 4764803079)) (node (lf 1974447) (lf 1117015863829921888) (lf 1974447) (lf 1974447)) (node (lf 62128917192721) (lf 9298167929425630068808) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 6789140486433576091660) (lf 17114718439) (lf 17114718439))) (node (node (lf 783713206178758790) (lf 3342703) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 10603724830) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248486510664) (lf 1130494775464869902) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66528440377431) (lf 1153022669206519822) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10478020865789331144716) (lf 11677491246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1135011022027194524) (lf 131956428636256) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 942183) (lf 891803996086911014) (lf 942183) (lf 942183)) (node (lf 9187586568371679461560) (lf 8560181045397803286550) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1368201) (lf 1008900885470511148) (lf 1368201) (lf 1368201)) (node (lf 57730333745223) (lf 9371765740242601426990) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 1130538760896692312) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 8560262117887677497380) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 3490065) (lf 8560172046994641551398) (lf 548871)) (node (lf 11611234443) (lf 1008905279020490804) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 1080962874132135988) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 140753864188020) (lf 7449960491) (lf 7449960491))) (node (node (lf 1188959098322862084) (lf 3162439) (lf 9003056061838852423768) (lf 1188959098322862084)) (node (lf 64325255864341) (lf 14362001424) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400389) (lf 138004682096667) (lf 16443400389) (lf 16443400389)) (node (lf 16175194321) (lf 7305577264003856629774) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004465171) (lf 3506557) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622837) (lf 100067235512366) (lf 16711622837) (lf 16711622837)) (node (lf 2056415) (lf 1130522263658627092) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 9076842997451894620174) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15033680028) (lf 16107044899) (lf 15033680028) (lf 15033680028)) (node (lf 1441187619047702584) (lf 7379472335485979164702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1130538758749208632) (lf 1876069) (lf 1876069)) (node (lf 1153060609606910140) (lf 7231871364596804927524) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1335443) (lf 3359007) (lf 1153035866164822072) (lf 1335443)) (node (lf 11611185293) (lf 109964249595968) (lf 11611185293) (lf 11611185293)) (node (lf 15906513093) (lf 9372026952319524274228) (lf 15906513093) (lf 15906513093)) (node (lf 16175177957) (lf 7231952413996934955016) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 3342681) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1144009971319816208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 972862740790706184) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 9076473702282449567758) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 89620801110032) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 138550545711156) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 1130534358420930582) (lf 1843423) (lf 1843423)) (node (lf 66528440295481) (lf 9076734914359372414996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773348923200854310916) (lf 900827138327379996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1459221259480481796) (lf 9371729710346070769708) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676933) (lf 140750642962500) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099197104318) (lf 8781478931584518651940) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 16040452267) (lf 1008923975214694486) (lf 16040452267) (lf 16040452267)) (node (lf 14966907023) (lf 9298167919530025418806) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541540398) (lf 8560262102494514708488) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 25840603766799) (lf 3342691) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 98966515908636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 1130517865075179532) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 7969741115451901263886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419851398) (lf 139648916504592) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 17046683712) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 972867689868099620) (lf 15101321425) (lf 15101321425)) (node (lf 141303956283625) (lf 1153011674626949142) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811120685952352403462) (lf 1134996726899245086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 8855446056262632734764) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 1044949473161969744) (lf 16040927463) (lf 16040927463)) (node (lf 1157564758855909600) (lf 8707755005684329529380) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 1153035867104346182) (lf 2617434119)) (node (lf 3691421747) (lf 1144037461594194016) (lf 3691421747) (lf 3691421747)) (node (lf 1843409) (lf 9298276015816687157320) (lf 1843409) (lf 1843409)) (node (lf 9372026984762366017710) (lf 7969732107153134878732) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 131951999451166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 936833944174329870) (lf 14564384969) (lf 14564384969)) (node (lf 69827109511223) (lf 7674737325460087685134) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12684861589) (lf 13087703092) (lf 12684861589) (lf 12684861589)) (node (lf 4362592287) (lf 136355548954736) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1130522264866586662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024123) (lf 9076689879462610255894) (lf 1024123) (lf 1024123))) (node (node (lf 15637733513) (lf 1135001675037114412) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874309) (lf 8855337970971087274030) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044900) (lf 1130534363923857512) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3383707) (lf 9076770951952484466724) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1153030367398641702) (lf 1106053)) (node (lf 8633859947400709554314) (lf 1116991671687995444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 8855337974269622157364) (lf 119311039013061) (lf 119311039013061)) (node (lf 1126030764565946538) (lf 1152999579059339272) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 1188989885118226436) (lf 3293511) (lf 1153051261475323992) (lf 1188989885118226436)) (node (lf 93091568025198314593337364) (lf 16912449552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 1130481580922486792) (lf 14564237461) (lf 14564237461)) (node (lf 16175177937) (lf 1153002877996924942) (lf 16175177937) (lf 16175177937))) (node (node (lf 1243022085866012676) (lf 3408255) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 499739) (lf 123156980039726) (lf 499739) (lf 499739)) (node (lf 137453853360282) (lf 1130537656821645332) (lf 137453853360282) (lf 137453853360282)) (node (lf 140204310192311) (lf 6051207677487115059220) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1335331) (lf 16644333688) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 7379508364282998194206) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 891820488761327684) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529118) (lf 8560036937906308562980) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 872488965) (lf 3178789) (lf 9076770962947600744504) (lf 872488965)) (node (lf 130303739076749) (lf 123158389325888) (lf 130303739076749) (lf 130303739076749)) (node (lf 15839396036) (lf 1144014369366474806) (lf 15839396036) (lf 15839396036)) (node (lf 16980484325) (lf 7969876220142187741192) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 131948912050192) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1130533257969762312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867123) (lf 7305649321597894688782) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10256777044238822162438) (lf 100066497314832) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 117659958689846) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 140747891458070) (lf 17114587351) (lf 17114587351)) (node (lf 66528305946681) (lf 9076861015148939018260) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15369347237) (lf 1144000075715338268) (lf 15369347237) (lf 15369347237)) (node (lf 15369576645) (lf 9297969755648862617644) (lf 15369576645) (lf 15369576645)) (node (lf 15369543845) (lf 972886381565771846) (lf 15369543845) (lf 15369543845)) (node (lf 141304359002337) (lf 7305793448880598712356) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 12819226767) (lf 1117010366271782998) (lf 12819226767) (lf 12819226767)) (node (lf 122059750949006) (lf 9372026953419035902006) (lf 122059750949006) (lf 122059750949006)) (node (lf 140203907735783) (lf 1153051256106614792) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961448981879698046982) (lf 3260777) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669491) (lf 123155772080156) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 1130538755796418572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641205941) (lf 9002758783581515202574) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 221203) (lf 10940039198) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 136352864600136) (lf 8389107757) (lf 8389107757)) (node (lf 17248821465) (lf 1130533259848810532) (lf 17248821465) (lf 17248821465)) (node (lf 136905641107641) (lf 7305739397988488773654) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15503515783) (lf 1144001175226966046) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 9298239971626505338924) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130537660848177232) (lf 16577847527) (lf 16577847527)) (node (lf 3195139) (lf 1153030367264423972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 9076861042636729712710) (lf 10134560903)) (node (lf 12282405043) (lf 1144046257687216240) (lf 12282405043) (lf 12282405043)) (node (lf 16175079633) (lf 9150593984532266614870) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 9002749775282748817420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250834952) (lf 3277173) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043081) (lf 1130531059349127182) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975162455) (lf 8781541969884674048014) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551816850382935736334) (lf 1335360) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 139654620758136) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 1130537658029604902) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 8781587010278994346006) (lf 2056435) (lf 2056435))) (node (node (lf 12416491657) (lf 95668450885678) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 9150548926545760272430) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 140754334580840) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293449) (lf 9003056033251550101540) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1153051258119880742) (lf 1597573)) (node (lf 11068316684945203691532) (lf 963870386754863158) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 8265105214304626065460) (lf 119311039013001) (lf 119311039013001)) (node (lf 68727060930661) (lf 1153003977105915912) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 3244369) (lf 1153051262549065832) (lf 1138699)) (node (lf 103916265447573) (lf 1134992876326060048) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761350267028) (lf 1130494775062216712) (lf 118761350267028) (lf 118761350267028)) (node (lf 17248952529) (lf 7231799294908138962958) (lf 17248952529) (lf 17248952529))) (node (node (lf 12147925139) (lf 3539327) (lf 12147925139) (lf 12147925139)) (node (lf 516123) (lf 139649654702126) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 1130493676490096662) (lf 1826911) (lf 1826911)) (node (lf 9150697582724241866934) (lf 7231862348601457147924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 16912449603) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 9298059819944828796958) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 972885282054144068) (lf 7852564549) (lf 7852564549)) (node (lf 115457101795695841518534718) (lf 9076545771971115532324) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1153049060304551992) (lf 1409392645)) (node (lf 61026049810471) (lf 963880284506996808) (lf 61026049810471) (lf 61026049810471)) (node (lf 15839297676) (lf 9298059833138968330294) (lf 15839297676) (lf 15839297676)) (node (lf 1957999) (lf 1153029265873731592) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 3473761) (lf 11610988683) (lf 11610988683)) (node (lf 31339772698647) (lf 1135017065582231568) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 140746615382024) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329300533) (lf 8781388847497343172622) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 100615985488007) (lf 109964249595920) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 138550679928886) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 828752501791981604) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554777) (lf 7305649325995941199894) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 125906229502117) (lf 819744752982736926) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 1080958476085624876) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 1130533262130511942) (lf 7047274567) (lf 7047274567)) (node (lf 141304224751857) (lf 8707745998485074772004) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1153049061109858372) (lf 1105927)) (node (lf 131403384938639) (lf 1144031961552699459) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1080987063388209216) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 6789041407241773760524) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911367) (lf 3162479) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 139648446742556) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1130485979371716622) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 7674674275065304383502) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 131955757547606) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 140748495478820) (lf 876645) (lf 876645)) (node (lf 136904835801273) (lf 7674728322658879438870) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368229) (lf 819749701120606252) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 7379517380278345973806) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130531064315183192) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 8781587017975575740452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 9076770976141740277840) (lf 11208351879)) (node (lf 16308953267) (lf 10469212176) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 9298240000213807661152) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662138960) (lf 1153012773467504652) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 82814444134824463330082835) (lf 3309943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 109962706092076) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930377) (lf 140747891392526) (lf 136904298930377) (lf 136904298930377)) (node (lf 113038991888536552793096246) (lf 8560226076996030562318) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12819095703) (lf 13422362691) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 9297942725255005323292) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347516) (lf 1153040261929697302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1908873) (lf 1135002774548742190) (lf 1908873) (lf 1908873)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145189) (lf 1108015261108060268) (lf 16175145189) (lf 16175145189)) (node (lf 3293453) (lf 9003074047650059616292) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p37772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2c793c00d000216ec39c85971e4d3b4e15b80ef00ca018402f8ed3221e44c47468ecca2630adc887844519ce339422085170992041c0a64ed380160adc077808b015e0194030805f226244ec05784451d92339c672840312fa099c1318b5515fe02c4569842f1da6188410e8b591d620d942db805d038205cc1548790a2630e8400582b701de022c030805f001a00042f0913104aa094c0f481df03ca3c047758edf1dfe3ae42dd8597227205341ea8101080a3a4477e828b0e723c9a89cc53508b544c615b805f0016022c0308ceb8346092c22283a1015e1104898911d020205740a680ad099200cc02d8ceb0a2d44c622085e104c60e840579139029e05341ea815d020e11cc8988194a27302bc26483c715fe02c4569815b2261449e483881691bf241446f4f278be606c4128d12b11a5002e15b808b00c60194033805f04a2002c89c80ef00c60194030805f221e3a6c7a9488b916e222a005c251056e022c032806700c2017c746800b1d96068c0ee85df0bb617540f28ef91dee3bcc8938edc8017017c15b82511d1a03bc0328061221e002c7664e8d82fa051c01480e68017017c15b8251221e0e84045806500c21114673800b0986102c0a78b5107aa05fc0c084430bba1ec476c86fb16b5002e02f844500c201948878f271d9e07f4768800b1d1a04040a684cf1db21cb40459122a27b1f6444383aca2733d440d181dd0bbe176c2ea81e51ede3dac7b391271ead3a6e2228e9aa257241c41c51278e5e4422793c08b00ca018402f83a1221e111422184411d9e339c6728ec71daa449c768840d22713a5625384e684a303bc045806300ca019c0308f27225e3a54222844308823a6c66e8eab04a206240c981e903ca15547538e9d224e3a92793c2b701de019403380611e4e44ac89ac0ef011602bc032806100be44ec12a82530bc244d478084c303d2079477f8edf22121c9439787351e0a3c0c355871ea27735ac89e8ecca26b03bc045806104aa094c7808efd03d2079477f91271dbd3c9e15b80af00ca019c030805f1e4e359c12a8253226a15540c9853d08b9359e6b3913b1d9544d6033806104aa094c89f8ef69e4f0adc057805f08823c9c2aa84c3032a05340ad8107020244c2793c441088a0adc032806100be3c9c6738ce5226a3a340809137029944d6045806500c2002c76881f503fa3ac487e8ec69e4f110422283a1056e022c057806100be068c125826303ca3a4c88e810102ba053405683c7099200cc5a18aff01622b4c0908517164a0bec6744e9380be022c0f281e90bc211141d080611e4e0f542678e929e4f017c22080af08e63c9c1e3819502ba44d40a6514185060c4289fc06500ce0184765808b1de207a40f28ef3224e3b7276dc54109d1002e045806500c2003c00580010b2a0eb444487df1032044c0b181950ab23b6a89ec17d089e06340a7911d099244c289dc17d089206340a3911d22693ab6261840b07a9210639787350e723abc7568ea50d56130438f47e38fc6210289cc5d307aa44de2648516a25b05840564f2788e60e9404580af00ca019c044800f001600040c88163226e10a40f48f27022620643ef8889075a168c896513782b6017c22083c702a244d60839130a2573bbc1299014a24b43d41d64e959d42094c7a84e9383be095474a91251dc23a4c87e8eba9d2b44ac77190fd1d2944968928f159e2a449c772513391ca22b2898c517065e05ca897cea304a63d4a896c40d03ea3e42895c25303be07a475e512988de10e287ec28b21f9446688c882ea24f1ce488451258e5a448e2de90f69d3f094c74f51218eea07742ed85df0f61447e0d181dca23b04040a3511b95ce062c5685119922a22e288bc123023a00ca88ac5830dc5444e87f8546a2231dd429d866d0f5d443e0d185e103b9443630c8220a21723ec3fe51098b7643da883c8e51031237647d88dca20b1dcc3c75103920e221a450c8b9122a2282880c827117521464868850a1ff42e445d48a5918622923f3c7e7114543f6007800d0002168c1d581b121f7222c45b883ea1f3221c48388aa8f571dd43d550f7801e00042ca83ab0be643d6443890711a543ce35e83530f0143c6308863c9227244c33e50ef8ba2182a876c4930a2d243e1ca890ea1d7175c38d50e98cfe244e489891511d123b609383bb09491fa63f488eca1ab0d5486a50e7a15e242286ec35121b9439635e8b24a1c70bdc19c8260a1c306940d38342a1bf1dcc1b1863b0f2143263b790c8a1bb1dbc28e86bd0f010b4e1b582d2a1b721e4413c90d104d203e866838c8fd71fac407485d921a217286cc3a30a2d435e3108224a1ab14743108782a1a709dc8694b89869a0d2c5c450d3841a0d6c1a150d182a614740b450cf8ede0c0435e838d0efe433685c8878a1970db41b58bde85a709bc16950c98a3a1e02863c837218b241442150c3923e231e1c687ed8fda22023eac7d5118e15ba860c79d1236215e477885690ab245442a50bf8902128285ec1b9040542ee33e878311d642e6486890aa16f05541b7839102f642d643b90b3922a20ba858c91d1067230c41950af922a244a856c3912157244c48a887690570db4405c34b02a60e44058887f02d60e563f5882a8727054c058816b01e6209c486880a86270e5418983928a970554292836f02f115262a585030a91) (ReplayFast.packedGroup 6 0xb962a3879d04bb42bc45c408b870e1ec2006c597035d002e1d08eac801303bc031806700c200240058f631d4200342258f6a801b0024031800b00ce01947a881e91ece03bc7b180af001a1c940f28f570e721cd47b28f6d1ee2155434f87d10f0e125421f400d8012018c005806700ca3d440f48f670b760024031800b00ce01947a880611d42094c0f48f6701de3d8c045800d0002077c79f85970be6234c3ec8839035e086410e826b0d2e3da2005c00901de022c031806500c2002c7518f530bc207a47ba81df03ca3d047ac82e504ba11447bb42e58742017c39c87350e5e3dcc7bc8f7b09820f542028f5f21fa126478c425d9eea16ec2cb8f59001a000488485f31ebe234c3ec883903620a2c1468f1909363de2005c00900c601940308e9b001600240318061088a110c755400b8bc20024031806100be07a40f2800b088a3a9c1728e9c8017002c0ef81e90012022c0318061001a00042228ea71d3216ec2cb85f311a61f6441c81af0432087413586971d51002e004806300c2094c00581d104b90b961d087390e5e3a94757840b05c313041ea425d8e4a17840f481e51d4e210474e400b84a60744004808b015e018c0308cdd03d24424753400981de022c032806700c2017c00680010012002c7778db31b6a40540be82530346097407381e9003200a48348ce520d6176c0ee82db05d60b9417081df204a41b41a18fc90b7a1cbc2cb85f311a61f6441c81b105060a2c795816f0251339602f863f08aa14d40a4400b80ca019c004800b00c23b2c0be8cdf202d002e004806700c2017c0d18ce500163bdc12a85db03d2077477982db05d63b7477c85bd0e5e35aa005c00900ce0184672800b05b60bac76e8ef91d8e1cbc0f48ef29d8f0024672806700c2002c1758ef90b8607446b5400b8016022c2368b349ad7019c03081e91de6022c006800103be3adc2cb85f311a61f6441c81af0432087413586971de9339602f817d04ba0024033825301ce058466f8e8d05ca0b846728dc9068533960c9818d08ee0d84135425d8156097407344038dfe15842f9400981de0194030805f0012100c6b58ecd1ada33940be8149020e3a26227851699cb35b46b58cfa88070024032806100be1114201872519ca10347688e891d9e155420585009d131c9439687390e663b647638ed70bba1aac16f871e99cb130c2678ecf1db21cc43968ec703fa3b42201c06100ca00242228ce519ce022c02f8e89081a3b4422184411daa16ec2018ecf21ee3b24748c48b0a2d100e2228061001201942218ed50882017c744840d1da2339467383a10016022c26e8e911d92100c1ea8b3516ae177418687671d27123c28b4e918b76022c87b4e8980c20194004844519ca339c67dc4cd226d1fbe36c8766881b0e8420685d307a902b613b82ee80130e84077808b00c2017c2f08009015a0b6c1758e9303d21fbc26183d5080a20bc76f8f051dfe3bac3979122905f05f467d80e68fdf017c74981df03d202b417582db001203bc045806300c200340008e890fde3b7c7828eff1d7216f42cb85f311a61f6441c81b1051a0a2c7818e9121ee126c77547ef82fa039c0148149078e2ba45898b5702aa0de43b48177105e064c5a187ef0f8221dc5ac8e9f869a0e42749c1d101593a26744902920561cb48164e899d1241f439890829d131ce4397907e9acf44ac43240ad8012068c1d0800b01de022c057806100be443c1298255049607a40ef81e519de3b7c7808eff1d722cd46b38eeb080a0ed477e80ad226200cc0808e909acf002402f9135221d33ee014814899d7241446847df8fbe22b427340098bc20e84045806100be1114004910f05b60bac0f4844108da0f5426184c90286337c3b48b571ace33f467d85168ffb0864135400983a20024045806100be33aa004c4450bc20e84045806100be3a241ea844308e611d4205840d1d26443c16d82eb03be3a7c6b3800922463c32004cd6722123af42d1800d0012000413581950432058c0d787db90761f6c3fe80b89d3f3c3c78a8f089d2707442f0805f07423a241ea840b1d263a3e080814c9d131114005808b00c2017c26184cf078e3a2488782db028607a466f876916ae359c7878f090e723b92744c3c703a2022c59a4d679ace3c1c3978ee09acf1cc43968ee299bf15640c947b18eea1ec2433c8e510cd002e15b80ef011602bc031806500ce018402f800d0002002c6b38cdf1ec63a847ae8f5104a6068c0ee85b90bbe17540ef81e51ede3d9c79f8f570b2e1cbc2f988d30fb220e40d7821d085e3da266fc2b700c60194030805f19be3d4c897910e99bf0adc045806300ca018474d8cdd8742018c030805f034617848878e9f08060f5422284430882337c66e8eab049607a40ef81e5015a3a9c74c8e9d0a2e122425c80331d4a016c793828b1d11359e15b80ef00ca019c030805f1da6359c777901504a63a326b3c06500ce3b4c7478061056e02bc02f8d669dd3120428b4e8f9da6002c15b808b00ce018402f800d0002068c74781dd0b72177c2ea8ef11dd23be477981df03ca3adc76e85970e5e17cc46987d9107206bc10e842f1de93bc602f8e8c9d1f3b4c12982551d1e15540c9818108b93a3e03080671dee0adc02f8ef11d1e14d422e4e8f829a040474781e51dba022c033806103d2077c7798eb72263)) (q (ReplayFast.packedGroup 6 0x66c03280978b963d4a04ac0950002025a8f2c4070c15478e43a91d2a3c3129c8efc2b7029947760fe8fa6a397101c8e551db8b9646647f151cf856e0afc8e791d9899e3d028ebc19b0ba607342e38fdf0d121e8430583c70e3147563ad8fe4a3a722bc27351d1842a0d0a8e7c5d307420f5438f84070d563ee48e68fe09dff3bfc44351cd807a46028e5cfb923930e5c8c951c7833617340e651c5a2f23f7a8e1c1e91f25470601e80391e4646fe24b8fb89e07066c15f8f03012946f601c8ef8a3771e842e6819b07323d9438e8583094e19bc1e1823b2373225c8cf81caa36f02548d0c7f910ea2264793519d8732172425683c2a3331d0c7f24f75a3423f7402f919d1c4a01ec03b807900ea3f247a08f931eea3ae48cc83d707ce3f6424a8fe1236e07ec7ba8f931e823f247d382bf22ae213443a88db120217bc33886731fbe3f942ab91b90e8a3f8c25986a50dfd46e63e785010a6e1e8424084daa33346647ec84951fc2448c48288d10be646de39a91ab83f63e9a8ccc19b073212bc1e18897116e212c46c81cb0be617c412187250ce246628ced1a123560f5c1f583ff1f923f6404380851f263d0424a8fe1092e3c8c8d9919d0e4a1c9c7f18fe5098246d62ab8500a33b3e9c440cfd9233a22028b6d16d109922067ec8b4b1fca0c4c2ab888116d2220c4628548a3670afc39a828f23633aac8ab51aba3423f7402f91ab010e02140408f931e823ae42e080e91cda46c4791803901261fe43fb8875116e236c42585f30be21c94338867323333f7c8cc8fe4a36335346a5816d032a063429990baa35746848d58fc90b7e017c8d7d17f012546b644789050fe2024a8d5cfc90112179400b80230072459c791816d092e3f6421591ab02520c3c8b48b56a35716fc1cc85e500be3e9c39c912f11a2241444783c3095e3d040418202a353170439280931fca1fe43fb8875116e236c42585f10ce219cc8cc8fde846708cc1158342a337466c28051a7a2863f828d1c26716a946868d091a2a34b440c44851a380be38947dc83f7007a44f60498397227a1fca8d0cfb900f201ec7e483dd1eea0e5c02f8f79074d467e45b884aa33b1d747f24f799ef222128cdc5571fc946660cd81cd22de072c15b8fe30476175c3d08f65232f160c3375195886a3ee48c9c03d075546462c88fdd0b2a10d47dc44bf8b2217ca25dc4bf0976145a8c7d1890be546362f9918b9e32462676988d0a30f0b7c7f15185807a0ec47dc5183833617042b75181872e167c1d6517f8ff245f643a88991e3145ee1478116a2f31e847f244d982de44c226bc4d70a1a13628bbc48109a945d635585b30b1945ce0318137000a024a8b8c03d012545be1669156a2db21d446d85eea2d70f5c20285f30b2a3ee28b4c7390e663e9c1518fe0a2cf00ec01b8e6ca2cb0e641e18135056a22528b1c4af16a145862e484b30785457e897806722bb23648adc09322b322dc3fb42f58bba01ec1ea42f385e60cc417a4eaf83323aba8abc19b228945560a6801b0139454e0cd82c1039a3bf42fa5151908e453e47d8804a29b130c1ea514b802e05228a4c19b0396451e7808092a28b170403781cca2871aac3a0871ea27f066c07d82bf039a44ee09b913790920ad6472881e824f06e409382b1856a0ca4158513582aa1dc4291837d0f3642c40bc51118a6a0f1c2684c118a76196c3d44bb7870e444220cc4190b52182a5d8c14f18220d5c5d8414f869a0d1c1a48bb68297053c011814aa2630404094485391de214a897c5bf0be5448e4478f26a2131cec7f250fd840e0922860c5b7038142ee2488516a133029c06450838d561b8a835c6ab208f16cc3715037827204141598310a06316dc09281c0a05b0dfc176502b820205222b9c5710ae619ba814c2490ee24302812c87511b540562d790f09ef324147bbc88f1e313dd62df85c1202906be0cc8041043a06ba7b7c125055d3db605380e68e431dd43b987ca8e3b1c742be87209ed7068c7b4c5df03b93d9e48f8873864a220c43949199232218648188609ecb175c3d0871a9ebf1c6c38c82eb09a53d7624186b291eb241c47a4f59853204a27abc1a5041e00ca77cc0671df13d4e16081cc9e5700942c64f278b9a3c661cc83c09e2b09643d2866e9e1f016c2504f0d9e1a1cd439990369e1b411c39c90989e130e6403983c29e0f20f447bc8e511ed3c16395872920613c0e0e68f01a18a1fc241cc8391dff241c3f94efda18a234244eced311393be61cc83c101223bde44789050fe13bd61fe83e319513bce6c6828b1a2d3bc63b790ba9ddf19b407384569dd716343bb8ee58d5e145a0d9c1990082165c0d94ee38836182a770c32510ee24544344edf89f21f42485c36d07191f9648587e51176151276ec34d0efd3b661cb83aa9daf0e641df4ed5906e3b4e482888e9da306640d7477f8ede1dfa767c07701393b363b783530efd3b1e3bb8ec69d970e5c2ca83ef07553b1e35685169d5f0a2c2cb804503613ab62ca83f30be53aae1818843120a218a754c6df0f193a9e29f83890f5d3a9667285449d470ec421c4ea18eea14dc38b87ac9d3f0db474f4e9d8db61b342c64e9b869a14642908d6b8a8e33961c88cdd9182230c43f48418ee61b443c847d98ef214ec33087af0666185a3c7c7730f1a1e3c35585ad0b19102e00a87d90fad) (q (ReplayFast.packedGroup 6 0x475c7c982bf01023ae4032819b1fb6174c89183d70c1619c434586931fbe3f742e382430c1a48f40e65147a3ae3e4c7d38e251fb61d7c2e983a122460f5c1ea84a723b2451c7f091f31fc60b847ec83f51f7247a48f251f380ca172c39591f2a28f1d7c89183d71fb6174c2d391e90c150b9629182e48ebf48bc913914700be3f248918fdb07d20f7c7ec8fb90ebe1d243aa84971f4e3f8c7f08f23056213c41479243164e3e4c25980831e81489e917914700be3f248918fdb07d20f7c7ec8fb9092a125c7f08f23244e17542e88f931fc6490c91d8fa6a4870a3c395923ea44f3f2489183df1f723f6c2d483d70c1647a47ed51479f92448c7ed9227228e47bc7ed52418b3e1b1291fc2c11d56025a8a3d23b228d20064828800a47707f47ed48e391f6238a89dc06701f60b34259913b238d451e7e491231fb6451c913cfd907d2489a8a3cfdb244e3f248eb8f9322460f5c7ed83df1f7216a424b91471d7248fc91d860aa47f1734039819b0ce21a2c3498fdf1fba090c30681cb247b1934473c84d10ea239a8a3cfc91fb6448c1ef8fb9228e48ee2e88fe3092a468679191a11f4d451e7e491d71f26451c7a08fdb22460f7c7dc85a907ae182c133868b105e48de29a8454a28f448c1ef8fb91f4e47040399233108a241c40b9146a46b2134362887511f14836039920ca3b7014404e51d783d23f6a434c91510d20c928d0c2b11fc20a3c3958b2ca2f7207c47287f490370b0c24a91471fc2206c352872b10ea240437f5147892e12547918fe101f645ea891cfdb2342448c0fe80871f26020475c807b1c4a02147a0805f002e00847d391d723b6451a910c6010b19451e8a38fd9057e066c78181cd01d2210c4248e6d120a23943f8881f012645cc0028039096204cc7918fe302ea05b43a191b70321451e8e09146a3af3e4c7d38f41057e48842e585c71fc63f7c34591e51f7200f404987f30fee241c45b8887109646047f08fe50b4e1aac8eb51e58ba64792910c2bf0336174c78181cd01d2210c73689050fe2024c01e80391f723c8c2d4840702da182c13480c8a387093c1a151239fb646840fe9122a36f14bc2ad51858d561c62891c1ff1f4e3f2402f8e2523863f640f48f93239e3f8c9038f4100fa3ae48c28743236e03a48918e6d120a1fc4049803924423c8a8dbcfc9236e38928c2c05f1f4e38948e18fd91f2646148d65207895e48d28dbc05f236d470e02f91c30106481c7c951478e923f8c8a38096a38747047d3805f1e8248dc8e15239807246b291ac399246948de0498f01246548d62e6921924670afc8e35231809a0272917ce2503fe3f6a916d15101a947ce04b86a50dfe47cc426522b851e2a1a8e7c073239d48a67918fa71fc20ac41478b24a3433f6c8d0922783fe38928c3c4a7095a461c0a65219a33e0f0a906d1c7012e0adc9068fe2a3d7221c483807323d5485e7b68eb8a423012c04e51a19fb607f48d08fa6a397241445484e6a34348448d092170ba60e848e585650aba07a47c9806501261fdc45b884b012e07347f191d90e7a0f547f084070b3e3ee2908d211239646849138f4124323f8c90b80930fee22dc42580972385486690b85d3074215942ae84cf07aa101c7dc859f1fc21aac38f82b705d63e4c0329218a44f472c8d0921700c6024c3fb88b71096470c8fac5650aba475615f81cca34347547ec8fc900ce46847f1919d112e22dc42591f5238546868cc91a0a3ab3f248e091d4a3fb125c24c91fd1f71489626282df0295488e11d864ca34346847e44299853e0a641a151d580ce472c2ae91aea39f46748cf8096a397473c8e591d4a44305b40c681950302156a04bc19b012d472e8e787250c1217f40f48f93033601949108fc907420f548ec921701261fcc3fc87f7120e21d445b8887115e212c0e685cb1fc61d248e58fd8a3b30b0415f91d91fc548860f48f9300ca473c8cc8fe323ea213443a889923f23f648e09146a43f221c48388ab09d50b6616b82d90465487607d8136a39f473c908c0652385473e0f48f9324223f248e78fe3242e451c8fac5cb033647d290dc16d031948562e983a1242948668a381cca42f174c1d08d4d1a9600f401c8fb91e46101c1ea8491241d4856208914ca423019c8e78fe3242200f401c91c11f723c8c7ec919d095a223c24d89051fc222a439484e6a4270e641669161238e467e8cf8896a423473c7f1806701261fe443a88990b923c628eec0650125473e0f48f9323423f248e783a10ba235346a5803d1f72101c1ea84c70996145a8e7d1dd00ca024c3f987f7120e22dc443884b239e01940cd85d1039a15a42e38fdf23261a2c7dc91e58b524792907c5350a2d4836262814ca41305f47b651a183d23e4c03281fd1f4e46849048fd90126461601c8f23007a3ee48c28b5709361cdc7f0520983d248247c9520b80ca46b2904c065240f47048d6d1ad1e4d48162a68500a407024c3f98907110e464a170c3a10ba2104417052018b8a3c628bed17d109947fe126822d0156085a8fec59f1fc147ee380858ca3f3019c8ce51f78a761ec28fac1cd058247728f9c875120147c648388c90add3b7e3c38edea3ab47547d351ef8eb23f928f6cfe11f72126c79151eb91223c9a8f4c69b1fc908ae029816d015208ac06451cb8ba6472c1d08e9507a9479e3a78fe49ea7) (ReplayFast.packedGroup 6 0x3f847c985930b8201942f991e7244d4706033924b244d464e3288f411046464c7c983c10b8238940688fd900c645747dc91c1244e3c8c0499167206e235c47288ad23a947be86d838aa3ab05b40ca854109d5470632885c10ff21fdc43a88b711b6212c2f9916f0b263f8c8e08fe0a327079441143c1904603447ec8e250ca21c9439687331fc63f847f286ab23263e4c2e0806523aa3d0416f91431eca17747ef8fc923720e6475c807d1d1e3c8c1e09226a3ab19443968fe30e663f848c98f9300ca47048e5d22701263c8c01e849b1f71470632891931f2617043fc87f710ea22dc44c884b22ae0adc8a185dd1f9246561cc9214a327177c16e9142a2bb00f48ae8eaca2cb0ec421648238ca217944118202880712c4201482381a2208c04385e10ca217941d083d522ca10b28c1c16d0329459604383a10bc20ec41ea50378ca2232691d85f2904703447ec8e251f4e19442f28fc910463d0481b8fe31192080a81bc0670ca21ce48ce84ad17db472c44748c99ed2496492e48239c4a3f2403380d10ca217942158fd9240e12bc7c9916517da094c93247d7859a1a8a068c6511c4a0344253919509823f8c2618f4108063e9c0f28f9322de0b344218849120a23943f8881f22e5100e39782c310460b6e2de840281a3389406882db00ca1a8e0f28f9285b703448ca8e250ca21a8c7a087d7206e23247f185bd05b6489c79142db810a194474782b705b63e4c0cd81cd109a21d446d91fd0be5232681b91950d463d0404280d11c4a19442ee82df228607947478fe11f263c8c2c985c1007217cc87a88c8a06f352c32890371fc63f943938fe11a9a155c0c9848d22f314f428b50378e4a46543518f41010a03446a685dd244a0b7c38e91431d1e05348bc8ea7062240dc2ab916b86ba06523ebd1950d463d0404280d11c4a19443f987f90fee45ac4838875116e3e4c44388db1096066c2e081cd056e3a3c791803911923f8c3eb86510e4e3f84930865107570e5c2ca83aa919319442ee9123228610147f08fb90b263b623ebd2630be51a8e3eb80d1232a0e8432887f30ff21fdc4838875116e232446d884b22d63e4c0cd85c122de072c8ab8fe3056e1d342ee91430e3a1c7c7f086a30b2617c48bc8fdf0486190c75c918301020e5c90183d4a2d71fcc4838887232a0e847128651010e17841ea84051f723b7e1cb8595232503467d380d11dbe38940328f9300c63d0402f80611d72094c04a8009241239b276fcfa701a21f5e8e08e2481a346541d08e250ca21fe4068887500be0194031806111b63e4c7a08eb90bc2094c1ea8f691fc616f4397916a81a346541d086510ff21fdc43a88b711b6212c06880850fae3f8c2de872f012e45ac7c985e107a91f5e32885dd22461f5c8b585bb0b823f7c92c8f928faf19449289255056e0bac7ef8f930b7615ae0cd81cc81a31fdc45b884b0ff221d446d9195074219447a08edf05ce3e4c04385e101a20f547f185bd22d50b9e0cd85c123a903468ca85dd1e82389476f87f910ea236c3f98907074219446a5808707aa10148b58fb90ad215ac2dd803d1fbe0954228844d221e3ae4173818923de1f5c58d8af116c204b406880149dbf1fdc45b884b0ff221d446d83a10ca21c9439a872f1fc23f8c7f285dd24a2495415b8fdf22ae16ec7c9808707aa10147dc85950be219c43398edf1fb9498e2c99262a42f1a3413551ff8c2647fa8b2c23b0ca216fc1cc8e2500ce0f0c44789050fe222444838887012a024c002916722ca46468c88175019e485a932c25508b1498e7f0859524c312547dc525f8732495e15b9257238d49761298458a4b712547f0525984aa3da28dcc19b2402090c8dc5195a32a3f221e0c3c10ff1495e42683c190ea0f0292ac6510e4a1cd47f08fe50d56494e3d08718a3834704049524d9cda459c8ebc0e901210f0644c83c09ed3020c0d182eb1ed146567128067249a024c01c91d71e4546467128651232246547ba52518ca21c9439a871f0d563f82927c7b504d54936712806724971fe443a88990ca249262df8f18920317040cd81cd109a21d4201c8db1202100a411c8750ff2208c8b9455f8abe17c28bdc063244e45ec90e524782da04a2922c5930e6644ba91ecead0be63ee491dc593245f126c7f052278072024a06ec0dd0065485625783c2a21344247f048b58ca2021c24a8f9323663f82451c4b50a16228c48188b4a40710147dc51ef8e8a3f928f6c5bf231547a64688905111e0f02812c7f9204a17c28f3d0250ff14766336808aa3af19441f58399092e47f47dc803d2405466677f8092a28f21342b78875119d3f6e04292148ca33f6c0fe8650a2470e8404284cf07a92386306864d0ade238448388c88ebf01bc89f46519fb607fc8eb8f931f4e1d7c8918fdb1c4a01943289147010a3d0415f91991fc6172c8f78fd909620fd48f9913f23d946667ed91990ca1451e71291d71f263e9c7ed875f0ba60e8489183d71a9a352c1ea84a723b214d48a38fe123e63f8c8f2c4c70a2d451e7ed91e70ca3475c7c98fa71c4a1d7c7ed9147010a02047a082bf23ca169c7f086511fc60bcc3958b3c8ca3448c7ed85a91f720fd47ec85a51fba15d47d38f4123ae3e4c15f8eb900ca1d7c2e984c10e321e4c8e2819b0b8e090c30681cd11ce19428f2cfa71c4a1d7c8a380851e82)))) (q (q (ReplayFast.packedGroup 6 0x3ee420484e7094e12c417a8fe29eeb011c1d54f6582da04a401480c89d2b001c0fd8e949db716f42f3916e9d2b194400381371c4a3f8c2de881d1f4e17a416d4e2588260e8426082f49103194439c88811fb133ae0ba819285d30ba40bf8146904716fc4118ceb225d240605080d691930dfc869488f82fa039a40ed2630ca104de328881d026e3f6439c87d6826f04dc003881d111e46aa45ac875109922b63d0871c911f194439a84991fc122063978fe30bbe13141759250903b19447e4881d1fb20f9c09b85e511022d5c211865107ce16fc1cc91e90ca20f9c922922e910319447e4881d1fb20f9c2df839911023d04257888e91530e140c94881910219447e4881d1fb20f9c00381370b7e0e6403b8101230e223e5f683c29103207c3288fc9103a3f641f385bf07323e9c4408f41095e486417348819f4e3f2440e8fd90ca20f9c40f91cf1fc6001c09b85bf00ee0404411890511a24914884482383360e64421888f039a47841e1481f8aca3e4a40ec1371f92207432883dd237d20762b28f93103a1f5e3eb8fa6903b47f400386510b7e17cc468890510860b9c7a080770202483240dc5d724a5205e77e85f0826f1f5c09b47f78c2211523ebc1fb000d04de7e481371fb23e9c79186510b7e15947c987d71e8212bc89f47d79fb219442df8f2307ce3e9c39c85651f261a8c7dc91cf1fc61f5c48288a911a217cc92284bf0b1e3f847ee8e950d560e7c32885bf0732495c00380770ca216fc0a5814d02fa00bc75c91b91fbe175c308858c8faf19442df8f768d47011c75683c1a1ea0eaa09bc1371e463e9c00386511f920f747dc84951fc201441eb85651f2646cc7678f40826f3e9c3288fc9026e3d041e08fb90b2a15947c986510b7e17a47f186a3225e17c439286711fca155c0c987cf02fa1e8475c91b91fbd1a8e8f686508bd31cbc04b85e79dfa17ca2b2c1e7000d0f060038495083a48a21d6d18b0be104de7918fa71f92001c09b82db83ce3e4a0eed1890be104de328839905ce46cc4228fe1120e12544438fb90b2a011c1d641358a6a1352068c23302e20322003ce250ca2001c1eb83f707d60ffc7dc8fc91fb20e7c068805f00ca018c7c98f410bc24532068ce250ca2001c1fb8fb907fe3f6424b80d11c4a194400383ff1fb20fac7e483d7026a130c7f2875d236904d67128f2300720344328800707fe3f641f58fc91e8203ec09a84a709823f8c3eb8137103e239442491570d4504d6712800701a204d417c86511c4a0ffc44041358ca20fdc7dc83ff1fb20fac7e483d70bd2179c09a8fe30e4e496a09ac39f0ca217741ea8081010e3ae47c98135108624143f8808f1eea03a421a8e6c826b066c39281cd03960adc12191c50e3903467128651000e0fdc7dc83ff1fb2125c00383d71c4a19441fb8fb907d63f241ff8fd91f4e0e7c79180d1098602141ea85dd0bc23f8c7c9924324b503467d38e251e4600e4003865107ee3ee41f58fc907fe3f647a080d1094e13047f185bd1035034600383d70ca238941f58fc91f4e3c8c1fb8fb907fe3f647a088b5073e17941ea85e10405001e71281dd1f26019432881dd1f26170416d83c1094e03447ec8e250aca205c79180071e82133c0428fe312020adc88e81351f7240dc46b88d911ca22dc45687f702fa3ae4926816d1db6065209ac651072e165401e91251d59001e40b8f231c4a03447ec83c105b607747c985650ca217048ae8fb91192194471283c103ba3e4c2e0819b094e234c46888d9120e241445b8887103a210c3fb81cb0126025411d8007000a459c8c88134902f38940688fd907820b6c0ee8f930aca489c3fc8875094e474a2b2c4a70ca21c9439687331fc63f847f284cf0d563d042b28f2322d2126c7dc8595007a46a47ee85ad0fbf1e1c37141dd83ca07722b2c6ab0ca200e4913917b01f61fcc3fc82b7120e21d47b28887102e236c7ef85bb07563ee42018fdd0b2219cc2f844038f0e41ac141811685b70f0425380d11fb238943288fc9073216fc03383c3112e223c45b890511b21fc492291cb1fc107761e084a701a23f6471286511f4e1ce42b2840300be019403180611f263d0475c81a30bc2133c1298fe303ba0adc0a182db10ea1fe404a80091eda39b2201cfa70aca03447ec8e250ca21ce41e084a71046100c2678fe30b7a45747dc903709971f7c46b4403878219440688fd91f4e15947128f4108063f8c26384cb1a9a352c28b4f598346080a411cfa701a23f6471286510e720f042538f23244e478c3fc456581a23f6471286510e720f042538fc9073216fc03383c322ba225c4478fb9116e241446c87f1097e024c7ee843522cd0f060688fd91c4a194441183c123263d647f185bd0aca470404281e51d1e3e4c15b819b00ca0734426887511b648f28e0c5650ca23d647f185bd078203447ec8e251f92019c8ce8897116e23647569245245e3ee22b2c8231c4a07947c980650782194471280d11fb23c8c7ac8fe30b7a489c3fc887511b617cc2b287f7116e212c411919323823f240f28f93039a0adc0428d4d1a96479e0a6814b020e45e28e0c067233a3bdc9134f59a326208c7128d4d1a960b7c8e08f2302023a3c0a58021002e017c042807d02fe3f2475c924b249a05b47ac823301914706411919305be0f04712865123823f242ee914303ca) (ReplayFast.packedGroup 6 0x44dc49c8f3b059a3eca89bc06b1272449615f82c11e9924e60cd89390ad61f84425510983fe442403b8ecf00360524891c53d08ad448607581e71cc9442600380771d9e0144025801b029205d40a682b7221200d41ea8f15218216e48908ebd1d7e3ad433b8ecb21ea4322890c077056e442489080eb1ce2399473a8e6900d615ac33b8efd2191448603b82b7151a44267f190f301d602848848fd99fb23f341f78fb6a21f01ac069914f108e15ac45585c11f9944261ea8f150b723f84035856b108e453c06950f39ce20fbc73450d787f20fb47de50d589c22d42869d0b302f143262ca85f0a18317641ea50319f560f8c7d24fe59d7a0f8c75b4fe39d7a0fbc75a4fe19f2e0fbc7c74fdf90323f768cf88aa9fb30f8c1ec8fbc9f931cc439c8ff89f7318043a487550d6616327d3c50d08ad3e4e12180d522a2072a791cf231f960f8c7f34f659eca3f2c1ec8fba9ecb0fb41f08fb69ebf1c942804f5d8a5e115a793cf2507c63c8200ad10700293c8e1fc83e11f993c562f083d49e0b174c1ea4ee38bae46ea201c73b08053ae62ef8f5e9d5301f48aa4ea78b82454a750c06522913a561f5915e9d1b0684818439386aa0e4a736c0531ec917a62e085e89a9b17148dc4d4b80ca48fa608c3e922c5245603e8e8c905f01f4417490d83464482483c35721ad24161f3924492070b048f948fd80ca490a47dc06f23e923be1cf917491cb01cc90948cf87324582466c0732465232e3938f0491871a3478a400d83320032460c7731d5122de2d48ee282d3054c0b4417782aa05da0bdc15502f51e163b78784835b06640d641ab833206aa0d8c199036105ae0a9816a82cf054c0b343a7872e0e9a1d4c39707510ebe1cb83ae85a70bec169417982aa05e20e7c19b039d071e0cd81c687870e641e141cb8336072a0e4c19b03911e663b887988f3f1dc43cf479b8ee21e6a3cbc7710f2d22ce3b790d491631dbc87947818ede1e021e2c39907891e0e3b787828f3b1dc43ce488387e63dd241ac883106920b6441882c90eb230c46047f990ea1fe23f0c8b70fc1225e45b8896904322dc4104809916e20223ffc8b70ffd226e477889a901b23bc40647dd92061f72435c90d10d5204648688108a17245428540ff922a03fa42fc91510bd09d64728274913f239447e487191f6227a3fdc9070ff51f4e48287d28adf233c2b7486f919a15ba436c8cb0add142e458850a90d722cc285432590e20c9242dc86d0649204e4378324902321ac192427590b609d207fc81101fd1f7640980fe802b1f7400a47d38fa600523f0c7e1002924062c1863c91b701b490048ab80e6471a17ac3a105e921361f491f890870684860481f8eee3d720d7c59d035d20763ba8c10903301cc793400b810a002a085c15f02151ace3bb86b2842f069410b47a98eea1ea23d6c7750f591ebe3ba87ae82e7056c0b941c18342070230bc7790c2d1e363b9878c8f171dcc3c543d587420f52140c1a7050106260ae81888f231dcc3c8480586b243223efc53b23b11f5e2ee91228ca306948ff456587063a8226cc7751d4d1336043910e899701b40398eb0826f0ce419982ee800f001c7e4813700e6207a1dfc5bf0732463c1df42db89021342089c2a709b1001e2b28113000e1c9440c8fd90986466a003c6510226159416d85e122463f8c2de800700ee0e841ea84c31fb2129c2668fb907e6132c75644cd822615942f091231fc6001c03b83a107aa133426181eb0ca217946a58d4d1d261d9c85d91a085b7044c16d856509863f643288f930b82001c03b809d00a201347dc8f230d470fcc35142db8fae001c2b282db1fb2044c03b83a107aa17647ef85710afa0bd47f186511f2617040cd82c1100a3ae43ef81c9047620ba3efc81d000e159403b8651109a210c43a890511b6218c2f783030ce60a0c7f28fdd24623c8c1478fe10ea21f7a402c0070aca01dc0358243012e211c47d8805013a006c02581491cda05d448042db822619447c982db07e622ac7dc48af8f9e1b443e648ab800e1594443c07723b50b6e089800707420bd47f186510b82221c75c806b03f63e9c2f491530b26164416d86711fc23f74297853b1fca1e1c3e648878226001c2b280770ca2170422782db0be6234c48388871d2a0272440c30d16ad0b6e6a586511a9a164c2ca8fe11d263ee2089c00708263f6440c811305b520662b286510e721cb43998fa71fc63f8426785dd05be450a089c3d7000e10247dc86510b82044c2ca90f7039b17040cd85e70399044e4578f930aca001c15b81eb1f4e220420983d700ee10247dc8fd90ca20f1c0a680f902023c8c0238f75110e222448388e511562064275811320d7150481bc163032922be15b800708123ee42098fd907ae19441e383c9115e1ce439687331f4e469c7f148af8ca2170415b80070aca01dc0a681010d463c8a2b2c565000e07ec45745ed8ce617b27a0c06f0336487489b91449d2b001c328803500a23ee41f983aa915f001c7a08f9300de194445783d71d2a3f641f98fb900a23e4c003806f026e3dde03d809c9d2b3d047c9806f115e0f5c09b80071c4a0bcc7c98fa7057e1944003806f026e38947f1872f167a01ec7f2875124623f848d98f22915f3a547ec8f41026e0e8400386511f4e1ce42b28f930336170415f9145109a21d445788db1d5a)) (q (ReplayFast.packedGroup 6 0x11c76c488380d622b40a682b70ad6212c8628883112e234440c8fb70b2a17cc39a84991fa522b6035815f020a0404441856b0396025c15b823b0486052c4568e7510323b4c46885f30bee164c2ca86711f8a3f0c39f8e669ceb3edc7908595008e39ce2f98d5391a6440c76c48ad8e4a354c40c8ed311a239bc8648fc51f8222b47e34e6f8e4a001c33886791cde1c743ba8389046609aa737d0011cd308d41354e679f8a3f047718fc69aa73f547e888ad1fad220e422884b2206225c40c8fb71eea3c82115c0d1080601e41eb822b102b3f347cb8fdf056e448c0a5422b83f60f5c003822b1f4a3e342df88191da6234421a88071f5908ae20e83d704563e447ca806d0b7e3c6439c8ed311a212fc21a8f98845710741eb8007127208ac7e588191da6234421a8fe9100f164433c85f0845702641eb873902260adc115814c822710d4089422b8e7201ac1eb8107086a044c15b82c1029608ac40c8d4d1da623442fb84bf120a19c48008ffd1ffe400c153c73b1dc508ae0c08d46822701ac0e6856b0b22212c7e788971031034620181fb00f2026404d83d7082610240688f8d1f5634fc6a08fa31f5201ac2ca817f020240ac0a682b7070207347e4873305c63ec4089822b068505fe7d585c11f523e8c78e915f11061a8c2ee88850e4a1ccc8628fb10ad61aac15b871e81a30e8400388071aaa354c7cb8fe71f7a399c0a4814d02ea05fc068809f01522054792816d025209dc1a182a7032a3fdc2a0859f0e6e13ac87c83a6902b0adc0358d531aaa011c40a80d70476090c7fa83a9110a431404b8ff905c608cc90b8ffa81a300cc0d380d121c1399e0808107093d2056401914f2206211c7f28ed8900f0e8440a8f951f1e1ce42ca8e671a86201c00091830a82487c76c4e678b2a1ce46a78f1b020205b40a68129056e0a0c181886522060e9a6a7c8831112440c89988d309d6119c2fb48079f2a1ce44938d43020240ac0198175013e460c0698541100e44cc2754d439f1e3e5478d8f650949205603588151f76224c15b814d0296041c29e8d511a9e145a449c5950bd23fbc2e081cd0ad61c9439a90c51fda3fc446886ab2192206c33b8fea902b17040358739102a3f8c35182b7029a052c0af8101020e34148bc48158e7201ac6a28d43102a0adc8f34815839a20542c98fc2902b17040e6856b0b1e16448628fbf11a208d42fb86710cee3f047e386110f0e18f2201c1fb00f202641eb80071fc2205473384031cd2224c7c88f791f1d224e0cd88931cde0e5c7db4e699cd63994734806d0b7e20646a685951fbe3b4c73a85e9056e234473c912f21921c943388ee31cf539be050806b1272224c7db80431fb1100e1eb8815013210742018e6e9ccf3e947c688931ccd39be7e58f95112639ba40acfcd1f2e224c73844038e72100c7358e6500da473c2df88191a9a3f7c73c8ed31cea0adc2eb88d1029a241425f802f1cee39cc30888ee88071ce40758929151e249454a881500d6224c2018101029a0adc0e6859309363f4a40acf9100da12b42df8f191f3e3b4c7d088d10e7624147ce4403814201ac49c88931e4200fc81882b7058205347ea80f90fc21f4c46c88150be612fc2c98fcf1fae100c7e95031807e24e403580a101d615ac422840b01f205240ba910e912701ac05080eb10323f7c44982b7229e052c0ba80d29fcb15742b54fe38b2a1ce40e64fe180f2102421c4fd99e4e221486287d30ad603e48ef4f658e721a8c54a85c10b7a3e8439d8f9e9e9b17c42fb90c90b261ce475a8ec1092a3aea03cc1e700f1047e08f810a9e93164c39a85f29e4f010c765455f9fa63f5c17ac6ab103501e60ff855f1d7a442403c80071d323ac417a8eb703f6458475942f580de01ec17a90c11d863afc33b8ea703f63aca2afc55f00f23c9c8918ae89e4f05d47ae81929e470adc7ef455f80f2442400381fb00f643041ea85b9039e0bd41799211151a157c0758e669e3f14f41c081888abf2cd454682bf2241073e7a28f391e9201ac12186770396211c86288e311a2157c3264079800e073c78f8eb100f23c540f78fe49e3f073c0038f2322123a640ff8fe51d7a3f8c03d82f52182170424a8ec31d7e3b0416687270cee164c8b69156839f073c0f781cf00f23c5400391db1fb1073e0ff81fb039d24e62e085cd1f99073e00381cf20623c8c7ec849512723c7c231849705623c9c1478b290a9a115a78fd03112723f6424b82b124563c9a49ccff707c63f4a0e7c00722123c8c0fd82f500f63c1486083d50b72073c1799211013a48c401a80511fc243cc07580a1127203ec79283ef1e3d073e79d91491e8a3ce47a68f49224a1254035872f0cee090c0e78f4b218a164c46885ee9e47001c7b281ff1e453d967b28f7780a23dda8a6c37f2299458e2fb846709d1458615f8fdea2bf3e8c78e8fab1f523f24351515d84f2042a8aac6890c1545368a68260a2a7174439e9184a29b0ce417651499e8a0fbc79e4e619cc23d1479f8f3d1ef316fc03680431ef23b2a86bcf451e763cf47a68f390b2a01ac2f44f659eca01ec78290d71f760fbc7f345f78bee15742fa51459e7e3f347e58fa51f223f4c03482bf0e72164c0e651438b5e10f27e4cfc91f661cb47d54ea78e5e3a9a89fc07b1e0944de29f81889a8f351c6a48516a1c70dfc871493980d6) (q (ReplayFast.packedGroup 6 0xbd4732440f83fe427420781e7203a39841eb841d0812425483b84031a7539860288d4380ea027240ace65210d107e883883c881f17046a741f780ea02740ff81e7213a40740fb85c11d0e107c84a8d3b11a6234488182f51e4e41dc2079086883f107c2099087102a41da0fbc04b1a86421c0fb81e703e6407480085c11cce41841f78e609ccf01d473383d70139399e2cb85c100ea17c446882f520ee102404e4d4380ea012c6a1809c9ccb111483b4e618092165c72ecd530be1350e22590a50b760f5c207841f20ee42546a182f51a9f079c80e4d4391a234ea0fbc04b00ea027433b90a503ce4074228907707c6206444b88d90b8207dc830841d212a34ee0fd81f32082400439c85970be507de33b90a503ce4074228907707c6206444b88d90b8216542f98d43210e103c20f9077212a0bd439c8885208207dc69d4d438b2a19dc85281fb03e641048008451009241dc7ef82f505fa20dc0d8404f809e013402590011e6e3a1c793888d0fc63abc0fd90409a7f418484a85950b8207ec82087390be6234c88181f31a77400468ec0491db133862e081ca967b0194913425f84be176c88f4939806604e407348e787020bc2153c2a71dad22b60389194912b151443588ba912708542c648898a1a116a021c1e70085220e28884568f2f16fc2ca918c8d8314f40c446158c2a193e05482168abf2dbc2708b5e89d705cc0c644cb8b4e1272255c38103250ea602383a8874f0e0c1a142a7a2662252115d0ab0f3905fe03782e682270b342588f4081a7165476d404383fe010a068c4e1151d01e620185f6808701e41eb800703f603440898f971f5645847e6841300863f9c3928fc90e6e17747fb8ffb0d56073c38c853b08b5010e7cb81fb07ae104c2048fe71f7a010c2ae85670b8e172c7fa8ff91ff61a343d081cf1fee034c44483a681a744cc47b84eb0d8215043bd87cc80873eac7cb82bf03363af4034856b108a211c424910311c6219c1818305068e010c7388ffb01a608ac59e8ff90e7605fa069c12b05e61b9406982a70c7e1a343d08b5f16e612ac3cb837121590a9e7cb8ebd1fea090c326860d1fe61a548a68b1881a70bcc06981cf02ff3fdc2cf83a681a719c47fa86751fe608d48a6826a8087211c8a78845072e01a407580a100862a3c069812d0815044e06881fb00f20f5c0898eb11d6601bc2e082e7057e212c44b817f1fbe073475b873908263aea0bfc3d70b2616547608eb5092a102475d91951d6d044e06881fb00f20f5c00381131f1a05fc7c782a70b7e3e442098f950e72132c2af85f711a6235c88191331e4e4754732455f800e01e41eb81fb1f1a05fc15385bf1f22104c04c84cb0b763e6c2dc844d074216f47cf8d3d1a7604ac04d86710cf23e847cc87a10c22230c337824f0abe3b94391455f85da069c13e8277006604a40b6912c89973e5439c8f8f1e36353c6a142a783f63e340bf8f8f0b2a01a41eb82a70e4a1ce439787351f2a3e7c7ce8fa108261aac7c8881b1f36077678c867703b90a9e0fd8f8d02fe3e3c2ca806907ae17cc4688ed3054e3c647c842a783f63e340bf8f8f0b2a0f5c2f988d322063c9c73288d72266104c7ca86a323aa3c6a115c2c3110505fe03483d7081210747c88f95095e16fc39c8f19151e2254769913311a2458a089c06903f60f5c08982a702fe1c941158fa511ca35347ef8fb31f5e0adc38e87a11f6908ae39285c108263ea47e487330bba3ec47da86ab0e3e206c38c82b71f5e1e4c8ab82430cee239c327417f83f63e8c2ca8d411a7e170403483d70be6073476d88d1056e3ecc8628ed3039620641218fa51f5e104c0bf85dd04550a9e2e0806907ae0b9c15f884b218a225c4688819054e132c2098fb70b2a43242f481cd0cee3f5439287350abe3f42153c12b0e723ab415382f31f8a220e2588b368997224c7dd42a78be617dc2c985950cee3f0c7e08fc7039f1aac39d881a822701a40fd83d7081210740898fa51f52239440c8d4d1fbe3ecc7698faf056e175c46889051f621aac38f873b1f69044e2e0806902560b9c15f884b112e20647e591450e72044c73580eb1fae2a2454a873b05e503460fd807901320f5c00380d119c23a647588ebd1d6617040e78eb70996220c72e82a71d6a16542f48fdf056e05340a5810522fa462c0e58f4d0be608ec737488383f63acc0e78eb707ae0a9c75a8815a3d63c9a153c1fb1d66073c75b83d7083a3aec79182a70807234417aced310310a9e8e78ec30b823d3448286710cee3b0475f82a71d89073e2e0809907ae104c2048ebb1d6a1ce43518e8b0202053415b90f71fc503460fd807907ae001c0688f451e723cec03585c105ea3cfc40c8fdf039e3b4c15b912511a2100c40a8f3d0b2a43242f986710e4a3b8c7a7481587ae10747a18739097e10d47a3440387ae3cfc40c8ed311a23f7c89282b700d63d14730841d1e861ce448285f71e9619c41538f4e85eb3d1479c85c100d607ec79d8d1d1a3e0f5c20984091e86435c79e87390bba3f8c35182b71e2e073c115c44d0a2e1abc38f87230f42124c3b540d183f601e404c83d7080603441158423102a001c4418f911f1a3e3c03685bf1e32165476988d1219217cc33b87250e5e1cd47cd8fa11f3e0bd47ce48839272220c7d28fa3103216547ef8891056e440c0a681011e3a) (ReplayFast.packedGroup 6 0x113c78844b9897a12e428b441f809e39541d6c0e91d69000e0fb909d009e395400183fd07ee39ba07cc41f0361000e0278e550006019480e81e52082013c72a800300c23c440538065203a068c0318f8300be07dc84e80f92002165c1d69077074242942dd8253099a24e4222805700a6421c8308f370cee43241288046800707dc84e80f92002165c00190a50b76013c72a80930fe61fc48ac91032256431446c800d036217c410c86711d6e40740f2904105163b8c79b90a7093634fa75bc1f7213a3384744c23b04d50446029816d22620a0c73a8ed881f3000c0278e5501f23c44030809301f23adc78840f980aa0eb483b83a103420204053803301f23c8c79b8003009e39547018dff088a08bc84c8163086e3a24421810705063e0c03180930222441c3fa4f2380aa0eb483b83a103423c8c7888081014e00cc08183ad20ee380c6ff8e889e47013c72a80610006024c75bc04f1caa01840fb909d214a1fc486281df203a113e1218ce080070eb483b81f7213a42940278e551c0637fc0008035000600ec01e80392002418479b8431210e3adc2278f1103be407412180d522a23382227c44f21753c8674680c89d6f013c72a80ed1e463c421d6c04f1caa019c85281f7213a16ec790803500ae0154029906120023cdc2ca83ad214a07dc84e804f1caa019c2dd8eb703ee42743388595109620fc023800d2082086413581e50476338480e4f21809e395403390a51e423c4446d88990ff2024c1de8459009e395401e8d4e9e4b126c84a8905214d3c860278e551e4200ec01c90011e6e3c8e0b6822f213107762dd81dc9e4307dc84e804f1caa019c85285bb235d3c6e66f90a89ccf013c72a83fb07e2399c84a4ef982da4262771c28d1e413b0e2d3874f0c15223e027808f1ca907de852804f1caa3b0c4478e8703fa07a4820901d0b8e3b8c0fb8f11014203a47c941f787ae013c72a8ef920ee02047828445094e421c1f883fb20c2425424b8fdb03ee3cda77cc04f1caa0f941f483df210e425477c90609e0712548534ef99c0637fc2248e909dc742940f4901d0b8e013c72a888f1d0e00dc7618ee3210e3afc78884451e353afe2e3803701d23afa771d0a503d240742e381fd208207d4800804f1caa223c74380371d86380c6ff80ef1df23b047718f031e2241dc7c1808119f63c12790c5a103613c761ef8f189e3746bc83b4ef987ae013c72a888f1d0e00dc76190a501de02443f991031e2e3be48304f178b463b6277cc40720ee3b962e28ee3806e03bc77c4edb9d6a41da6b3cd6706053b0e0278e5500ca07a480e441f883e045a447d0a503d240742e3804f1caa01940fa9001007607f4820888f1d86072c1218f11088a41dc75891ac85eb0bd43f84ec3809e395401d8845109644ac8ac809307ae3ac483b8ec3212a0fd46a74ec3809e395401d8e031bfe1104218851720c212e42d18f051da2011c010801704323cdc0b680c8911f42940278e55210e07d40fe81e92002410480e803b0b8e223c1f883e507f6418483b9095092e3f6c79b8f8301f60a2c73d8117220e2122447d0a503d240742e3804f1caa01940fa9001007607f482090871d823c440538ec301261fc48628e7b1f0601f444747fd8ffa06aa761c04f1d86395276bc17d24353b0e11d8ea09d83171c03280ed1d7f090c0488ebd9e02072a75dc3f521293ade44b8f189d6b11147884eb39fb64252758c04f1caa0f941ef8e6e9d33129c745c5550a01011e023828b036139ee03782bf0ad539e6240920e9cef01242d18ed9051639d644687e3036139c617a88369cdf421c6a7c43120c134ee03a9210902b173c8aa406d8b463b4487d8ed8809f353c0279095102a01b479b81ff03f607cc84e90412002170475782511a75013e40a806d1e6e013c20e84130842418483b909d008e16542074e6b83624002027c1fb208220540278f1100d601b479b81ff03e642748008eaf0b2e011441b883f218a222c7358d3f9db2418240ac04f1e2201ac0368f37102a421c69f81fb208239bc830804703e640042d1828b036220dc86281ff213a170417383dd03963e0c83b8243001617648524e6f9cde07cc8004e6f80da3cdc1eb8d3f03f6410424a90a7051e013c788806b008a16840d88837218a39ac0ff909c9cd7476c17380771f0534fe40a9087009e3c44035806d1e6e42540ff909d07ce170483b81fb03e641048008eaf106e43140e582430886429240ac3d703fe42741f183ef20ee3ddc830406d80da41dc03d8815212a104c918406d902a42540f3901d00da48c40fd807703fe41041798f83213a34fc1ee8e67892e418269fc2bf166901b640a9095083a4184210909d009e3c4403685bf07ae3c644488899116a44ac2ca81fb03e641043cb88ab20020bf402481b0902b01340278f11102a3e0c03b81011a7e41dc036809d07ae07fc0f381fb03e6427480e904120021ce42cb88229ccb14d42684d3f89ba34fa730d12b036134fe03b81e7013a34fc80e481589ba01340f3901d102a41dc03d809d1a7f0f5c20484151a7e427240ac1e703f6205259bc68d2151205626e812b077a135c257901d20820bcc15f8b36881f47ac76c404f83fe42742079061009e0fbc1ee881483ef1d7c7c1404f881e41840f9900103fe42740fd904103ce40740fb804f009a421c79b8eaf106e))))) (q (q (q (ReplayFast.packedGroup 6 0x427440087f30fe207d489590c5200239ac145823b0ff907860278e550b2a164c1ff90611e72429a005cf37009e395401c8f1100c212ec843888f213a002c047809301d20fdc6a78e868017035480e888f213a170425d90871e6e2ad40278e550756410401c8f1100c2000c31f8dfd1c021fcc3f891590ff644ac86288d91d5e3384173856b200208ec11e82411f060ae41358219045e3a1c05080e90166059440987e9001641dc1f5867d0be1002e00185d90016078484a87390be5223e25d90871e6e2ad40278e5500723c4440087f30fe244ac8628e6f047639aa400c04f1caa0184001888f012603a47438eb1100139ae06a901d009e395478880610006072c2e68800956b1a3c00144bb9e6e013c72a80d5203a00e47888061000603b4047915911b212ec338868b213a17041fe85f0897712ec84e804f1caa3cdc01c80d5203a0eac8208f1100c203b404787f1218a1fcc8958e6f0476072c0e382bf1f062ad42e683fb1d6641da55ac3ab2082035480e804f1caa3cdc01c8f1100c203b404787f1218a1fcc89584bb213a39bc11d81c71da6440c40c90771db241842038ab503ea0bec7354e6f84d607d410c8ed1200112ee0278e551e6e00e406a901d07564104788806101da023c8ac88d90fe243143f9912b0b823abc1fe8ce10ad640042f9823b04d60bf417f81b515610eae79b81fd213a3b6c0fe909d01aa4074788804f1caa01841d5909507fe2cf401c915911b217042f987251e4617043f890c50ad60adc3f9912b081f45040d843ab83fa42740278e550072035480e8f11075603a40768e87210e10c483083f70b2a000c221840f20ed0eae0fe909d009e395401c8f1100c239bc04887f32206449c25d80fb07563aec8304edb8b2e3c8a75dcf031d760a447914ebb809e395401c811689773c440fe909d009e395401c806101aa407473780910b8246f483b80030fe6440c7c180850986430420284ba9d6f168c68e4eb5809e395401e84991d763b62744c867060539be0278e5507d6078483b4d3f809e025472a41e18006013c0f08e54883f21e41c740d581aa07a484e40d580063c440278e5501aa107c1fe83eb19bf421c400c44320ed107e0278e5500c2077c80081f78076024a06ac0d503be40020f0c3fd0886421a06ac003009e3954788806100761fcc89581e520823b8c8538eaf1e6e035483b8e031bfe113487640d58fe23b4c0278e5507d64922001ccdf203a000c788880103ca4102001c0d5214a07dc84e841f03c2400400185970b7617c433b9087009e395403080671db5000e20f80031d0e013c72a88d922b200240278e5500063a1c20f88d922b217d478888d1214a07dc84e81e12002165c1d68d3f210d337e0278e55214a019420f80031d0e3afc78880d5a152013c72a90a503ee42740018e87083e07848008597075a421c06a8f8302fa337a400c1f7213a0784800859701aa3e0c20f80031d0e42942dd804f1caa01842fa83ad0fe245648438ed311b2236c2f990770e72178400590948beb00dc03091d683c3107c0278e5500063a1c01b81f7213a3a243f9910303c212ee1d5906083c342940fb909d0bea19dc84381e1212a42a42a98e8922b2236406a8f83083e16ec7018dff082e125425d90a70b263d7c2f945f583c24254744915911b23ad20f0ce8922b2236420f90a503ee42742dd81e11d6e17d20f0c04f1caa42940f0901d00ca107c0018e871d7e3c4474487f103ee4274769880083c33a243f88ed3083e07dc84e90a51e36078433b90871e4e39bc78888db20ed0786744915911b2107c85281f7213a16ec2fa873903c24102793ce890fe23b4c0fb909d214a200633b8801210d3c6e744915911b2107c0fb909d214a013c72a806720ee078482087390bee19dc73790869d13107c0018e87009e3954744800980120252744c0d51f06107c0278e5500063a1c01b809101de03a48438f1102fa3c6a06ac41f009e39540018e87006e018c049804f1caa018c20f80031d0e42940fb909d0b761fcc8ac910311b23a248438677075a3c9c2fa859320c2429c06a90410e723ce624a909481ab0354791c1f1200139be7918e6f20c13c8e3f99103083e013c72a80031d0e00dc0fb83ab213939be0fb909d214a456446c841f0b7639bc2f98eb78e7207c48204e6f83ee42747018dff0b26429c2478e6e9d6b107c85281f7213a16ec2f890c90b263c0c8304e8981aa40040278e5500c6107c0018e87214a3a247888ebf03be4072744c7f11a7f3b4c400c41f214a07dc84e85bb088a3c6483b40d5809e3954031841f00063a1c85281f7213a16ec2cb83ad210e035483b917f083e013c72a80031d0e018c01b8092875b00dc2dd80ef0cee409404840d5809e39540018e87075a07dc84e8597009e3954031841f00063a1c01b90a50b7602443f987f122b244ac40088d9001a17c410c8671088a3c440508e8901a9107e20f8d3f1f0539be2208516883f000c74381f7213a013c72a83fd210e0fac83b83ff212a107c852800b0bc2111480e8f1100ca090c050922d089d34fe0018e8703ee42740278e5507fa421c1f59077083e00dc031808f009e39540fb909d07fe42541f590771c0637fc3f890c51a7e12e47374d3f83ee42748528087010234fa737c04f1caa07dc84e83eb20ee0ff484383d7214a3c542228d3fa03a) (ReplayFast.packedGroup 6 0x91211bc055046e0702852c087080a130478a509d807a165489e50958076165c74a41178522045a670c06519c1421e8818eb68bdb16442f650779cf20592830c407010e39e47824e8f80ee3a3a3e3c8ad233e39ea2a9c5530f8d41062de87270be540c614881b0a04b01cc0ee501d83e20aba40bc8170395179e2f381ca9b6f11b422b4db3857e07326cfc6d10f19054603e81509b2f367c6db8db307da365a6cfd01d1b3e0f846cd501d87b60f646e5500385e213326a6c0731a993cae0138f2aa003011c8ad883e808f168c0234fffa3163d227fec25100193fee30887a10d0a19ba7fcd1130f0536ee3c387c89b4736ec1ef8da29f9f01d47e74ff78b4601247fac3d71db103e62d0829101f13fce8638ed09fdf057c0b081a3010e00ca7f6c15b02c2032402b84369fd7013424f4fe9815e10f27f3c52b02f53f962c885f09fc314741ac87829fb342d41c74fd58eae14021d6c3fd0b2e0eb27e9c15b1fa305740c64fcf80f6115a772c3e51dc9005600a81169947328c659418f82b605740c74fcd895e09ca7e5c3a108a93eb67d6860a8fbb14ac3ee4fc985162c927e2d1150c793f0e0b0815d01cd3efe18582ae9f5b0cb47d64f9380b23e4a653c44319460fdc1f58fbe9947329c1ee8ca29f833f041fb83fd1b353f0665583ef19453efe2218d969f7b016c8984009806e00227ddc06707853ede2de872d0be53ec603380929f5b3eb47d84fb38fc615ba7d8c7590f190f16425889707893ebe25682729f533ea40d74fad8b4e1d543054fab87ee3b627d4c83f22b200227d2c36f071d23061af88c08c5318a4317858c9f4716bc2d6849c9f3f146440787829f3b1efc70e4f9b8a721c440a184d4859f0dac167887b871e2186430887a9f331de428b4f97827605040194f95890213bc24f4f9385523cf236ec39f086d1b3e36786dd0b193e4628d8f4c882b0ddc20a4f8f8a363d3488085449f07146c7a691010a8d3de60b9849b08753dd60618172844f05ec88c85448447089c18a82229ecb42bc859837d1d6605ec31f80cb08b93d7e2408535078e13bc88884d30dca04ac89a4f5188e2116a7a6c355016205aa7a5d0571c960f7c8344f4787e20fbc7294f45a0b238fc1fe905e9e871f047a0c6d11e7f0d943c64e558692395279ec5b503813cee1c38f398e1214dc3d64f378e121f7a793c08107a93c9631884369e4707441794f1b8f7a19741c387ae9e2342ac3cd4f0383ca098277bc85504893b6e28c88b0821712240854ebb8fae3c541774eb58c8a3ace1be852b0f3915f62be91969d6320cc42c4e878a061e0a737c6450f3139ae3eb84589ccf186472a44158a46105272ac207044938ae04482029c3b0d948824e1b8f82380e369878c9c0318fc3ce41d983b240b2489c527122537fe1b8879a90030d8c4004dfd8c8a1e726b3c277055d353e0e982ec9a7f14ac2264cdfa19a1e0a48cc9190f352cde857879c956b09f4558c485021520063e1880092271bb43cd48a5836a0ab2447c7e90cfd216e24084d29027043415847fd8c8a1ff2400c63322091ff6489879c8ff713842a447dd86fa1e6c858817a8ac742bc3cd44bba1ce1e02254c48d0a2d114e37d879a889b0ddc20ac6ef0f35102e13788688757229448e42e785ce0eac03980711c350eae1738e2b00de3872173c06300ca019c7a8427380ca0fa42e680931dee0f0a0b2c415227d013e771828d1acd002e0248ee321f64602001c00b0006013c72a8e031bfe114c0b2803d0072418485d8f3682cb000c005845120ee013c72a844b210e0f940b242418b9a072a0b2c241001607a480e81650006013c72a8451235a41da0b2c0030016013c0b28e548483002c001804f1caa09040b2c06702c90906005800302ca42742df804f1caa0fac120803d20c200e479b8f19213a225c46c84971e4909060278e55213a0fac2df917f0481097e03f825e8483013c0498e548013002404941ab8b820194670856b04de0dcc1248857102505962289076821f00f48cc9180816b05f40a8400b8016043c0278e551e22018405a9061007a059404887f32206460485381ab1d6907862e087391d5906ae05a90610b46165480081f521390596788804f1caa03b484381650ab242a20b2c04f1caa3c440748e872306002a087c0b520c2000c0278e5507e20f7c66f40d590d2213c11240b5816a3a1c0058f11009e3954218908701da399c69f87f11da602d4743800b01aa40740018e031bfe10c48438e67103241dc22690ba816b002c24b9095009e3954087907707d2035480e85cd07323c4407480a1006e04340cd80611bfa38042fa87f30fe21fec20590c51da602dc05a81cb115622b41e18355047a090413984a90fba216a087c003015e110c21e40b390d20b9a005cf37009e39541d5904101aa407401c8f1100c2002c2ae80b3210e03b404787f30fe244ac86281cb047605941358219021e06ac8004165966e000a087c04f1caa3cdc01c8f1100c203b404787f30ff608641178e87014202da059c00b0ac6157479b804f1caa0eac82080d5203a00e40cd8f1100c237f47008ab503c2024c75087f30fe208ec11e82410ff644ac862826b0ad6086415c81ab200208bc0da8e87014203a4059840b02ca043c4348ab105cf21dc1c841ab851606aa0f0cf37156a002c0278e550756410401c8f1103c2)) (q (ReplayFast.packedGroup 6 0x43b43d7527d8a520df42298131247549ee1bc90b0a4f30dec489429b85360d0a0dec35b037a0484155527784ee1c2c177527582360484486527380ee0532088c049022149c62f2867ea16319148e590b11d65353e09f8d4ea4df1c2c88a526da3262442935c5271bf949a6316858ca4cf1c44932c14305e1498e063843ca4c33e9c269525d87121ee490e525ba1a220148f5c10d23d5496678386c480ff14fc1c4807ea4af21e474f5255869a1e02929c6d30f7e3cfa928c5090f3539be3778e6ea33f467c3cc48299052087a926d2072395492e0748e30a48b1b5c0dd82b0a46739541a4885124652f461c8924506922f42922c31307220bfc1a48bb8a48743643c7425f83720aaa03fc07f04be46ea90ec65b243948fe3189104a45314ec32d90c682330f1c22c4115a4522ee2002c119000a045291ed14d247742c40bc520f8a7a197c907523390f20e42917c1a7232948b63bc8211068506fe1ad81bf0dae0ab2162c155216621541628868a45714d47a8522997a234fc5c851cb8a56472a912c03f048d479e4868f5081eb479c07a521f8c42081c110521d8a761eba486c0e11219486623891379ea2038489b519f864608fc1685123a33e448a90bc37902f5485685c878281bb038c06e52038a3a0d643898168a3f7037c8fd51e384f2046c558485382423dd2414c1a905551e8e067837923311c4e48788048d57214c41445f98326480c5b68b29042e1e8c389819522261ee432d91bb08ea14fc2fc84550bba0f1c355871e8bf3444c3dc838902ba1dd41ae90e10a7e196c8dd807f08ea3f2c13d8279242a1c7c2fc83c908b2038406d91e30066026c1015215878e1152355c6ab1edd478e0f991e29f2b0ec47ca4ef786da3a7c1038ef710ed1c4e32d819307061dd429f91bb0e2a1c4c0ca84751f9605741ae90e10c52463a909c11b024200ca263c15b0a76131c22a520f81ca3d42906cb6905fe2ce2901c7a324062db2904d0db0721480e23a865d2406064a903d0b50721480e29d80e508b548061d8843a9edf0d747b751ffa16a05ea3d1cb290f46462c1354f69824a0652486c0db006501fe7b4890d00fe429a8fbc38323ed097e12f890d010606228fcc53b0f591e8e8fc8b6d0fbe1e8c0c951fd86720cac15651fb81b200ca3d1cbb70f460394236845a8d6709ec35951f98cda2db28fac7e910f947ce4f389eb0b1946d65308a650b19465613c8032911f223c43e42c5848a0b140bb50f986ae147487c917c842f2db45948217232a1a1c34a91b4a3d71ad415951af8e2a46ba8f4c2130065479e3f5887ea32b2db4594821704d211d432d82671fda0c24187853b08aa0f241e38775232a145c86383890f621abc38f51e38bba0ec421344c78eea022c28b85dd0d5e131c38f51e1842609827f6cfed0879224e87088930685475e1b691d6a3bf45f48ecd0db0625475e1b58be2a3ab049415951d384f60d0a8e6c39f0742108a8e5c0cf02f5471e2ba85710e3d45a68b482b2a38b0d0c87082110b19470686c8f56a37f1abc2c651bd8a761ea210bc30f0fa2462c8d440ab8156085a8ddc53f07121ec28dcc12502e546d626c8192a35f1c4c2c651aba226064a8d4cbb704d5469e241849ca34311b421d517b89fa45ea8cfc70b0fbd466e1b5880ea33314a40bd519788da3a8a8cac46d0879464e3f68390a3230e041a1518f876210da8c6c1310a5205e28c5c195230f0d6c8c2c1252307031c0b9517f89fa04948bd517d8a3a3d328bdc3b1094945e6459851d121e3d320edc58d22ce076c1775175837616328b4c3390471459e382870f0b194356124885510ed427632a86590b19239e13b88e6a0c30f1c26b504186f61ff2790c05d1e410b963b882e4a04b0f7484e4117808a045a3e3c5cd0f8d3f961f190249b771a546dd4fc18b823f927cfc34d1f3d3ec61f48fb09f5301047d44ca7994e3f020eec3e303b93afe0358ebe9fc70fcc7f1479787ba1e5a746c05b1d193efe36c8fbe9bfb0dec6fe45ed8b7617b27f7cfef20c140c62c990409e3b16848184f1780ce3c72452c35b11492cf61ff8b3c889f019422744e580823c5a036c04900d9055e27290d481ff055c07f4275833e09d28a6c52b2299114e1bb8452a28b14bc8a251198a5e4462887c359221d442629d91089ff7175c7fd424180e609028b1c3f52399233e03b902a80e301c446750cf869a433a81ac80f1d993c3678687270e5e1cb481a513f8a7a44fa11bc5b1046d3fbe1d08fee9e2b021c78a484380ba210a8afc37d216642bc295914d02f21b9409584d4a2b705cc8abc49b087d455609181729f7f09dc0928fbea2a31fb474f514d86fa1e6a816c1d12059114e2938452a29314c41c187aca28b11bc22d514386920e2a8a0c52b216642bc0bc82c30f3544fe1c280e5031144de22a8517226b177426383d4a24f148c2a25125a28610e279bcf3722471f445db51218a42146c2a2511f8cba1ee426c4f1f82863c7a88cc46f0ab500fe857879d0f3214241638868802b028401f801484bb151412e879aa22b14fc1c487aca227196c26c510f8a3a05aa884c6670e0e1ea2880c46f087943ee0b590f9905a24443c1447788ee156a863d0c708b543ce31d9104a1db19842c650e78a82064a86bc4710879431e7b6808108a942a638391faa14f0e2489b432586d6081c1c583250572) (q (ReplayFast.packedGroup 6 0x4384956824d049e19a485391d1053a3e5c38f4583832a064c3318b47000a48341898877215e160c5b64663967200140c982671ede06541878005031e064c1ae8b470db20e1490c8b6d0eea14fc88a84d921c24ab4383866322e948660ca834d06d60e4443b90af000a160c0c94f6fa3ae1f32126c38506ba09347b751d78a7e039489f866d0fbe474e22d845d08da1f5a13dc27b03be2f4c130458388a6160a7b7cf6f0685160e046898d13122d742c1817d1f2e474610980bd225945fe907800490271ad440951378db245fa886c53524c1160e1c285390312037c06c808d1ede00cc08d810a8af7160c2bd871ea1870ec424f41d9827e07627dfc5ad0c793dbe13c833b034e023495691fa9e6b430c3ce4ef78fd219ea72ac5b10c7938ae61a82ad037646d261ac77923a12f4e332866b0b1929a619d8e7893d7120427783b10939214e2bd863c905b04fc09c803285930ddc295914d059205e214ec77723a500fe0298055056100168c580050ee60d7c0ca815b032600fc1c490e1249e085a01fc03f06122c5c953882d000a0d7c5b68bd30dbe4b0210bc15b1c3a18ac9214005807e0c245b5803f032a064c14e87930506085c002408d86ba214a002d18b007e0be41ae8b170a7e056c0b18283168e2c0c5a9834d23ae0e2c103887910fa214440691b9024a02bc4838e55043e2d9c31189eb011a06c441e9107000a07f4534869f0d1a2f468dd853f0eea44da534c4d91e6a1a3c1fe8f3093d703dc078845f0196196c22d429d96d62db459c8195053a2c5c953820723160d5c3b7882d007e1f2c0ad826b03fa07ec5a38bd110ee42bc91284530c7e2d744f58471250633146fb8ddb07fa2d4a4f5ce7916b90a76187803fa31600fc4f5924f053920a621a84a2853b065401f829d0bf309dc2fc43ab875612d212fc4890a2d04861ae812104bd0a760ca835d13d600fc61a87cf25822db459c89eb186a1f3c0ca803f03262c5c9538207105a2d1c1a4884f10f21dc4346869b0d3e1e1c43e880d10a221dc42a90af053a1bbc3cd8509102209b4414843c853b081c1ae8a6914ce14f422d80cb048a070c14e927502e50a76057882901e20a747154c35832a0d747df8c3498a342ac4274c35962e4a9c4168b6d007e27ac3df8bd38ee2081c5a38b6716720d244278645244a21da427c349072105de859885502ee091409581c305d917e636f8f6e807f2dac0ca89eb007e2c5c95387d116ce18841ab82070ede0d748dc91ab0bf202bc3c189070a0e213c4289257256917e648887ed1d3e2d1a01fc03f0f26065414185f9032614fc3ba815b0cb648648dd403f93d600fc3e64a378342069c156403f96d62db44f587cb032a00fc511c35d1f7d1a161c09266807f27ac0c98b17254e1f2c952820706ae06541ae803f0a7a1b648dc81251ede02bc15881a7067609e40d48055255a087c48688510d0a21e461a46858a7a0d5c103876f031231444278471221a115c13c8ab0807f27ac0ca86d9007e288c5108684807f14e41bd8357040e1dbc5e980cb08e228dc74f8ef710ee21e401f88510c7e44347e581a70d0928de51b8a350d092f4e29c820706ae1dbc5e98e9f18a221da952c9eb0f964a940ca4c35a57a30d2956c15b21b14a9619891ab8db23dba628d2250c7e3d425e9ca37146a4ab4342c6b30a7211c45e9868518a12f4e1ae90d702da2f4a4f5d18b04d646ac4f551e78a76196c23890c693d723044f54bd587020bba4f5cb6d231609ac0ca8193162e27ac8c58b03168e2f541a4820706f61dc495e88771ede09b413b8869241a36425eacbd5032944361ae82ad105206a488690d697ab26344c4835d024a2f4e29e82b1055e49140dc827b04f242748f34ab1810a05324f5cb6d16d6462c0ca8193162e27ac13586b5040e0d5c1bd877115624af443b887910a242e43c0877f0a0e1864434826d21ae20a61ae80af02da20a2558c35d02b628dc51a853d1d8e2ef48dc817d02da030c486827915612ef6238845b0caa4a924f5c6b506ba2ef45e989eb13ce2f541b6834d1d3e21dc43c90af21721e043bf85030c3214f43ce8dfd0c7e2f3c23891b9024a116c21b80c302fa2434247915c9a9f0e046a7519184ee46428bac1251ede0ac413d9174a58318c43c846aba15e4532112c6ab044948961bd885524494afe30c90d6a57b0dc41c8519f86e642bc42f919f10d14aee27890bea57310f495bc43700ae426295ac26d04ee21a41b98c34a55b14f423892ad0742115a959d0cd10094ac630286a0a4cb09dc93252af86f6191412452ad8a7a3d4436b86cb21394aae29e8f50a553177438d52a7a3162c0a628c629079e1152416c37306f63142389c71322f91e164168784a54b11c422d86590b1a18a42d98436a547144c24f52a18a7e4362942c5cf25094a7e032856aa383060409f813923814a7629e90d8a4871dcc88a84d90a7e175c921529b86e639ba151c2a302e54a662ed866ea52f14ec3d787ad0cc246ba91ec6e5025648f205dc0bb22594a5631f8eb2a5270d6486846b3890e1c0c36586b2a52319b4130528f89b246ec3a387d0a4770df4295923b1d654a361ee8e40a51709dc176525b86b2496a87dc3590a3a43ea3c2c9110f094a2648686c0a50f01dc0a352858ba21ec2941c3c7246d492e9258e80a50342c4576527f8ba21c6a876c53b2212) (ReplayFast.packedGroup 6 0x31e44f4c143227d187e13887828c370dfc0e883711bfe1e74372863f1e4604dc0be826084e308ec85787ff0392211c8a78d910ee2187c30d862113d203943ea8ee704e201ac06b80a510d10a560e8900d056e0dc43b88005184631fc1a3838f10ee21e485787ff0476072442290b910ba298c0cd8d9104c62f3c14a88f39d9a1afc35c822104121f5214ac6230c3a0a548f847ff8b8e172c3cc47d58336451c0e4429584e21ae414a886885270a4c430826a85272d1c1b8819504d60d8414982f916ce2dac1a692bd10ee21e485790b92306031c58b86451bfa1e6428186e50f061e0430c86b5087e125c3b24293968e29a40ca8005062621dc1498c7b17490a4e5a3831310f2217443b90af032a09ac1b08a6906e21dc40ad80050faa2f6c5f1834704de114c5fa8e792306031c6498cdb021a21a414980a30ffd1f565a3831310ee42bc1b88879217229a439280050c8a37f43cc850318ce282c5078c2718120d343c187810c3e186c37c86f50faa23cc3624c67968e0c4c43b90af0c8a37f4281887d0fd221e485c826b068e320430c82350f0619f422f84651d46319a640cb47068e0dc41898877215e19143cc926b10fa1fa40ca826b14d232040f8887706c21dc40ad80c70472081419f9225257132061b080c724c6117c938915a98f742bc1b8815b18462fec625834704de320429c848109e231ec0fe919f0dca1d8426886d50d920f3c7cc91b4a33f42bc3b89251233d49361b0815b018e39e419f823898f7365473c4a69832a3d045344ba586e200146118bfb174a0d1c9264a69968e0c345b5834d16ce4af443b90af06e231ec58b926b14d22d72973c34d0f051ffe02083610432058c8c180b9021a1ffc14b883f0b423b428adc6e522b61d8a952c3530a1342bc952850908994b962438516a5971c0c24384d09dd7177477552b5a31a14f41c0815b1b2a41249658517018602f424292b4a5c7081c1a78810a5c33134627835325bf1af43bf52dd861a40b296dc10d052d4a061c0913f01ca2f4c09f813904c2084c88b8f75006548f61bf81d106fa14ac816923d05dd31ee5b69281162d0a260028b9918f62f6a110c85110220a24110521f8c420d5c85c921f25b3141c3c1521f840e0d5c3b7885110220a1490f50f382b6474473c8033222e0eec951486186c643ca168c26f06d6407443082d0a5af0bec7ec52d5889610f2969c30d05dd21ee17d887aa5a300ac01280e6a13f427c1a152cf8e161ec2966c53b0b1a46bc33387b0a597145c763848f0dc616b421f52c985f6407279ac3711e694b1e2c4803105014b16304916589fa4592961c34725394afe1a58390a54b09bc95252b99cf2310a63bcc4d08a631da868c6d121bd2e6e8688805021a2e6a463cf97118d09b63888768848f0c8c1368246a56b20b494452b38b8215aa953cc7f24d631e2952c7710dde467a643cc8717fe313c94d8c7ea12f425c43b529d86e249de180838ea4eb18c43c54bc982ba44fc73c812b17921bec169526790ee42bc4894c819902114c63a4c29800a2e648718c28a31b46345a350e386e214ac85b8391019621dc85990af02f24534759812b0dca18fc8714f6784363d9a930cba7189a49f463bce7918ed495e23886a0a49f174c2c652438c62435a90cc63125714856368878aa41b1ed4889520181963c7a8f4ce7918f10a1e143821ea3c33a7c85b88790a0648525cdc6b52575241e5cc82fb17350c7618e8906852b086c14a51c38f7249ba8c6c30116d13e5e1ac8f96a2ff13742525175815e4afa8b5c25b04d5427e242848305013f161b59142848f0bbc0e18246903f13f43b5427f8b5a3f12125c27f0d92207a09bc24b026d425e85984c694d305745348684a0c711ec900417786f205da43dc87b05a5407e8688fb50522201280ec36b071d3f9e026812886eb0dd48c64f97904e42e4868828f10093dbe2d386e29e2702bc21d4f03869a3216959838a98f70014614927b184530d636a858c8f0b14741ac8785221d1b1e1d1839f09391b0e3618c850de231ea361c6ef0df631da355c6ab10ed076636385610d8500160ec819506be00148dc418586920882002cc350dae00140c981851c5509ee80e82b2830b06540ad81d90ee6064c94e81d906be0654781816d061e49140028193070a0abc19c877302b6438413c803f030a09ec1584f03986a1b5c0ec800503261b4c715d1d70f9d30d6133800491df165c0d847079e220c4a02cc2af00b20ab20c2c18521b247ea36bc8c103b119a6295837d02f1198e1af86df0f21160e1be9140898f0df47f3424da1b6450a0edc66d098d07665b5824d061245ac002824d04ee064c0ec81db02ba0dfc0ca81d1205a099c09082ef02fa050c09c87d10b06198c2c585810e31198e33187190b1247a414e46638afe175c8f0803283b745ac126830b03260574002837f04ee462c0e8902d04ce05f40c081db24ee1f320edc30b06fe09dc0e882ef0e0a1c3c61a81db055a38ac0d081bb1caa16348f990d90c4238120edc30b06fe09dc17787050e1e30d415b8fbf0dae1cfc39e81db23e618847029043213e407c84b8f1321c201ac7f188ef20c5160e0ae8775238613620edc37f14ca29840ed424d849a2daa127c2050c7e3c0a126c193032a063c002866322fe1f44126858316710936046838506ba1dd429f911509b2)))) (q (q (ReplayFast.packedGroup 6 0xa40a840318062064a084c30f248903061c4815b0eea0d948708216814b0e249378f39029900c60ca80a50eea0e2435b8263043214fc26c91150dae00c40a080c1062201fc8068229214e0424740844b08a240bc81380ef1c6207cc0ff8fb5050240fa060c195014a1dd41c4815b0d6e0d8487082170dae098c26c863f222a0adc11490a7019603040f281fd03f60b6416b8343040a19442258451045a113411980ef08ca39fc7ef8e8284674064842906f07d63f7a116cc5f18fe2fec74f836d21a903060528775032a445426c83890d6e1b5c01881410452429c2b280c11d020adc116900d0896114481790271fbe0f5c1f08501207108b60f38e31089603bc81740c1814a1dd41c4819502b60d84870853f018208cc86c827d121908a61b0815b045100c605283890d6e098c10c911509b21c949378f3900fe00c40f881fd03f61d343a0822d214e0a4c5b3844b08a210ac167846516a50b3e7269081182241ba149cf891efe387c7c08f551e9e164c01d83ff0b823ff42f9422d814a0e2436b81950eea056c1b09115045304141a1822d052500c605286b704c649bc03f86d7032a0d840ad80310452080c30080a5222a1c040ca87750712056c870853f255a43b2114d1150e0249bc3ba838921c206dc1148343258e43b2018c0a50062429c35b926f222a1c041c486d7032a1dd40ad836109b2175c29f81f308960424931822d059d0a0602083e31ce20032084c15b0466145c08482808063029435b826324de01fc88a870107123ce436b8775032a056c1b090e109b2175c0828343245a08a417182030c0242a4795803102990b8e05286b7071206541b0926f1e723a3c8c1410585c6041235bd1a901491ac69258ee68c370dac43d444d9ca6393433c8e56805300a401180e6864743648df851685a73cac01680e6859f43841a18239258e18e49344105820a0a063588280852b0d848c1428986c203048aa427186f6472a052c0a516d9045631092de814b029408a8005028346345944115822a21840c98b4706e202940ca8115062621dc857877302b600140a083111cf21c7482586c3189a244c621414184d6065408a8e1d1e7e0d943b981d104d606540ad838521c216b429e90d91d8e4a0208acb47014a065408a8371000a098c1898877215e050414482cf052a09c40c94295990e320a138c31310f242e443b90af04c609c430c8294859f2f6c6128e6f18110a261898877215e05041318361000a0b3c5088a0d17b60a249358c1f1e3e460c06d80e1222d0b3e1b8831310ee42bc0a0887d0fd221e485c885d10aa098c1b08347032609c430c829517fe320c32292a70cf61e6478f8727019609248c1832325b50a561a383710f06433c2818dfd17f909c61b0815b018e460c14a81f104720cfc13842959b2a09c2149c36102b6031c8c182718a7a093e85d843e82830c4c43b90af04c60dc40028a611846299463f8c7d17f62e9448990cf0d7a4a9463a861918964ad40f8924c822b2d1c052831310f242e443b90af000a053c1b8819502b609ac11d8b6711e604545078c27184a2ed431089130efe1e0c60f86b70d76140c73c844d1bfe1e746be86eb0c821f5208acb47014a09ac5b388f3062621e485c8877215e42cc002814f06e206540ad8141049e04541388621219e4b843c18ba70a0649848a68179059a35f2138cc4f190634fc5d4424f86e20c4c43b90af10be056c1278293219e09c463b4293862621dc42f824f0c422ee45e4827186223652127cc4f19061bbc89f812b05a505065a380a504d62d9c479831310ee42bc43c8005029e0dc414a90e302822e9c5d48b910c42433a0a0c37f06e242e43b88141049e2c0a0a0cc831226282a052cb6d032a3d0430d8293168e065400280a504c60dc40a7839110ee05044839141167105061b8814f072221dc857814105f62ce2052c193168e001414981950c360c4c43b90af014a05065088a0d1812114c89f80e50282307a052cb47000a0a4c131814f032a186c5b3827103f607f41898877215e056c0528a6b14da313c229913f01ca31e40a0c13b028213c487940a5862621e485c8877215e272c137817510be42bc11d83710ee244fc072812b059e298c6498cc51bee3404434806519c20294423c847229e035a531c53d01ca44fc1b88e790a2e2f24083862115621e0c22e85031c01272e1c290b906e21dc45dc824f8c4203943c1877f0a06141c110824f0f3909c6479900d1b2a0014131814f062621dc857819502b609c4627845323d109c6189887d0fd221e485c8877215e098c13887830efe140c35a8dff0dca1d8c2f281ff0d0238c407680e51dcd09c66ca8175062621dc42f83710c422f2413848f384aa094c0f281e903ce4114773903f1c6219dc0748673205e3a0421990428fff056c73c461b832a3d0430d461f84fa4b7230dc29303a20c345a380050c3e309c1a692bd185221dc89f90af0286307c293861a8c3f2d1c1498b6703a20d1c8718b6b068e0c34576826306e20e4443c90b910ee42bc3ff8b02852b074400282950626098c43b8879029e42bc85c90e30c3e309c5da8b990fff1884743861a8c3f0dc40e8900d062621dc85787ff10f242e41318d91056e08ec3b8861f1752272c5c8862111e5187e1898879217221dc857826303a2403415b83710c36140c293861f1417) (q (ReplayFast.packedGroup 6 0x4aec206802508860cca008c1ff0e861d2439e84070862364c00880b7006e028c2248844814700443a18749086202dc01b87250e7a101c6c980a3056e013c07a40a380221d0c3a48431016e1c9439e840703d202cc6c980b9021a028a07fc5670d89028e01b8065033607d444c828d0b423b8c0278837107a0ae415e82bf10ce23dc18381d90d8a1dbc1a6856d0d4e0e4443b80ff0fa605640518868817300dc3a187490e7a364c2038725257602e41478cbf0aba159c36288f90fc6045a65fc03700ca39ec0e5823b19860fa47b88cbf011e03a40148efa998700dc7bf8cbf011e03a40148f0a997f00dc3f98449a256045e77180f583ea226205ccf3307d23cb205bce8507d23a0a059d01b07d2405a008c7430e921cf46c98725080e07a42188e151c5a391c0fa8899051a16840208e3103620ae415e8837107620f4862910b220e219c47b8241060e01046618cbf085e395c10e8011014208f405c834b016500462178e57043a3304662845f1c2e004470c844921750046020811703b2004474f80f5016d00a60be80289c633aac4554d93a13639641f4907897db2fb46c9907307ca42026c9c3e907f641ba5f6ce511c9a0f8472348999c4e3fc41f48fd68a1b1434837905307da41ca358d05307ea41ca2fac5f51ca20f7c82e45f587b60fa471f450d8a1a41741ec90808a1b0ef41f08f588667128495d850d0a26120c191861706720ccc17687af0e45101e2038fb10e961d0c3a4903903fe38c41fd83e9205e409c218842f088a3a0435890431dce00dc030808f0fe644ac0d78ffc880f1d0c3a58f650e861d2c3a490390bea3d6c2039027095e1c940f4900d17da3c22203c7430e963ec46c98d950ba2101c44c86b1086240bc0768ee701023ee673c83d48d63022474086b101de111481748999f62101c54645f59f621d2c3a185f5204e101c3eb45f58e861d2c0f4900d1f621d2c3a182f50bea226440c45f580ce3ee477385f5205e03b47fc8ffd83ea3ed27fcc03b012117d621885f51d013ee603e88b502fa019c91388ab1e520adc88e4fb18e861d2c811874920721cf482481ff1c62458c44687f9007a3ec40f491dd20193c262e68f089f631d2c3a190230e9240e41fa8f6583fe38c27acd05907b641ba7aac6c50ace39ea783cf0703613c763728f1186e2149c7888a609c77209c9494e239c760a347174e219c420f6c7114ef78a1a156a766c3470c4240d275dc4ed217d3a1e1ad81b522d139be84b831284bb0d34893825d1176231485c87ed24aa1cac1c74dbb869a188466f884e97b71b4c5ed4d918cfa1fa445f47cb86021f2a142c53f02ba1dcc14284d9222a18dc3158667064534fe3df92149927199c29d84548bf713f42fd8422990f18ac30b47cb8f961fea36dc6370db61e42641c37d122532061a3927698ff1484270854497eb2fd422c4c7d86f6097263dc067204931e63a98dba98ef00ec7d84859808a3c72192c8590649208e039882298eb14ac7b2493980fa24e2633c5fd1f71317e28c8ff8989f021475d4c4d86ba484c91782b297bb0ddc5ee4c25869630925e7c523179e1512625c4c317fd310e1b8836d06d62f9a61ace3707de393a4dac5190a3626d2614c35502d5309e7e58032984b47bc0b5403f8a8200fc0c94c23892a0aba60fc0cf242d302629a84d297ff02141ea4bfd8042005c0644bfb8bc216325fad13907a9246648c8a8c94cb38dc5328e4e807f1a3429e803f1ea12f8e346845a97b70d7c3c84bcf966e22e2450c545114212da5e4c5231bfd0cc6198832705592ee62918371069235aa5dac52306e235aa5c8c5490f97337418946bb8a1e115201fd0e701c2036c29e815d172215040c187cb0db206541ae91ab17520ce419d803f21b21aea5d4c35d23711f2e05585410d2a198c3e5411f890a047a5d3c3f720a92e960ae9190973318cc3314b91815615045368aa7861e1f2a536c6310cc5298e531905b07be41c2534ca631c6e29961ee8e4294c70fac1fb904e94c30d3495e491989be2a3a0dcc1b900b60ac216ac91905a928461b88ea4941f0dc425a46cf86be1b3c3c8425d8a460972505c35d245e0abc15681a1242509e60d08f58823f09e408f49cb86de0e42483c019002e039a068c0d1152923ce1ad91c490f7419c83e83eb1c91217e1b791fe874f1dd413b83a68fb314842a247d580de36ca38fc33906560aca055c0ab0dd715040ca40ab8a8202ac0c946d786920d344f746c98a324952361c35d02b61aee870919506851ade86683128ca318d42389262896b0d34936925488eb3f640bd42e3960e138458042278a4a0dbc11340ab86ba4614055415782ae2d8426f8b568157475c1ae877502b60e24870847504ee0d0c25a80ab0cb646ec29d82e28157036c0558585121a20b48f144b584ee0c2409044758cb646ec1c4815b0f7214ec3ba808d08e23d4423a928317a111d61ae815b21c215ec055829d06861c7c13c857f121911361a4834d154d0b8e853845d08b611d43eb42d98a4212d216bc6c918690b4e22d851709062f4a142c53b0fb21e2c8828e9d064e199c3d7418586da14ac3b88347040e37f448b891f10a24b8c3f68185050a0e32167cef712350a4e2d290f085030d3485b42338b6a1b8a116c03d200108a63ba8e78842f4b44169858c82a316942d484368283163400f81c08053) (ReplayFast.packedGroup 6 0x218e3bb877510c637cc6d2872307ea13046ef48638eee1dd41ff83f71b5a368440bc4c10e450ad60fa833b066e0bb40f987770eea226415c82b510c6205c0fc87d30e4609742538bed188f0fac1fb8d9897db07cc51b8ca8856b0b9c3bb8775188e0ad465a8c9f197a329415f871b0b2a1c940e642b5988e0ad45f64c478eee1dd46958d331a4e349412e87230e36129c39283c32312078a15ac2bf056a23340bf8dbc856b1ddc3ba884910960ad48ac91730126129c01e87231b592fb63bb87751ae235a46bc8d650e36165401e87251d2922660f982e703ea0cec19b82ed0eea16e444c8d71193e34846b48d7907d6175c6ba8bed0fe2456476988d9078622b47a484a71ade35dc39f871c97db0fac0048093199200f401c822f1aca341c7c98d770b262f7e0ee84311ad922662dc81f305ce07d444c85d71be632f46998dc507d605fc42590c522b2234447dc00901263d2466b80391c1a08bc7c98d18913316e40f982e703ea0cec19b82ed0eea178c44c82bf193634ac69383eb17be1c748f688fa97bf349c1f585b90a1e144c25384d30786224444b910311b23d2469884951dbe349244cc5b903ea07cc28785130ad6212442582b522b2225c44c84a709a62f7c6de8d2719521d7c685917307ee125c6cc4bdf83e60f0c51b83eb1a5607e43af84971a2128de0f98cb519360f743af8ca5092e326244cc5b90ad64314468884910ce15c40fa81f30ef21dcc3ba871d0e4a2f7c44c823b04c6099c31e8a3717da32d465c8cb7180f164433985ee946f16e40f98a37196a12fc65b4a378ae216e47508a3706052f7e2dc81f31b7a2f7c7a48dc90e76370a5efcca907fe10346dc48998eea1c7439285b90ad64314468884b22b2212443382b50ae207d40f988fb113219c41348bdf17da32d40f183e30bde32946568591085e32da5f6c1f307d60c0c0fc828310852f7e0f985f7196a0c0c0498a37850600d40e048fb993634ac1f58f491a721cec698489991320f5c8b048998eea1c74392877311f6226465c8def07d645cc1828c3f1e22310244cc7750e3a28dc6248899188128de3ba871d0c8a30ec44c8c4491f71dd438e8bdf17c2226625788990e8a23e66ef83eb196122666fb83eb198921966d883df1989218e65e8dc507be36b240bcc9f1ad20f7c6b247e39ac6348c6c088e51b1d1f4e3a58cb11b720f7c6d0474b8e9632941f48d988e970f6c1fa8ca88b37166c6d083ef1b991ac66c283e71b011a9e68c91b31c1917d612e85f51a4235a46838d77058612cc1478c068beb1cbc16085f51a62340c6938593051e1a9491a88aa8beb1cbc0bf8849113e17d42598dc32366342a2fac2c10ee61d7c6238c070dfe1ae468b459b87e60fe46ce455d9b2a1cbc709444988863672220c72d0e72363a209c41307ba0f9c6d044139b720fcc6cc440d8e8a37221d7c5dd099e1c8a199c4f709a10c566c080731ac50c1e397872d1b090af620984c31d510ae63bc877703420e7c2db858c84bb16fc2e08d6883f336f46d283df196907be2ca85931b55078e2ca83dd225d07662e085f28373170440b416586e2146412e415986da0e4418a8248822f191417240f586de14946b540b986ae188462f40b786be386a051c2ff2039005e01e859b1db10046203873d0e86004400b80a303f207bc80990211f42167c0248ee3107e222c1d740a38e861d240088017014607a480d83f51c5902ce2fa86b11c8d028e0f49012802f1c943a187490e7a101c00883d7002e41940ff81f50bea38fc7e3905300761f5c02782bf1ec1005e39287430e921cf42038011002e0f5c1fa83db01461f5c0ff8e46814702cc0fa80a281671c943a187490e7a101c008801707ea07fc72c40a38e4a1d0c3a4873d080e004400b83f501460a3405b81ff1c3d028e3a181ff1c4d005e1eb905d213607fc2fa8e5120e600f43eb8f7f057e013c08b40118c0a101c3a5873d0e921d0c00880170166028c0f4901a814703d41f083fb02b202e405181f903c638b20accbed03de405a051c0a303de35ec83b40a387f60f5c7168e271e2a3fbc14681b900b63aec05140f583d24062059c0110e921d0c05981ff17d902ce00b80110e7a1d243a180b9016603d46ec8de91abe0fec0fc8cc081eb1d0c3a4873d0022005c05c80b301ea045e0fa8ff081eb1d0c3a4873d0022005c05c80b301ea0fec0fa800681eb005c83b87430e921cf400880b9016607d471340b7857e0c0c43180b7218a23ea05cd09b2116383c1fd90771cb102ce20387430e92004400b83d70fae02cc15f8725051a168418180b790ca218c47a90c51ea902ce7be8f7f1a6e0fec83b8e1e81472cac2308b28802f00441cf83d7080e18043a5873d0ba21d243a1832f0eee1de46f58e111bb616341fd83e10342068c51b8cc51b9235846be81650fae0a343888d39057e280a008c39f0c0217443a18431002211140598017066e0cbc3bb833f0ef23404221858d1c1606840d1842f047235846be82611c0a087412189d8802f02cc00883d70fae101c39e87490e861c9400b8e0f1a6e028c7f78d7b016e07fc66040b7857e00dc02781f51abd028e28a8f0e802f0f5c00884410ba2028c00b91e507a9028e7f780a2816710c43a180b303d239fa059c4310e860f5c0088cd919b6070c051c4410fae18043a5873d0ba21d243a1842f2176))) (q (ReplayFast.packedGroup 6 0xa0a0c2b90bb20e940a08df91aea164403285e907fe158424b84951a2a23f47034141874a19cc33b86ff1ba63d4c218884b19a6456401b81411bc2125c24a81bb9a2623f46fd414187fe4772069c07103e60cdc19d81a11942358c03281411afe0ae40e08d8101a6174c2ec82ef1b1e361c6c58449057217646c585d31b0e16e403281bb057217646c585d31b0e16e42d583fd07fe360c6c2842f092a362415a8d8c838307040fa8d86838305046bf82b903e632846b1806507d607048f685aa900f00dc07780908b573f046c481e30d2a36520e0c5b90ce2078c6c486730cf2362c6ca8d830bae363c0e091ed097d07063b987750e4a154c1834141828236040fa8d8703e631ec65041418ef21ddc0d083a10282361c2d5924e8283358c0d0807103e6328403280d31b1e172c19d833705de0e841fb81410bb2362c0e090c9089319c433981e31b11070603281bb91a243140e5844f0476245467441418b2a172c0f98ca1007a0e5c032819b0ef21ddc3ba81a10b1a16c42da81bb1b1236340e086a511a623448f89103218a183476581cb1b16360c11d868f0cdd034e1d087790eee0d0428787750fae133c2ee8eeb07ae1c8c38c858f0c020adc39281cd1b0d01c60f9833706760bb40fa80711942358c6c38d2300ca17040698d8f0892201c6bf88490b2a1ddc3ba90c90be619c439281e321d605046c4484991b245645f6480783e632840fa8d87089201943bc83410a1e06841cf85b71dd636048f682b90bae362c28781a1073e1de41a085b71dd636040f98ca103ea361c22485c10eee1dcc4248d8d100e06d411882331b121c9425f48498b82164c7f285f11b0619cc2178d88900f143c0d0839f0ef20d042db8eeb1b023e4c68480391f9a12546c2444987ee0fac6bf8d810bba0ae2069c1f300e232846b180651a4607d46c3832f067645bc42590c522b22344069844907fe0fdc6c28d7f092e308c4214449a06236347c992271a11034e0fa80711b0e358c691916f218a23442e081f3194208c40698d8907fa201a0e0c7770ee616541fb85f320621c941198d8c81a707d40388d871ac6348c8b790c511a2211488185c103e63284118822f1b12332c0698d7f03820ffc1f58d851b0212542248d8d1b160ad63938c06838316446b18d2322de431446886e50b821f8c2f88449028319cc6c540d3806e16447d5407183ea07cc3bc877703420ad437280d300e235c40328f53108a212c8ac88491b4a0e5c01e8093011e07e41f883a11ba2218c1418899038206dc0a0858c8383172c0cd8f3d038237c42c785b10d4a37b48f8860d088637ba44cc05519a203a42228cf690c71dcc3ba8d4b0e4a37dc34f87c8909307d46b88f531096456437282b90282210c1418d4b0e561cc46f884951bbd05060fa8d7100ca08bc6688037011e03a40778cf71ba2111422585e280e30ad419d833705da01c40a081e3109234846b982c30ce62cea424c14103c618fc39785bd01a61b940328f53109643148ac88d1180e352c141884917da369a424c1e303ea0ae42f18843045e334c01b8009011e0ff40748dd3088a33e20a0c72f0b7a034c3388269028217dc2f783fd07ee164437f85f51b3a1a7c6d845f58bea210a37fcd6d1aca10bc6b941418e5e234446b88d9218a219c8ac8f531a42018c161830317da0a0c4218d6480e30ad4069833b066e0bb437f826900e235d43468d7c80e301c439785bd00ca3d4c75390c507fe0fdc1f588d10ac217bc2c781410beb0a0c6a541418ef21ddc0d085f5108605042ec8da88dff01c40f188490b2234b437f8d7290931cbc2de85ef11a2431442483fd1ea622646ba4849909201942f448499a420b0c59d40718e5e16f433881e3109235cc6908d750b2219e403188990be6234446c8ed322b201c45f6886291330fdc1f58863889235a2424c67103c61cbc2de8065012e431446886ff1a5e34b425f867907ee0fac2248d2683c71de43b981e28dff019404b90c511a2212c8ac872f0b7a352c14186ff0bd2024c00484bf0b1e00d40e08231045e334a37fc72f1a960a0c0328097109645645f683fd07fe0fac2b085f5089236a424b84951a2a46cc70344498bb20ae422445f58dca143c28984db1b32125c24a85f48ac336e46d08de30bb20ae2069c1f503e632d464f8c9b0b821cbc06985610d4e32e42ec8ca911ca12cc51b83e7196115868b790c511a2212444f82c10e5e17040f985ef0ac216542c986ff194a32ec258849519611a9e3bc87730ce219cc65b81e384623952069d16f218a23442e081f30ef21ddc0d082b9194a165406981e30bde0fbc6548cad074216342d88cb70ce6110c65c42b583ea0cec19b82ed03e61ddc3ba82b50d4e32d464f8c9b197a17040bf85dd218a0ae4391871b11a2329426087251d5a32c2353c3a10ef21ddc1a0850f0eea06843538d711a4235e403185dd1dd60ae439185b51aca13046bb8bed1ade22643f946a780ca218c2dc85dd1be634cc0bf884b218a45644688bed1b5a23ec1ff8de7092e12543534bed87ee45c2431c06507421de43bb877503420ae42c6858f0b6a218c5f68c5f0e4613046244c5f9a66383439a8db29893170403287770a1e1dd428984d50e361c946d985f31a4a34c4694889911a52fb643187770eea37cc6d28df10e4600f404984c10fe6377c44cd10322c5) (q (ReplayFast.packedGroup 6 0x369403287790eee1dd43eb84cf07ae1c8c15b81b70ad6071c2e3823b1bde19bc34784fd085906de1198844806b07d404a800301a601c43bc87770eea068401a82b91b4a0e5c0f783a10b1a163c2d885b5036e37b46f8827b099e1c6213dcd7103360cdc3b9833b05de37cc2e582c11ea61cac35288b518b22eec30e856e83df07d40018035057235c40f98dbd03f200e40f74233a206005a01cc7770eea1c6438d84a7056e070201ac095000607d46b880710eea15fc0f785dd0bae36f46f780350e3a0adc01c8cd11dca37447ef83d707d23a2c6ef40399bde36f40f9803919ee35341f281f90862374201cc0550342029c41686bb08de064a01ac4a7098a377c1f482731a9a00d401e8037007233dc6d28cd11a2208bc746909883df000c0fa8d71012a034c038850f066e0cec1778df3058208cc1338df70d3e1a343908dd11bde07bc5f28ab3048603bc67b8cd102fa431a0f7c72b0e6237c46ef84f9092a07bc1f88da484671dcc3ba87c91bed07be59a82ff1685073e2ac8dcc83833f747844095800607cc0fa8cb48053131438c40098ef21ddc1d0924e8007034c03881f3066e0cec0018009193e32942e08595012a32a40e0800100d6325c0e782ef197a1cbc16080290bde1a9c2288cb8805307cc2ca85c111a6234488190c5039208ec01484c319620fcc76c41cf8eee1dd426785dd0fae1c641eb872521ed07060f98095195217043bb87750382234486280970ad632f415b83ae838307cc04a8ca9010a16542e081e11962130c0e08cbd0e5e17a42f783d70d4e430465c41c18eee1dd42ee87d70e320f5c39285f2812b16542e081f300e60f742f48cbd012a07848648f4919621a9c65d8cc5098a073c65c409587ba01cc8f640098006002404a80670f2e0fac2df81bb038217da0ddc3eb00ce47b204ac0090006034c03881a1012a35946cc80650b8206ec7a990c511a207bc1fe8d9d088636a46038da70d2e078a0f7c5c11d4e070625f867103c6369a0ddcd990eee1dd46d681bb099e17743eb858f0e460f5c15b81cc812b00242ca83f700f2440c46985f70be6076433885bb04ba078c6ba8d73088619e46b6407987ee3b7a004c00301a601c43bb87730eea068439287390e5e1cd400485b504660aa4951809500f206ec1fb91c9110a223486287f90382131438e8719056e16e42ee929f1ad107066bc806517d906ee3bc83410a1e36b46cc814187423baa04ac5950b2236c46d3869503c501e61f5806700e2000c39280d30e721cbc39a80090eee1dcc11982a900f2341c6b28039227901e61f5806725461c9403c85570e4101e62df87250eea1574262925f0e3900263bb87730eea07bc6f28e0d1c2235dc262881b00ca1c6470385dd1b8607746eb869f0aa5000e06980030012050413d80790e721cd46f2407981a6000c004814104f601e41f581bb038200dc15a85910b2637ec04a91dc856b00dc74a427b893601e20e0c1c10b22164c66a84351bf5070606980030012050403c81bb07d6100c0ec41bb80ce0ae46b781bb006e33241178f931aee164c48288d11da621346bc85d717be35d20ddc1bb1d2a08c42c98f931aed01e61f5806700f235bc68387390072489c0dd8095a2b2078c46c86710bed01e61f58067057202548d683eb007201e46878d0d086a473c6898d190b22175c7f28d14812b02542188078837735cc2c88e948283000c00483eb00ce034c0a081bb092a35da0ddc2b90b723ffa0a0c00900061254197833b092e09ec421822f00f202561f5920a80f300dc01c8cc68013000c0f980d300e2327c004849500e60ae40f9832f067632ec2c98735092e326413d828f108609a403c8cbd012e1a9491a40798ee61dd437285d7098a32e43538c2d181e30bc7888c20801307cc15c8cb107ce1ce48e78cbd0bae32e4353807880070ae42dc85b7073e07cc06987790682143c19b8775067606840018c9f1952066c77585d905de32f465c872f05821a9c662800903c6315c5138cb70b22183460388d323e21bcc1e78c4480130ae42dc81f304d21a544218cb70506301c74488d6800700240018dbf03c61a546e440038012034c0a085b7073e1de41a0850f03423bac04a80030462078c4218695050615746be8d4b1c25000e6b980031bc201941ff8ea6812b143c2db81a1073e1de41a08eeb065e0cec24b849504f6210c1188d730376000a004c0d30bca05042db839f00e21de41a0832f0a1e0cdc3b987750676068430c82b51dd60bbc0048497092a09ec4218269045e44043e6855d0ec630ac63182fb18a5002615c85d90a1e16dc0d0839f0ef20d0477580850b2216e4206872f038217bc6ba8d6f11a2236430683ff11be45640048095199210c46b680ed19ce05f49118f6c881b164415c85b91af238246f3806507fe110425f81b911b2090c8ac8cfd167a002468c844919ad0ad62c880d302820ae42dc80711ad201940e08dc50bae370415a88d111b243148ac856b089e0adc676840d1b720ffc59e80091a163334224c22f014e3c82206c775098a103438e42b5857216e42c881c11b8a175c6e08fc1180e0ffc39a8db9092a370a0e0c72f22da3d4a0a0c2b9074a19c40f181411ad236fc03285910ce637042eb8dc50bd20ffc2b08497092a342c47e8dc282830ae42db839f0ef20d0428781a11dd617640a08e090ce6) (ReplayFast.packedGroup 6 0x6dc4dc454f8a5e1a64059857f0aee0e8430591190f761f043a185590a9e29345178a4b0d4e115c0c5834d147e032c4e28527216d1b7629887b70ab51a661d0839f0d2e11cc2114697816626022a7ca4b036e26ba2a6c52d09a502ce00f83d7004e02741cf83a10a9e1a5c1eb857f0a9a02cc76186c68a9b0e7c1d0854f0a9a1a5c34c80b28d2f298c1f483ff07ea41422a7c54d0d2e1bfc34c854f0db91bfe1cf83a10165153e1d0839f0a9e0f6c1f38e388beb1b44363454d8bea153236ec3a1073e299234bc3d70afe0e841cf86c70d2e29a436e8e4e8d2f0e841cf86c70afe0f5c34b83db07e6391436ecec301651a9e1d083a31cc91a5e1cf8e37074238cc1f38e3903fa07a40fa8e291c420e7c71783d70aee15fc71b83a11c660f9c71c860b0e4a02cc0088ec31c7a388c1608e308a9f38cc1f98e448a9b0e841cf854d1c6e390c1ec8e488a9b0e841cf854d07ca0fc4827454d87420e7c82a83df20cd14362978fca836f1a5c37f86a707420e8c0db88170aae15341ec8dc71b92145a0dbc6a707420e7c0db850d1b2e117c2ac86dd07b6371a0dbc6a707420e7c0db845f0ab2073c1ed8dc88a1b0e841cf83a30f0a14342a785168d4f0e841cf83a30d4e117c3ae850d0aa206dc6cb85168ebb0e7c2ab854d1b6236bc86c46ff873e0e8437f875d10361a5c42183ed0bea0fe40ff9050908717d41d0839f209a0fcc0ff906890371a5c2fa839f07c20f6c1f381ff20ad17d62fa83a1073e206a3aec69707ae15fc2bb83a110861d741f883d907de22144468e4710923912446c3d70e5d221642186970eba0fbc1ec83f10742390c0ff90708ebb1bfc3ae898c90c70fdc946475d873e15243ae88ba90871bfc34b83d70afe15dc1d0839f1086415482690590e5e38d41f5884920ad210e34b83d707420e7c421886320a20ff43978e3290c70e841cf8843209e414c431869690871a5c1cf83e507c6210c71f81ff20bd210e34b83e307ca0f5c1cf88430e5e38e2421c6971086218e1eb857f0aee21263ac869b0c15210e1f183e5073e38dc0ff905a9037206c71983e11c69206e1f683db1c8117d61fa85f48dff263422f86fe8e5f009c00f809c8dff1cbc37f84dd11761522408c19d033e204240bc5550aae15346ec8ddb21b11b766e585591bd1073e0e78dea8d2f260434b84f90e5d1a5e4c686dd1302205c2a484dd08da1a5a40bc981073e22ec41390b9221e3f84057861923411a9e40b85590d4d205e1cf90591b3a366c3c2480f821a4a4a3fcc55720b11d7641390b90eb91b7622f86dc8f2f0dc41c747858aa243623aed10f1fc202bc30c843a8e67266c27089868e5f0e7c1d186c7093e1c9e35a810d24051bfe1cf83a3104e42e49498805021a1ad425146dd873e1b7421c86190d7702bc87d46a7873e36bc6d8854f21b11a5e1cf83a3093a10dc21c86b50c3202bc3c245f587420e7c1fd83e9209917a61fe8595007a3b6477f80608b6f16840248f072481018603080ed07fa02422dac06303ed16c62cb85f08b570d5c31085190f0515863988302809f1cd402745538e1a1342267c4af1a7112fe6ca87391bed113e39a840d1bc91106287851309a2327c65e8ca919620b042568c38860f0c1c2208de688970d644078fe0856b155c15a44498cf219d46f7427b8d3e09ea206c7330e72363200bd18121ea005a201c75d0f910ebe12d84568753180c8e642b98d1e08da15ac75d0e410abe3bb87750bbe0b7438d42a98dea47c213dc7730eea09ce2ac87cc846f1de43ba8255253108ce6fb87271c2107be0f78ca91b6a0fec6dc41ef83de32b41f08cb083df0f941f48dcc83c7311c65483dd1949077e77a8cad07d636d20dbc1b703be36e41ec8dcc83bf0fb41ed8db4836f36646ce83e11b4103a630686730c49034e3bb87750bba205a001c1df000502d60318bec812b1de43bb83a117f501c63bb87750bbe0bac391400383e2000a01ac7770eea1d3401a40558eee1dd49544037995a0fe465840358bba130438c40178e663ab2001c337067601c40698003012a07d46b880350e4a005c1778df3006e36f4074805d036e02d402a8d10836f1dcc3ba8269046208bc21e81b7092a13ec3e68762836f1dd43b387690ab222ba074c0171b4a03a4118822f087d03a601e80851be63d4c42591590e4a019405a8d1100aa024c00d83f51bbe13c40a640b582023e4c3b384c31561015647e8d4b1be20a0c79e403781a6000c0fa8d71012a01c40f98035002e37cc7a9884b22b201941de80371b4a07e48b8403783ea000c04a807101a635c401a80171be63d4c42583bd22b2019415c85e300aa08bc6688037011e03bc0748dd1089633da02acdf30e4a17d200bc50f036e06843bc8341002e36941cf8eeb1b7a01541f4823280ab005c6d282b90bae37bc28781b703421de41a0839f1dd636f4386916700ca01546a68cf700fa040405a4055a472344200bc1f3074a00f40f7805523ba1fcc88181e3002e37b20f1c2311f260ea4688405583e60e940f7803d065e143c19d81a1002e37b40f186870d2e37bc6e884391d82015411b8cf7055e01f40538101184d07be1eb87d703f1005e01e81ef002d08ce6ef87451bed07be44687f923b906de03281f30eee1dd42b885b10b6e37b46d2803d03de36f40fc85cd036e15ac15b8723094e13141398dde83df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec03c82b7019a074c6be82ed028a02146e488ab108a212c89591591dc631dc7088deb22a6205c4778df683a7074c03c40cd866e0cec177808305e101e66ca869d198a1de43bb850f0a2601e404380831b9234e40668e1309b60b0c2598c3903ae21941f58f2b0b5237da066c0871b9233140018d610ef21ddc3ba85df1e561c6c3008725212a37da03cc01f00be00946ca87790682143c6be80cd1c2601e46e4808501a601547758d391bd618043b585b3057e37dc7f18db080f303347098d7d1b2a1de42878775077a173403c884b048239ec11d8d3900fa34041218e0b0bae19bc347845680f335f42e680cd1c2636540018d610d3a331401d87770eea45644458c771bd601e47088ee3106e43141208e7b1a7201f42628d010e46090c2eb8e0a80f31cfc24a88991b6201e46fb40cd9afa017c6ca80031ac21a74662803b0582025c422884b2256225c7718e11019a02146e487e11fbd03366ca80031ac21a74662803b1afa017c04b884522563b8c708884b112e45641608d390b6a023c3f08dc907a203323f0ccc5109a219424a8dea819b34e46be805f0006358401d8199067e143c19b80811a0206240768ddb0886382c130824313ea2e4c5f0812d019a1f82014c777066e1dd419d82ef05da1744014402780061ddc19787730676009a495c0031ac21ddc3b98283051a38443aa8f6e804f009c7b748c98e560b0460548998eee1dd493f481b804e420a40bc0031ac20a341458e110932346a3fec5e118951b1e2eb87770eea43ac39184a707860f9c0088df68d3b1a740ff8df70d8e1ff46f583f323b636c23fec6c703fe37dc0f38d7d0d3a36540018d61066e0cec9188d1b1d5e20dc862817f1a723b3c00d80511b620f746e48e2509860bbc0a646c783fe37dc0f38d7d0d3a36540018d6100f601dc6e48d3907ba0f9c4668db11bd621148958eaf092e346a34ec69d0d8e07fc6fb46c79b2a000c6b085970b821b1c6f587390be6234c468912b218a3abc0bf8d1b1a721f960268ece8d8f17040018d610b2e36543bb832f0ee61dd419d86c71a360aac757883722564314469817f1e92076469c8e110e4a157426290830e6715c438c46c79b2a01349188ecf00f634e48b08dc88d3b079c6be46978ba200e2045c46f0a5e19b404581db228a115438a871701c60f52344c36f0696146c2fad20902d5162624084ed093915fe32d8bd08aef3a7c85a82708a6f119c6b5433986720cac155449f8b5e10e2201c7730eea1d643e443a18ee61dd420140f58036452a051c34b014502ce3768dfe803f02cc00f898c816741ac4aa80b309ba1b1c05984dd01ea049424f40f587421ad407a43a1816615dc2c487330dc615fc40d851f0a7214dc4bd80b309ba0e844d3896f12b60d1c7d2869d10ed03d64bd80b309ba03d42fa89a71342118628c8a0e816725ec83580b312a90b962338b9081670b9405981651342206c29e90e6816725ec05982e581ea269a059c92b13360dc41728961109e1ea443f88750a92117c233846301661a2434b8460816729d40598a4a85cb266c1b8852320d60b943f2877312d21ff445c88c5215e1fb46ff8391068e25540ad881b12de14d446489870df625d23fec54908c61ff434b89ae8ffb117c51347e593421ea61b885230d3314644a442e5a1a20dc429187a90a3226d45138699018e0b9422f8a750c321ff23d4c3710a463a941a689a08f2f1b4c86f472f88ce152234ed0b3215e152c34e8dfe8d4f14c43d4469789fa17d22c2c34b0f2d15fe4bd899b060225ba16ac26f05a9153e2918dfc8a1b119c223c37b022d0ea63f28782873f0f8c1fe8e32803f007c28685550a9d02ce27e83a8804f1264155401f803e0e7c0138687086d009e238801f803e02cc44c8026875f0dbc42742e5873e10fa059c0b3102e0b921d1c36d07210b964e9801f932a15fc2c2866f003e0e84172892b003e02cc26e863f073e263423384370c3236442a442e58a5e0eba0fccf471e8906de1af8e02803f02cc2aa84470166007c0fc83d70e5e0b94956898d08be13741d083a30a9222e434b8c75036e057428b42e587ae02cc2bf857707420e7c86c8fad194e368c65141f9803e2634223845f016613742368549117243640ae86a6803f2634223863f0ee61f3400f82e50329007e1d08dc9073e0f5c00f41e383c607e2353c3a1149a31d44e240b38a9e02cc0ca46978d4e29f2059c54f131a1a5c51b84470c7e02cc172c81b08be11b45258a4d0a320b941b88a2e946f1dd40ad8697088e436234bc3a1073e1a5c21281ff0845289e1cf80c70871274e07a898c93730dbc95f4949869a3a9249fc30d1e4503d629d87750a82063c86c402d8a360d2c07a402788be14ec1d08027005a3bbc22a474589b21d148dd446188c225242318a4488c3119c230893e93530fac71a49818f66218247eccdd071d23ee055921c9133057444c48d787123ce20dbc1b71351227e3188e1c836f06dc4e948998eea4a82446c6331f3922163188f9c8d330e7c31a869890870dc4421484986ca05ca421c34724ce4a7224fc39f0746127a40dc77325591e1686d81688ebb0c3c0da82b08dff08046fb401f804e007c04e88648d3b04ac37284d68d33031c21f4689873e3c922a7c54f0d321a742a786990a5e1434344855a8a9f1a641d0839f0a9e11cc0ff84248d4f) (ReplayFast.packedGroup 6 0xf9c2f2850f0a26384c26884ad0e5a319416b8760816b0f9c0018d610b2e01cc05a8e131f6e46248ce40b580e6000c6b083e70b7e165c2eb80390e4a07640e688d1056e3b4c363404f81a60044027874d055e35f401a8dc90b7e000c6b0859700760fac01c85710bae382c7f28ddb00da3a647dd406d800635843bc87731122225c89588d9001a16c410c86710ce618f4702404f806a37240e98cc507d6000c6b0803b1c2616fc2cb85e5073206643b98775009e35f40dd912f0b6208cc05a8671056e01b445581c11c0a211445a86ed0dce44ac2b78c730c3a003205ac0351b920fac0018d61007616fc2cb8775016a03a437880cd1f763b5476840e983821bb462040cd84321794119872507d6000c6b0803b0b7e165c1cc81990ee61bc43748fbb1122225c89591f111b206c430e85b105063814338827e816b1dcc3ba8c730dde30fa036c0031ac21de43b98fbf043212540368db0809f07940084035803e00d470980110ef21ddc19b833b009e37ac05a80cd1bee174c7ed85a91a7207b42c68d7d05ee0b344b840cd802205140748ddb07fa0332074c011009e37ac05a80031ac2165c1708d1b03ae20ec46e84431c1610c466d80031ac2165c2178e05043a03a2170c0b5009e125c6f542418b6602520ebc0031ac201143bb8773036221641418e110eae411a0a2c04f1bd602d401a8e130006358424a84971c22346c818825110b102d60278deb0022000c6b085131b62168c0a281d3198a075c0fe8df7016a34e462584c3088617842228e0b1afa340475f8cdb0aaa04447ea84a2816b02d40018d610b461fcc100d1031a39075e6ed81d3198a05140018d611b62168c02480351c2600440f281fd1afa37dc2e585e91cba340433b84511c1505166d8801100f237dc1fb80cc809f013c6d880351c2600440eb8df7028a0fd41008cc4828b007c01a8e13009e075c6fb85d30ef21ddc0a284dd0a26132a0ebc0031ac236c42de872d07e63ab484388d281a7074c662404f806a01e4069801103a6331402780031ac2384c6fb85971f6e234c895803b03620a0c46c915911a243142de84dd0022019459e856b1a360adc24d87610621074e0fd801081a700d470980791bee1cb42de801107fe0fe46628ddb088610bc2228e0b1c0a340460381eb11a235f4862824300d6072a03cc1fd002100d600882f900f237dc2038899006a034a0a2c97d0b19034e00887770ee60c247b78e1116b243945ab403580220be403c8df7080e00d46f585dd01a633141fa83fb1b62376c238841881a7004437f8079802201e4066c1fb198901e63eb8d39002200d46f580031ac200ec03183ff01261fc486280790e4a0abc02a8d7d056e4aca03cc011006a37ac3eb8d390006358401d83ff00c6024c8ac88d90b2e0764027c1e51af900460018d611b2a1a746628079009e03340088df70b2e05140e98dc901a61f5c6f58d3907fe018c2da8db322b235f446c8f6b0be616ec12a8e0a83a7000c84a8d60828b000c6b080111bee013c066869d198a074c0a290951b91074e00880030d3a080a0a2c0111c2605143b4804f0bc23c542668c4b09ea44fc0c94145802237dc02780cd0d3a33140018d61028a42546e481d70346074c04a84cd1bd616b412a826707fe3814705867318d1075e001820283a7068c0a280111bee013c066869d198a36542f08095189616cc69c8db105860fdc61e4145802237dc02780cd1b2a000c6b0869d198a0cbc19d8e11055a0a3460c8c0b07d60ffc16182031b9237ac3fe8d388023013c0668d950006358434e8cc5065e0cec0a28deb0022384c0e98e11055a1d9414686a5183228546a585b707d235f46d88dc90b5202520e9c01f0022384c34e8cc5028a37ac0018d6100761de43bb85a703a6163400485d51b923ebc6be41d38022384c34e8cc51b2a05146f5804f019a000c6b081a31afa0b046a58a1d05160fd468d849b1b61004600f804f1b2a000c6b087790eee0cbc19d85d11132180439e80110b1a3844156828d1409051602781451c261d2444c4145803e36540018d610d3a331401d87790676144c0a287551c223b8c41b90c51ea635f40d18c66828b007c6ca892b009e033434e80030ef21ddc197833b004e0ab460c8c0b142a0b041618d7d1a721754625858d1b9216a443240cd9b2a1c9406688991c261cac3988e11004e37aa066c7251b2a000c3bb832f0ee61dd419d8df7097e1cd42ae8deb1c221c6c2b8881a809f03340a28dc91e2a074c6fb804f097e15742608dea809f1a7466281d31bee03340d181451b9202540018d611b2a00ec15b804f1c2216cc6d883f71e2a129c2f083370ee61dd419d81d71a720bc42da84c10e221fd46f58c7118de219c899830508c213a20ebc7d718961da45ab41d3819a068c0a28dc9012a178403c8d950006358434e8cc500760cdc19d85a70b5238446d88ee3107e222c8b18deb05c2312c1784145819a05140f48df6828b0ef40668d950006358434e8cc500761ddc28783370eea0cec28983eb0b2e051469c82f10b6a42543f9872522563ae440b81b0828b000c6b0869d198a0334175855d2129033615b8d950006358434e8cc500760cdc3ba833b1afa0bbc17687d71b9222ac422884b225645647718c771c2237ac40b84c50362454c2cb8df680f336540018d610d3a331401d83370eea)) (q (ReplayFast.packedGroup 6 0x1340288d111b4a0a2c0238837107a4314769886700be49cc0308df3012e0b04039806b0ac236f467b82bd1bbd018625387d7098a36f46ef83db1e11017e6b8833706760adc17788ab0fae36f202ac0031aaa00346c38011065e0cdc19d8d2b00be0a0c15682ab093636940f385a300920bb46b8806f036220dc8628097119a37cc6de873b00a9017e69580031aaa00346c3805f051a0a2c6f88d11093601346d281e71ae2027403d8dbd0932377c1ed87c680bf00340f38d2b1b0e0cdc19d82ed1ae20afc59040358d3e09ca006c01104f600440018775016a00342cb859101a631e46ab400d81aa00440f281fd006a01e405a805f028a019415b8003001a018446988d111b244ac769915901d207dc6ae40e980061dd43a381c10e3a129c7848d490076103a030c5c10ee61dd4030400d816a00440f281fd006a01e406a805f028a17043b98775001a234c030c5f101d20762006c1ab00c202d400881e503fa00d403c80d500be05142e0819b225600348f841ab80f225fa030c01103ca07f401a8079016a035402f8145058e0b2c2e082f90eda1dcc3ba86a50dd21bd42f98c7118e623443a990c51922381c62e8ce1047e0d34770838c801b00440f281fd006a01e405a80d500be051416382cb05f21db43b98775001a31cc62e834d071a21dc43c90b900c22f1c131826917e631b41058643191e21a2030c2090c3a4b64434400d8b82000c3b686ef0be6234446c90c522b23384323820b1baa3564647803b03620034030834f0355051615b80030ee61dd469e8d6d1aea06642cb8677039216ec2d8800f00ce234c46a8d6910e207046bc814523e218346b986950f9a150423441458eea1a9437486f51aee1d4c638405f81aa02d403c801103fa079401a80030ee61dd402f8d591aea165c2e08065039a15ac39290c50f92234433885b080bf035405a80790022000c3b987750b76017c03281c50ad606ec86280071aba234433b87471f821f2434a8d5680bf02d42dd80d500f2079400880030ef21dcc69e8d6d007619dc2d888d311b244ac8ac800d00c208640e4805f00c634840e58cc9035e05146b941cb83ca339c03c817d23463db20e4c0031a7a00ec2dd86770b62234c895800d0432165c0d8828311b245641d68cc91cda489c68341c58b76000c3ba80650ad6431446890310376001c6ad867718f23f046ab41bb8b7615ac86288d10ee61dd42cb85b1039a03a633887250f91035600f81fb016a01e400881fd03ca00d417c80030eda32b464f8cb9193a322c0cd85c10cee165c2d88fe511a6234465491032256431446f80e9192e02040dd80af014e072c007800100de06c40068c9b069e1f5c65e80d5039208fc0e2823b1eda050c1ea85811d6e24e402b8ca4838b1db43ba8c4118661e54323838d23e221dc354886881ab0d3c007819b038a0b2c13780d50552192a06ac60f0c1a03520e5c003193a17042d888d3225606ec04088d1218a165c0dc856b04760adc0e08f6d197a45bc0be8c9a83831d1c02a41bb800632743bc8773192a01040d7800d196e08640a2c695093e18f2074c24300d606e205ac1fd016a07f400880791ba207946b880351bde0ad46ef80031aaa00ec7608cf701d2020403e8dbd1f9a34aa074c0790eea03a45ad81fd0eea01e46e8801103ca00d46f780031aaa06646b885c700ca00ec7608cf70ee61f243a98df10b421d1c6f986a5028a334417c830d037630ec62d82cd1cde34ac0be8b9c837701940018d551bde171c0cc84490c8219146f681cb086a21146d2839723e105160778807157a2b0449e87f30c8247c2074c1fd1ba200440f280351bde000c6aa8d7100f200ec7608cf70d2a03a4390826904ce10f47b6818b256d03a60fe801103ca00d46f780031aaa37446b8807900763b0467b82b50e8e37cc6ef850f0a260c3413389151a5613542588b5080f300440fe82b500f103369718878806b143c3b987750a261a343e483a10e4a1d4c3a381fb006a096c228806d09a209ac417821905ce03340748dbd1bbe304469540e98006143c28980d301d2234c468912b1da649246a3803b1da1034e00185970b26356a066cca9197a327c4728c9a806b143c22b80030ef21dd42ec866f047601e401a80cd197a327464b8c9f0b7a165c03585e6819b03342cb803b01d2234406990c519c235b2074c1d90be616f46bc40d391a22364862915919c2018467340cd800634f46ad8d5d19c23bf48184035800635546e88d711be633dc2e5806b196a03b401a407980f237446ef83fb016b07ec65a407983f600de01b83fd07fe3732036c1df1ba232d41f28dbc809f334466783e3199900e667883e319d900d675e8ff88023004403c8df6802300d46e480031ac2165c0278deb07ce004470984ad0e5a0efa008c0b51c1600d46e4804f1bd60f9c0088775019a0abc6be80390ae201b438e82b705be133c0e0406d806a372405a8e0b009e37ac1f380031ac216fc00884a71e1207ec036803b198903361f385bf000635842cb87250e8217cc70888d311a244ac7698859115a236c68d8d391a02040416f807d104605346be84a703d63eec66240b5806a37240278deb07ce16fc00887770a1e1dd428980b51afa176c0668eb905ba07ac3a08723198a38442538fbb23122412066c01f0ef200d46e4804f1bd602d46be85db0346) (q (ReplayFast.packedGroup 6 0xa600485e5001a000c0148202808336141ff8ca08073113c2068d848053004401486950d3e00e469d843c80730044014850f0d3e2f8a014c009001a004401480390fca221c951403980721dcc3ba80411b0a35bc694817f108a440c8958eaf1a1e126c6d080491d9600d46e64041866e0cec17680390ee61dd40208d631a421ce40278d07093635941f987c9008e2cd2027c7730eea3abc145883d10ce1f2418180478e76018a020c33b0072000c3bb832f0ee6010469180470556342495185b30dc61cec0898d8e808f1dcc3ba804d093635fc1f987c9013a1cec03d87e2808301040238d03093634940f083f300920f02023c7390ee61dd4757828b107a219c3e483030e760b0469940418e72165c3b9877500de05fc6d9884507f244ac75787cd0082126c2378d0c80831dcc3ba80350b3500e6001832f067635046a88d3d0e7200e4155849b0fca351468f859507e61f5201cc0031a7a17046a08d510e7200e468f87e51a0a1a8c4438d448073170400187770ee60afc0378fe31a8a126c2d98d050dc61d7c39d84b11ab900a6004800d0006143c28980d3005235046a88d3d089e170401c806d0fca347c15f806f02fe3f8c6d990c51a8a0fe41f388d1000e351c2f78443085e35643398d568073000c6a08d3d089e00e468f82bf236100a601480398a261f942504029801a00240698011005200e40208d851ade34a422787d4808300e403d80d3081a01046c68d6303b2234c895885924623422020c01f081a09ec287803900f6034c001833b065e0ab42f2877906821dcc3ba87c90ece01046bb8d6d051a002c5028c171aca3bac33c85af1ae501060ec88d311a244ac8628eaf02fe48c468140398ee61dd401a8f770b3500a6006833706760bb400480d300060cbc15685e500220cfc3bb850f0ee61dd428984d3006a1f243e687250ece1c8c2eb8047082600a402884a1013a008c03a812904c200e40b1816d04d6013c10c804101421f6c0d9404784ba17cc46890c51da6017c030804700e6073c0ee8de280c336040bf8d2680bf35bc6b48047915a20646904029804e0f9c00d40279b0a0a346f2401b9b860a346c04009803607fc00d8011001a00240138cb119421a6c0018777065e0cdc3b9833b03d200a465d80791d860aac2e885d309360bbc3a584408053007c64f8cb10006327465087790eee0cbc19b833b0d6a1cdc14682ad005232f43a185d101aa306450a858d0b521f4a014c01f0dca0b041778a0300be302a013c003193a3284197833b0eb2009c0f482ad1976327c014828d008e232465e40098036004434d84030036004400681e9000601846a88009012e023c6ad4009800634f46a0833f066e0cec1fd83f507d2001c6a28d49088a110c2d480d50012338c1308d5905de357412182c113e5023e0018d3d00ca35042878513021e35142d4808f1a8e473c05a8d5c811f000c69e8d41066e0cec06a800905de35741608a1c80c3006c008800d03d200ec04780970122035407680611b1e03a46bc40618076024406a80ed06760cdc1778003065e0ab40308d851ade0a341608c0480c3174c001833b065e0ab4030873101260a346a540ed9b1a35dc70691dd1e023d4a06ac33706761f5c1768046812735dc146800b140a35942d4800880c300ec34d8d8d1ac6019403087f30125018600f85a10ef21ddc3b99103225646047688d7f043216a4030858d1b12290c3108a48812300ec13d811101aa360c6c08d63062a3f3469182f5244e02444038d0901da332c76b8ce8822300ec6c28de51b7235bc7388ee281ab00ec06a8dc31ad203a6771883923b9035601d806718ee1fcc3f8912b1da63b8c8ce8d771c1a02d63a18696812f006c008869b0ee61dd43a787c8811f00443b98775012e006c008800d0d361dcc3ba87c90d36174c76181e90ef21ddc3a186011e563c14253808f016a3612047c0090ba6000c19d832f0d363b0c15687730eea0fec04787730eea035401a8dd681ab0a344b540b59bca379c4818d6e812f00d40f7408f806a360a03cc74f1edd01b6001806d1a82356c1478d0480db3bcc14682911a1101862d2806080c70b0c6bc40618d2218f202fc5fd244101560018d5d05163462023c7431131006e001800d0022006c101801f0006355465a803b1b0e1de43bb81a3008e34ac03180550b6a1fcc3f8910322563b4c7718df100be02542c68dbd0b723c6202fc0031aaa16cc75b8da480ab32d402387730eea01b402f8da507e2015202fc1a3012a361c69580630006355401d8337067616cc6f88ee3107e4564047827b1ba20fec0768ddf19ee42941299002808f068c0018d55196a00ec6c38199065e0cec02387d71e2a02542618df30b1e377c398805f07ea0fec6d28dd10b6616bc15c82ad1be21d9c6f68def051a3b8c3528a170b8618347d9405f9be6361c6ef873100063554197833b00be36942d982ad1be21d9c1468c1880bf163c0018d551cee002c6888df10b5a37b47d4805e808f361c0368061008d01b63b98775006a01b2030c0031aaa361c197833b00c2126c1568df1051a2c92030c0031aaa361c197833b05563f246884047996a36f403380031aaa36940f185a3045a3444023805f82223342023c0031aaa1dcc3ba804700ab00d46e8404789ca3bfc403401b801a01540f380031aaa361c6b88ecf0036) (ReplayFast.packedGroup 6 0x487211fc85f062508de38b87de84672644310899c845b189c882832b0c2d089632e87b0815b0744056400b9006202447a88d90015085629a83c71b6d08267ec817884030dbc9038c1e83ef085464341ef8ee639e20f6c4df08c615220f5d10d08b204ac31f923a83d3244c855858483cf149460f41e5816208947c841e3869a337c1c841e18db61dcc0ae853d0a2e120c22d845703c2066c247879082470d940918f7483c3116c22b819b086d077e1e38c0883bb0d2c3c2858483af209c85c8b9a83ab043471d41d389423ef424e41cf88e646da0e5c4730db907261af878c838b14c43d680270f5d07063338661002d00ee01d80651fe615aa0ddc031128906ce7d39110835f0f8c234889d249106b68ec8f4c804f175c8828611004d06ae3859148833718442ec8016833305ec00ad293002a443a0bfc52b01fd051641289090221044e1da80c3087104468878fe1021f02bc30c910081ff0df485990af098e1e7406580ed8c7e4512074c52d05b5007e00f828481bb007c50540d5803e3132069c01f11e502d600f86ce8143007c3614097803e0b4a04ac01f05ad024e00f882c8123007c966408f803e2f4a043c01f1779020e00f909c80f3007c8764071803e4a22037c01f252d018e00f80dc80c3007c486405f803e47ea02ac01f1125014e00f91ae809f007c8544047803e459a020c01f0c5100e600f91168067007c7ab4029803e3a72013c01f0f1d005e00f858c8023007c019400d80f610247dc400b8b261cd407f8f488013005c00580090bca00340088003065e143c19b80290406155c0c9818900ee1f940134029801a002400b85e5000600a410140378a32148c1d4403580a63be2014c075001600441979231004f00a49088172802f0044006800b0ee6005c2878775006a009c34684548053155c0ca40278aae1f3200bc33b1e2a130419b85e118960bc426687730eea005c3b9877509ea006e13387cc802f099c3e4400b801600a40d180170772025200bc017006e00a4004800d0006143c28980630036351c2df85130006143c6a38027054e139a013c003094e12b42578d5d00e2347a00dc01f001a00240148063001600dc0d180030ef21ddc197850f0eea0cec2898597003616cc24d858d055616e42ef85f309a2234c8958027183a304c0d881d5008a301437d8d18804f007c0048597001a00a403180370eee1de40d1800b003616cc2c6849b0bbe005c0138039095a0efa01ccd810516342a013c0551b1d006e00f80090b2e00340148063002e002c01b81a30386179400187790eee0cbc28787750676144c15680270b5e16342dc85df0be613443b388d118ca31c460c8ed30a4e075400d88ad187a12b41bb82d4804f000c19d832f001a0ab400485970052018c00b80370bca009c6c48dbf1bf616fc897828d11a6234460c912b1da61d9c0d888ad000234b41e184a700e1009e001833b065e003415680090b2e00a40318017001600dc013801b00da16fc897805b11a6234446c912b1da645640d788ad0072332c6918101248d00e61468c771a6232ec041809c804f000c19d832f001a0ab400485970052018c01b85e518321d9c3728027035a2ecc895826911a608dc89785ed1b81009e3ba8037183a1dcc60d80110c42305c3e28c15181a148c1b88c511bfd005e00580370052002400680031aa236142cb80171b72018c89788d322563abc687849b1bca3b8c01d8040802f00240018d51001a3614646800b006e00a40d185e5065e1db43b987750676025478a85af0b66378415680391bca009c60e8c1b18321df43b387110dca1f5c2668c051a5244fc131837705762e5c5d98f672299002e01b802900120034001800b1aa2368400b80470fe6234c02787d71a5216d4020404f800635442cb83071bce16f42f940478006421c6a84017800635442cb8db900c6017a005c037005200240068011002e011c2cb80630016366489788d922b231dc027400b80c6002c0308d8080c71ddc28787750a261c9475c83068017002c2cb87770a1e1dd428980631b8608044698fb71b8a1cec75c40638e7201862cb805fa25e080446940478006143c2898d451a8e31ec0f38c9c802f00dc0148009001a000c0238d450006350439c81a3012a163c0f38c9d007a005c6a985f6802f000c33882371ab216ec33980171aae16b46ad40478052068c04a80370012003400887730eea011c02f8671046e01846d48677006a3672030c7390092002c2c780610b5a381c2dd8e7280c30184222843680c3143c3b98775006a116a02fcb550d2a1a7c21b40478b1e35fc024804700c21a3402f40618092011c2c7823700bf362c2dd8e5c808f19c411b8d8b0b7619cc00b8d890b5a363201bc029001200dc02383ff07e6013e0f38ca4808f36841fb804183ce32c201bc00d001200a402080470d6a00e40d1804f00be02542d78de103ce000c6a880371962110c01d8de31dc616ec1288c0680bf36e42f281e711f1013e1ff83e7009e079c654404f87fe013c02f81e7006d017e043844323b632e2027c1a3012a16bc04383ff009e476c65b404f8b760ffc02386b50072000c0f38037193a301c469912b035e10c464a40419b0a1ac402083f300f6476c6bf4047809e079c023404f83460ffc1f583f71bca36e41208da0808f068c6588cbb07ce0fcc65482411949)))) (q (q (ReplayFast.packedGroup 6 0xbc2c58199133a034c0878950825f08f406981d906b602944a8899d12ba14b415d820881a702944a880d30dca04bc0ee899c825f02942bc801d005e162c0cc8951014a0be41a5824d133a255c1b7812f1f4909364a882f9133a147449381ad12ba0d6c126832b1345034e06980a512a2267415081dd847a0c2c17c823d0a3a14b41a5802509021b6495d81d709aa043488e887903ba0b2c80e8a2c854302942bc801d005e162c0cc8951014a2674158836901a614b424084d505661eb43de82a106560632159c36b06e20af40a18a2c85630be41a5838f025f321443c86b5025d0a7e35a838c81a702944a8829f047a0c2c3848747133a14b423b82f90a3a25c44d1836b01a6093214fc2b1133a02944a88579003a00bc2c5819905f20d2c0d381a1053e1c5c150832b077e0e3c64288790d6a209c40782b285430be41ad8991029a257214fc2f91346093414f82a11d750ac617c80a50a5a25442c0858b081a1c6c16f827f05620a84240885b0882069453d858510ee457c4e7842f17490ac617c827f014a254475d810d053e110453d83710b0a077443b85030ac509fe0528579003a00bc2c581998dc604a475d412f904e0e82096c51d06960e440ea84b4821f0d6c22240a5814a25444ce851d021e04b41958997025e0c044b5835b12ba0664104c99122f2249a0ccc41312ca20ac493412f933a02944a8810f025a0cac28e812f04b60d6c4ae81ad124d04be35b8804825b00bc01281490696065c490898312ae0dbc294827f05623e94104828310ee21e4096812f2166209c0cc427f932e0be417f827f12e10ac628e834b0562244412d878085630d2c3f68fa512ad034e1ad80d2829b1adc45940a5814a0632069c95d1b762642052c10f24ba043c1c4858b047a1dd42bc8581034e057406987bb09b2009401780a522d6429a056c3090159043e4ce89a3021e08f40a682f912a2068428e8a0f14c2075635a887903aa0ac2222c1a70342110e156872705550536087823d12a216040d1858b034e0534372872306160764193835b05da110c53d89f10a3a06b44a74443805e00940a4823d03b20d6c4a881a103d2296c29389ef0342254411e81e906e207641ad8327034600740d2802b0886032473e914302fa21dc72f90af0f3e18fc121826113fd110e058894c83d30dc41a5851d03d10536087823d12a205341ad899d047a11064d1824d86e211020a6c10f047a05344a88983049a26741b8834b0a3a0e3c43b90af08a6277c4058936849b29ec51689f1129e0dac126917c88830d2c0d381a10a3a32148f581dc83d3321440981dc829b068c185814c821f254408789970b16160438c81a303d20be40a6c14d05e507a64d18371088207a452d444193460dc41a581a7034214742208c8503ba1ad435e810d140e0acc1ad89e3035a2502220c37103d1043e4a8834b034e06840878a7b145a29e4221836b0146321443c86b50d7a209c50c9293021a0acc1ad89f122fa253a087c371088a161443b8879215e209c220891314b6112c087910e888b265c17f8a2b143e1bb47884443945a0bfc53c444194ae114c5144431932e1bbc4b8442f878e0022206c531081910663de9112882714c478d440f869a466c3c0440d8f7a11da203d0ff18fd0b6e16d89de846708cc4ae44038346069c1c192d2878715e42c58309061a1b8a195c15d06550f060bf8876877f0dbc1b589be875b0d741bb43a98a3215121d0d293071b043475d4377834e06848ea43418f6e3cfa0b9c35d02e50cee28c84b4865f002473c432b8eea0e24870427190ee42cc4ab89a304e2259218ac36d1d490a361468970860f13e40e7430388f6463a170c79d0cea151a16dca2b0c422892157ca6b0c42279a0a6c1a3004a00bc0d3814917aa053211ec23d05f225dc157834d06060b847d2887709f60b6c17043058a5e0aea181c2af12ee08f417c82f585160c4a157c2af13390bc617d8312847b08f44b582af003a00bc4ce897702520d4c0b184fb05c20dbc1c8887705b744640bf87bb134508f6157899d12d625dc11e817505c20b6c16e89a285b70d4c0d087bb03560b6c1788970847b25dc1a981a1047a0b8416e89d50f7606ac16d89bf05e321e496442dd94c20a2e43c8111904e42e4088423d92ee0d4c1b7823d05160e4443b90b3098e268a145c1a10f762edc968828a847b0dbc1a980cb05ba1eec0d58bb7072221dc1b7815506a61dbc0d1897104de0bec434900d047a259216ec36f06a60e4443b89a3215e42cc0d18669229a04ac37282f305ba068c8598669025642bc8a686e505e63acc31f852f0aae1564444915f12e249f44c142e782c6063216dd0b9104e0d4c16d428b9dce3a5c1458ec485c3255c0c5895085bb25c417d82cd20190b6e7cb901e85af14c416ac7c509f611da169c0090a2d0b2e3dd88d6858339e400490c3057f05b475142bd86de0dc44ea42bb8f8a11da15cc4fb0ab50abe27d8f43003a00bc09487c10da2128477b87c1055d0ad623c855a855f4854368842f09490aa600e802b10c20322153ca3d05f628b2147c9cf070a27fa146c96b05f625da0ecc1a703421b6415641cd8b2e07640e688d300023982142c15b0ee60d94870427f8b02068c2c581a705da0bcc1c1871884f721dc28190d284e71f3c882425d8a56080212dc99712d61af44ce42418d2a) (q (ReplayFast.packedGroup 6 0x43e135869521ad039e4ec85771375006e3b780f70dae069c00d806d1402275474f8207019e21dc0bb82c5145901b62c585790b0e160410b821a8037062c00d832b02e201b206ec6bd096901b612090d68037056c00e8025005609345378519096a078c35a861901ba286486b817102da01b4870400d82b60cdc00d80e7030e060c1c2800d04d5039e1b4832701ee043c073894d126224ec4978933129e1dbc1a68207072211140aa838310ee24d42058936821f0e1c4d140e786d203dc13580e704ae1b5c1c8887710aa096450089f113aa081c06782490c7e043a12cc0e70435095e51e821b8cb6043a00dc01b12ed043e7a8853d021d006e10d81870036039c135833702b600367a885810d0e1a3c3458437001a09e210dc01b01ce09ac07b86d706d20e4443b90af066e056c2c08471021e18fc343868b0f3a10dc13c851f001b003422b410fa28a064a00dc0f70dae0da41c88877215e42cc3b885870af2068c0d08267070a0dfc31e801b13de273c51581550a56160c0bc914d05920b344348f8d0436402200dc25904ae0dfc1338369064e006c4988445128e1884225401b81ee1e4c087914504ce006c018410f84ce03dc36b839110f242e428c852325ce043c05c846105b502e623380b8891f161c2c085790b1611c45db865b0a76085c22d446986b60e9a230c519072221dc8578453176a148c529845f08c61e74521863f250511160d381a105561114092892c889f0c0c15d4239834a06841b08238889724d4867894b047a2514224c51903c5110624084ed09a910c624084f10a6a0f3c2a9442f80724aea201c0df01b20044049861e84a33d241288ee2821709f408540f981f603e21d0c4830a2d0e361b2879086af0d5c35b878284f70dbc427827b1b750dde049913e867b0d2c752433186020752192c54919ba213a165c34705950aee0ae82ba8167148c059431b87de218a188c70b080508b63da822c85271a0c14940e989da03a2112c387044906ae3dd81aa85bf000c6b04221869e0882162c37305890b4643f8324848f0c6c12342cf867a47020c2c15503090b2e17d82d0857711c42bf42b386da48ca08ac34f02290ac61a3861a81230e0c048406f870601ba0efc48109de077a14bc7730ffd082e3d98d9e84131ed491f41dd9ebe0cba0eac8fd0a8907163db81c481ef03dc4934199870e0d0a0cbc30f047905361b792d706e903ae73c8a5c805b0d2c1b78525005a0e4407591fe825f053414b89f681ef065c3b9820906c603dc0c790e081ef0da4105820906c6161c2c081a5034207741c28381030e060c07b82b10cde04bc0cc82390c320752154c5232081075610589651346148c82089908333065c0ca81dd070a0e041b482b104160aa407b81d503310aa60cb87cf1cd20aa2158c26904110aa670e82a881ef065c51a8005141a0d1c4fd8a2105f60e2c43b826f041629bc1048363034a06848cf86ef14ce03dc44686330f7e0aa411c40f7832e28841058a6f000a28341378a35068e27ec17d838b10ee467c3778a6704120d8c07b803084bb283451a8a6f04ba2722142c3470a6d082e104836306560772104c2090415039e012802b01cd082600e802b041203240b8923f050a009434682b104ae039e0c180e6856318c42388581004a0c0c5fa420b803a00ac10480c9050a065c454826a8413065c3b9818f03ba490c10481a5034e0d0c1c2826a84130d940ca41dd832e064a0ecc51b1055065e1058365032e25dc1058285041207641c2837f070e077418982a190ee42bc15042a389e641820d9c3c703650a864d18957086245320ecc20b031607644bb820b06ca0a1410492d105421edc1c18e1d03ba25944ab80cf1dce0c4473482a28543082c14283691322268c4b290b112ad0766105836503b21e4212ec34704b90a5e1bc89c284ff12543c5424d86e20db4500420b831a082c154877302ba14cc88c8e912251082e0c6820b02ba1dcc2c38581003a06940d3802b01920d8c1a188c303064512105c18d02ba1edc3e187730b0e16040d281a722021e241a18385030619bc8a24209816e08f20ecc63b04d5065e3e1923e81ef161c2c0823b0cde15e40d18197034a162c0d087c1146a248c8da8a2114de00143228771141a0d1c13782fb072221dc43c887d215e467c912885d101a1fa493586f50df2082c1038a4f13ce076433e867f0c3216443c8823923e21ad43a88753015e1fcc14b903320162cf407b41d988be11949418a4083ab0a141b481d9041207544c84209947228f408bc467022d07661b28503108218640ec8a3908ce410451e41d9850a0d941c086d106ee0a34283850506d207541898a25142621e486f826f25c627b20eac36508ce076428185050a0e075482081e98c3221020eac28507020db451681d514321b441a3826f21be0e4406689f083b3119c1b68117134507560d086d3061e0cc20ccc38512c905364fb893b1472270c8588a3c825f117c22d412d859e3aca087c2671ad624c423389ec81a70d6c18581d8814b029427680a512a2034c097899d021e06640d181a7034204b40f48445029a0c9c1778717134505360d081e903aa277c516814d081a28920eac34b06d640740ea8c84825b04b40eec99705fe25c2096c1a3034e0684222832725160bbc38b82b302590666097827e821f04bc0528579003a) (ReplayFast.packedGroup 6 0x20c22d8433092621220a0c46f08ad04be874879c821f21fc43a8877215e0dc4291851905c2112207cc52f08de115207bd25903610036006842e81d7003420140d5801a0dda069c00d03c10326006819a816b00340e04027801a009a055c00d0389007e006801e814b003406a40a1801a02d204bc00d0645025600680968127003404a4091801a0502047c00d0125021e0068090810700340474079801a021a038c00d010501be006807880db00340384065801a01ba031c00d00c50186006806080bf003402f4053801a014a027c00d009d011e0068046808300340204039801a00e2014c00d0051005e00680168023003400840559d6e168c73a4045808a03e201dc37b205100be05591128057081c9574025866a14443d7401b9e8a07e484283f71c99003600d8267003603dc0068541004a2534539818f04c628ec11d86d7005e273c147803b14f60394015403b834606942918371072221dc07290af1c020982017c9ef0dae119c29290b7075e032c43b887f216642bc43a854b0a9200ac53d81dd229a12c452d402b834606941c39290804b00944938a39001a00ac012801b04c6278451e8523017100ae012800d0a82006c07b8a391276098c4f080b90a423cdc5184025801a15040c9800d00360094131802b069a146443c90b925ce00bc310893113e2119c5da402f90ee42bc1a6851914ee148c1b88bb50f3a117c31f80e50a7a116a015ca61134500968eb801a803b0d3428c84670c423bc2006c01b01ee16042bc858b034e003401587cd031e25140028775070e015400e826306cd0076006802b031e069c2c080f70f9a1dd42bc858b00360e1c02a8945000a28345358a35069a1f442c391b5003a009410b816f23e60abc1888a2105f63f141b5887d1d9a1fa435a92bb22f6293c520814d08ca272433e86810c7e179404e928f04f100ae00680f700561f2411e8977014a1b641d6402b8036098c07b899d01ee00bc3ba81a70b02006c1c385790b16056c02a83450f7606940158025003a02840c5895d132203dc4bb89570c420ebc43c90b904b61dfa006c00d176e006a006c9a30376006c13180f7003608ec2c38579034618f400681fb03fa065c01d800905be35f47028cc51bee0f5c2ce8065037219e42398dda807700bc0c5803b12ee0dfc1b486d705420e4201dc02f02b615e42c3863d0b02162c0d3805502e24402006c0f7005e062c0ad85790b0e18f400d8581003a0694012858b034e0684015800d00760154050816f02e208f4371806d1e5241247da8e8120860a4410e89dc80db069c146923d12ad00ee2bc85870c7a08cc702402f814a26b44f08a39127645e451d401b807600bc0c3801b01ee01b450d8a2d145627cc5128e9f01a621dc51090af0a9d01b607b8187007600bc00d810f0f9a063c0dd80c900da267412681a70a320d3422484b507221ad443b88a5215e03ac29187a9179210545da879d09ba1b9433a876514e103ae126834d0a32253c53b8a190a6e0a9c2908d9501d501b601d8187021e03dc3e681bb0192093400d82f9062621dc857812f1f3e186403681948193061c01d8a3d019228e449d89f7022f0dec28c8116825f27fc53d854f14e5043e07b8187007600bc00d80d302ee04ba01dc0f7003600bc01d897701a72674052810f077e0d341c888792172461c11e825b0efe1864036c0c7047100ee00d819306560d840ca402f807600bc0ca403b803600ec10b85870b02061c0ad8361048219bc01782b7043203dc0d181a70f9a35f4705819300da05f417681fd03f60f0c122406d80da090c4b2403b895600be15b81870036086407b81a30342034c01781fb07860c240fe8177031a056c1b082410f92096c8108e59214640142cb803a848b33146be82df1bee38442c9803b8b8200ea120c77507064382017c0f7005e05de0878976805f068c012802f034e05dc1c182ed05de1c5c0a441778b0e16040c3866f0b1615e40bb40d38036034c11e421782b60d84870418784d2006a0c1c0af21ad039e23f84f90ab501b667f8d0121c1006e00d90e704d6162c2bc85870b02006c10b80f700da253449d892f1266251474f8877043605fc4a7406d803603dc03689e113de039c12089f080db060c135801b030e095c03689c313ee033c1bc858b0af2161c2c08217147a131c758824484af03dc00d86d704820af41388390848b081c0768248848309ac00d806c830f27ec002848f04b9060e135858b0af2161c2c0801b042e1a340c189fb000a086c12e41838b1615e42c3858102ef085c8a240c981ee28ea00dc97701ee043c064801b032903260bb80c904d603dc36b89ff2226093450083910a46061c43b863f166d006e0bb80c904d603dc36b836d072221dc857801b13de444c4f885231c02061a00dc0f70dae05dc064826b0036060c88989a283070db41c88877215e148c3ce863f2555006e10380f70dae0db41c8887710aa42bc0bb80c904d6068c0d380cb030605f412282490c7e006c3b88bc90dca0bdc0c38a2b058e0b3469a8868830f0e4443b90af179221e485c85190d921ea40f18bb50e52186422f86a10c0a181c4a58463148d006e135921d06da03dc4a78a7b003614640fe81e30c32495a0bbc0f71312043e0c580a48193150413586950d1a063c00e802b021e14f40648f5102e2060c87083030011))) (q (ReplayFast.packedGroup 6 0x740d08a32803b267c00e8256851b03fc4c542579286068638481a0803b095c099801d138e096c92e8a5484b71cbc45d88c521721fb42d58e9f13ca098c4fc401d8a321c24009911523761ee43ef801d10f221fc85c887525ce152430c845f24c609aa00ec63f0a320d3474f89fd08ce0074778839113b618641b580c713ea4b5478f425782b603fc1148a508277122409d811b22b909367a087b3052e297a105c5390ee63ba2099c525026506ee28c876f073a0e6c44a831f1d4904ce0aa839b073a1dbc28c886b11760ea2007c0ff1316254c0078519133e0d94099899904161b4444289a521be25e44c9895f06e224a42338324826703fc4c5800f0a32267c009813312da0d94253892912f21c9407f898b04ae0c044d282e50412264a099c36501fe262c05486df12f225cc960892905fe0b944c9401381fe064a007c0ff13160e641ce800f0dca004a007c0ff13160e641ce800f00270b643f388bd0fb1003e07f898b0a42003c4cf8133134a004c3d989990de225cc3d9899912f203fc4c582a705f20c042fc896c826703fc4c58521073a0e6c3b8824d13323d043df897913260dc44948537062e2252009c0ff131614841ce8399018225648fc8383037625ca007c00f12e603fc4c58521073a0e6412d84b705860abc4bc400f858a1dbc07f898b0a420e741cd82b7051a0af43b780ff131615b4009800f073a15a41cd8175026620842a2889512f223fc45d8317055e1bf485c872b0f01096e07f825b13150a3607f828d13150b1637d897301fe262c12689990a42288c4b68353142225e215ec95902aa2252153c39d0736151415388b906320c5c28542af8a320d3415342ab8a32101c458429f853e145a153c39d0736075418f832111290a7e2428060851b0e641ce85211141096e3f388bd0a8909663e68030849b096418f824c81ff03fc4bc42598ee20e741cc839b0a4e1bb4451423d8c6a440210bd2850c15068e85c882725260a7c40240ff81fe25fc15381a30aaa03fc0ae8291042e068c0c5815d0aae155429780ff072e0e6400485170742122c894843720a618d40208bfd0ba6484400d42178a5e03fc00485170916072e12c91288347446407f80090346085c0fe823d051a1edc0e589c713ae138c12d41cb8a5e03fc004823d051a1f0c2ac815d0522072c74990df04d508f611e82a783462562146c0ff001207f40d18217133e044443c8e9f01460a344e389c1137a138c12d89d70cda1f7c8a280f90e2a3c9a146c0ff0522259a0fece7902ba07f213cc52d088106c613b923c834706c40d187bd06de05d40c6865112be213c13c8876834706c4237852f02ea03fc1cb839908ee06340ad80090a2e0e84242848b225210dc82980c3017a068c02041b18362264a13cc17f134905160bf8144836324a423780ff042e00242f5836f0e4a0e5c1cc84650362056c146887d1136100473c8278851b213c1c8834d133e0a344af41b1854e085c1b78175055621f4189839105fe0d141a689ab1366069c0d889b68557119423780ff042e00242f5852f072e0e6444d87e908021a0433f84e30c3218fc4d88e792202431c1318fec854f05d417342718962453210bc21704e226644ac846f223207143e089a50382267a10bc39d073611bc15382712232062c4a98999130a054c0e287c1134a267c3b88527042d0a9e07f80090543057473c429182ba14bc89f80e5228a05043358bff09920b4a147c7c110c10a3631d926284f32614271899884e313ec4cc425d8b661e2a12bc2571331090e19a832d015508ce86e83010d6d03fe239823309f2090c07f825d13a21b744eb81cf12f20dc41a580ff0f8227341c8887710f242bc413891304e2271a12ec53309f209740f0855a84e30ec47ca89eb021a1e1c789816684bb090c4cf425b86e2093212cce69086d072e21c81cb086d095e1b88985049b0e741cc85270dda0eac489424584ee1a12119c23d0465090e119818b12a609068c786190d763a8a11ec18b12a508e63c18619231d08ce07f895883c30ec48c78ea303971e1c3c4863b094a00d406940ff81fe13e40e581e0843b0d9405541f98762463c0148637234e03220f0c9a5125203fc18387c3132625e40d8d27b02fe21dc1d7895f04c6259a0bdc1e1019605ec419891d252a11cc94140ff81fe14a40fc898481ff267c4bc836f069a03fc903897906de0d340bd80cb125208040d8896681ff267c4d2897914c203fc43b42178a3a142c0a241f98a5a13e40ba848103f226943ba81fd8ffe06320fcc99f12f2457c43b8a6083d71fb453041e1878e07aa0eec4f90f76073a0e2c5310f76156a0e0c3c114c106ee09884b7114e20d41ba41b9819606c63369144834f0e0c055413783a20c341bf813704c1017e02f8188823f174c22c40a99752049413b835d061204841558003174a02a40d3808f023d069e13b83090242353c00841a586ca1b6c091815b0ee6145c1d0808303ee121400b806323a211740d1c3d3002103560ad8e790a7a039489f851707424744242808301aa2ac422e41a182b613c42409111065d066e2378f5c832f47bc0b341878da2127421b848302ef18ac00b41718c0611ec216405581023c12024c04900a905be1b8834d02ca14641c787310e6e12ec5e4414d82b614f43b9851706ca475c90780e50f9e441479f86371d8e) (q (ReplayFast.packedGroup 6 0x18ac8c7449997162f2c5fb834b08963d3222cc52f0ee605742378317a1be18ec18b43a7811600b43e0833f10c20a4413543998f6e007a11fc36510c2437c063863b0ab23de20fccb45011600b4181818b03f2116411f849907822baa11fc02d01162d940fcc46f0a5e056c3b9834109521b720c8c3c9192505361e4866b01f1028627c81f8805b00b45ae40799d8e01e2016c23f032208fc016814d168a0e642918371011618c423890d70a7a10dc02b90991ea218fc32c86550f3a028448f83a723250e6611f802d168a05340458a8f241e48345fc8b8d03b22f3211fc08b029a064c113c631071a056c3b984710a7a0c5a016c14d01162d145478265005a148c1b1820907320c0c43087bf0c62435c18c80af044e146c5be8b7b04022e641d34227847e089c1a585f4844f148c5be822716f500b61b1820906062e340168319174508fe5c5802d1741089e06787dd044e1cc411f4499909e2c02143c851068e0db4103828725c50e9e1a58347170505360a68b5c86cf02d486342bd8a7e0d940ad877302461b6c1d0829f016a0af4853414d829a065219cc371057f146c405414d83262d7c0458499168a05341b2877316ca2c042918349064a0ce458a414d832a064c15f808b04b6053216dc48505b50afe045825b168a2a3c24c82bf16bd0d5e1b2815b0ee60d5a15fcb1516020db4427887f10ea1cbc26e82bf02ad0ce609186db01a90306060819282370c240da827702362e92107c0c506cd06f60ae8309036a09dc1d3811b8672353c0de820f0236004224cc1950606022a24ac6ab0145124e2ba8900891f186421f447f87820e4223bc2ff1215110e1dc84a487330dc41cc42c18eea14fc28b848507420e24160408b81162d8a200c0af0565022e06e8b4501162d9420081c115d510060c582dd15a9022e1a6840123ae2bac1b7839110f204440458ad488031dd4547834d162a0db474f887908ee2bac100850302222b540ad844308022c046dd8b5e88ef062c00a8ad48117056c298877508de19b41cd85170116044c1d544338c9a238c21943b3876610da230c5990d8a23dc217445d81ca451222cc37106de2e8a225c5030649111631288dd0865110e297844182b60eb428b401585163a7a007c00f002910ce007886c885f003c437440b841e023a203c34d019e4782201c3850311100629787750a2e11f42069229091644a21e9c38307871ef490e43bf8b4a085a1d6c0c7052a124489443ab91121214031439d8ab2155482e439b8f762eda19fc4ff039d037606e8b5c82e30ec427e8170859f18d40639062844342e43b792e704423b72127c34d06da0e2c43c876f1b7618841038ecd0443141c11040dd83262a3c0ca8b63168a093c5af80dd241e2c5206ec24f16be0d3428c836d0892186406e8b65176a117c231918f16a1037628c838924ba23ec5b080dd164d093e0ae816316ca14fc12791d71629093e0b18b650eea14641b684491b76186458080c7049e0a5205dc3810d820b3c047833f01750e661b68bf8859f023c16780ba872f031c8cb42bf88da0afc114437988be09021bbc24102ad07ae0f588c4805b00b4344437586c602aa037c53b00dd0d9e86f863b1d2610fa037c7ad0e0201ba1abc29f01a50cde36f835f11da0184069432b86b606d413b8442864b0dc48568dfc8647218445790de86431ed4060410f821e3a7a18fc36d1ad50c66319853d0ee6057486f8471062f3a4c21b431190ee22e4484838f07521cdc36443038c76437c063915705290bde13b830924790bb62a08cea85c3003c295837d068e0e4443b90af0f3a1e6c2e1833b0892043c35c86bf11c10b6e08e90c282c7043c53040ff818e4402007c00f02c603fc0ca42d9890a2ac2164c46d04810b1e1a592bc858b00a43c542138426023a161c37118a237f2116c65304590b061dc83bb016a0a7c03682bda3a646ea157c7290f010a5e1e3846d246d0a363e88030849b14ec126425b8f660302114d0c3076211b42428439022604cc03083cb1f4d003e07f800f13150896236918e830f120410a90c31dae3a8a007c00f12a504ce05e80c30021004e2d385a50719003e0998013001e267c26e829706ca261426f897f02ab0ec436d846d030e0f242fd41338026267c0078297133213844c2403b8c420d5a009c03b001e004c09985190ede056c1ce839b134a25644bc8929069a055427085211332151c45c88c50a161fb418f8e9f0a6e259c88f899282ab08a44c2413389ba117c0aa84e1026626120aac9a513322564494846724ba264a009c175002500ee01d800f130a137c0aa897912fe117c1b883b1086e186422441bba596108c1d98070826712040ad82c080770554494845f0a4604cc2338463132625fc328920f250608544af89670c7e032c103803a82ab148c28c8547118a1fb453089788267148c28c876f073a0e6c4ac81550a1621ac45c89171062151c75984c708be18fc0659138801f003c14682250a320e741cd87710a46225418b81bb12f1007624086df0cc604944148ba8801f003c4a9801d026608964cf8225052e254a112c00f130904ce1578a591466250c52f80ff14a204cc4e3838904b6089452a88fb14110abe12b89a4854f0e2438b926484af056c114424d8f5a1ec432d87d0844b146418086b71161068611287d0803b254c007824d134a) (ReplayFast.packedGroup 6 0x146c4058b0883772cfc0dd8453123e1fb428f81eb84d22c220ddc02d03760cba0dbc51b067903063d980c0819311c4030858d1ea2115c31780c883071efc0db402380460d3428c877b0a82060c5958a931632091474f836d01ba3a6c43c845f08c642e420741838ef615048e18183161a2c7c12280dd03d6148c28c91270a8e137c22f8b1301520904566418383062a1c10f91511189087e2a0877b048a037418591c31532146489384dd1232180c36c8f1d0ecd060e1b691c3069a146474f887710f221fc85790b910ea060c5988bb508be118c11c8b248307112430c833b0d6a470c1a685190ef6150412280dd0a423a6c2a2845f08c6137410f879d179218fc3728182843f08e45ad402380460d3428c8a9316322cec74f837310f242e410f8e9b08be118c207c23916a9087e204826a80474974011834d0a322c3c5448b411d3e2ed443c845f08c642e411c8b34804749742c58023163e258c05282f9081e1b6410f440f86d60d34672421f8c0a148c54285190ef61504893854709ba118c3b38b130dca06ec78880dc814b148c1b5834d0a323e7c80e840f1e6a166443b860d215e2f2435286f90865008e1b5858b014a0be4011833b0f521ad426e821e8b1f1bec788421f9d3e21dc8578bc90dca1d9c34d87648047146454c8e9f0676112443c86b50c32209c428826916163d340118ade814b0dac1a685190ef615047cf901d081e186443b887910fe1ad4857885110ea0294291879d1792449c2a3863f0dca137422f81838c0a1a845538766814b3e7c30c851900462b7c0c18c248047008c3288b0a804714f454c834d0ef615041038471011a435c05780bd043e06a4052802301c2163422b80dd07963a6c2318b5a8b1b14e403090d708ae0f44099458b9642162c595877b0a82163c1d38b0d1d3e21dc85784530b1a02fc06e458f869a407443b90af0b1e10242c6458f88a62cc22c6c5190ef615045988a8715f2114c5dc80dd08c606ec592458ba4ba2caa2c3c43d202a10e22c2c36f0b0714746dd4581a43e21e22bfc6191fd115f611088788adf15bc26ac57d09aa03ea2bec3ed07f20fec71c45799c9621ec1f38e408adf30d4724456d810a0522162c0cb011e429a116c6310f6a08b410482c5064e195c3d585d10d4106fe3b890af10aa21a40df87988ad70eec21c427386be2f6c139456985b23e9a143c8271852059c282828684bb097421b40538c5618dc0294563869a0c9220fc34d05f6088420f438387064b3a23ac3011215067e1808474833b06740cf88688a173ad41a383010a1502ae1af80aa8a17142c48f456180aa116a2aecb0f0df62c522a9cb1b0dda2c52287cadb0dda2b5224ac18b15bd11a628e880a819b0db417d826f019a1442217c6190cc50d864608b2a855f1bbc24a40fba0ae41f41fa8e4a801f03ec00742478d7a0c04781419982b60d840cc42118f763cea0dfc6e5048d021e185827702ba10bc2348211037e1b2c04342758ee20dec63e88730de61bdc13a42ad808e1d8a001c35b02ba0e0418582771ace0164156922d037e000c02382ae89ef1b6440f44ef86124a2a188c277062110be0ae8469061606d48fe440b86b62e92188d0b9104e496a109c213174909d613a842e855f102c473412184ee0c24090808f205902ee14480bb02fa038406d806100722ad20b7c6ed18f905961a683710a4605940b7831110f242bc85c82af179110c628c8dba812710c4049414386e2213a085c143021601b208dc361023506f61ad81bc82ab13f40aa418789de061a152c57d09ed000e15280028583057416041f98a1e07e21d0c7770741102605f802c85a310247bb40ad86fe02b20ebc35903ad0a861a482d083cb0d540f2411982320a842eb81b28a970db41b88aae83ab14641a681d48a9323143f6851f86da213a20ac2ff082a42ac288c3491215142e3f6890a829b14640a640c18182065227bc573019113a6786908e89cb1de473c42a1878e220c1e3853502323e9c272413d8eea0a8204ec48109d204f404e44e980a23faa09ec07700f6216a085c13d0215139e2368499231d13967cc866e89b74a0c00444d587fe0fcc71a44d38846014421544d184be018a267c36b06da2aa2266c5dd0ba210aa265c48109a202148bb44c986d62c3a154c4670551131e32d8296898b12042788f9a88770eec062843a89871efc430445588e211520ddc4f708e214d41e3860303760a5a260c34d06962a7a25fc0610065097e0af825e8977121c24c433388aa449405a40bf86661baa019c033017e0042106c347063d06663ba820d033112de1b78c808947128c14a44aba3761a3488a44a382b6031c14d449f899a080a122c30b0489126631c862d002d00ce0198010853742ec21c400380060a6a22ecf4b063626a4826445986e20dec5ee43a796820bec5984333818e056c199405f870a017a1ccc48709a90cce73c9197001100ce019912c83f3144c1998008829b0d345da40a18a462d92016c08b005a02840a0c8010f8618c444f878b08fa3fb429790d7256e01e2050cb5f03f20634016846f0a5e022c1cc845d01ca0a440a68665014205021cccb45151e022c01681f907320e9c5b2837108b22c04427887710f242bc42a88270932127c7a685031bfa2c5224fc46f0a5e2df4015929b01962e1c0a09145070217640c4866f17fe))))) (q (q (q (ReplayFast.packedGroup 6 0x110a0c7c3d70762063c28b82d91b6d063e16f80491b61061e14180230a8238aa0bcc183005905a628c851b15b904f68c38ae082771dd429d8516801f003c0bc412d8082435a08dc18f02c9045e0579196814f029c00840fd876a10e2034c6450259003e034800f02d103260ad81648047439c00ec023003a2c42011c023003a2c8a060d10f1fc202bc2474023804615040ca91870279008e011801d018215045688a8b169e089c5a482730c320aa2060cad115162d345a78519022e2d240648b4b0182046c04540c1817e0302064cb4d0a32032404580fd09be44dc5a140fd86f603f2064c6b30276023406440fd979e18fc046815d226e002429e829f2555032629c80c8806f11c406e8454805f114c5994023803a008c0c1802f030600dc07e802d224222ec41381871f222aea0c3c6df21be2f0207ec183006e146c04591211176209c85c80fd16f22c2c1ac910f25261e043c180af021a1ad430c8e8681fb2de47c885ab158900de07e835f0dbe437c01680370a42061a07ec08b09be2de45ad846d037500be07e837b0a3600bc1af86df21be00b401b8bcf0c8a2efa01bc4df05c6055457f402f86f6148c3b8851b02a6022c0db8bcf18fa151432386490c8a1bb437986fb117642e40178359006e1e044088460805f2f5c644802f18a906de045851b09be06dc286844712320de454b41b796e20b245aa40fd86f6148c28d80fd030e2f3c7c78645156d061e29e815d0ee6145c24284dd066e117c2368f83123103f61bd85230a36022c0c38bcf01fa3e3c3228ac2830f022c26f818712320b2454b41878a46146c2868f8316e20de45aa418382ba059673c8009007f11b40c381de804700fc00e816f036e2d3c1bd87710ce2146c0a9808b169a0d640119121179e31f401b88bb0c8e19243798164804711c426f80230c6a11c429e815d01ba090421d81831ea106de01f808b036e2de41aa84710a3606ec89088bb104e42e461491750f0506ee26f824116b503f61bd8771040e0d5428d815322422f3c63e8037117222ec46286470df6188c4348827102209d407e8168836f00fc045852108e2146c5a681b706ee3e3c63e86ed157106de29e815d08e203747a8803f0116148436c81b709ba3e3c54541b78a7a057412088ed0307002414f416f8a7a05742388e7901ba136a0b2d0b910221e042cc8444823713840b740dd8cb20e84038804101a30ee421b40b38a921fea054c2f90a2100be36c80028047090457f401d81522c340548a850152008c059801d08122c6c270877301a200bc3758b1905ca0bfc06e40d18a8218ec18c8272803b04f457b86eb16362c7c1b8884f10ee42bc489801d005902ce05480d10166461c37540dd82362c3a059c13d01ba10240599187036d02ce270835b224222e445d88c5215e1fb405980a318062f9c0da831081bb05940c181b701ba2c7a0b2cbad0a32059206ec3710692037428c8b1c836f2dfc0dd8b808307146c0b28339163d05965d68165175d03460118b1b015303440548a8681a3008c05481bd03060c0c01180a9037a03440c1cb2d06da060c204852109c206dc56741bd81522a1c054836d004606f420481d503ca076446287ed1d3e2cba0f2cc3108923a6c30c845f24c50756290836d03aa13840db8699170907561b68c3108923a6c30c845f08c6463c60c41bd804602a45968bb1074621fc43a81bd03b200b40ea826a83b3148427083a9165d075626382ba837b2cbc59881bb8a3205920c1cacf03b22be2087c773041d02a608780a90dd6198c11a8ba8807f0d7c01f923e821f02a437580d1844e09aa054c6eb004602a41b6810f081202fc29080d1152a2a5c28c816503aa2a6417f81bd1511043e054844d0dd6008c1b68a95152e146406ec5410722030443f80dd10ea31fa054c0230dd6461c087836d0182150406e8521015214641a685371d4a157c270802f16ed04f6017826a81530d740ae854101522ea45bc8389005e09343e8857b238e1364327829d0169043e8c38541018203741b680a9021e14641a68e9f1d361ea443c845f02ae42e411c410f96ea2c2420a8b3e818304ec046806104d611c491586870b19021e382824a8047008c0ae8087021e2c343cb8a8508ce150457b80c1163e148c1b88f83109e2b3443b90af03de288c2ae8bc8821f021c087813d0f2e2a1a09ec10f010e2604043810f06c6008c3cb8b3103d20aa2087c08700461504060810f15322a0c29182c2821f043c0c18b30821f10bc1548b0b040e0acc0f280af17522b7a043c0230a82021c5428a87152e0db428c8dbb23162a0a043c02308ce043c58e8b0d02c62c7c09e8af70812021c2648e9a827b058c58f85191b7602e401d836b0a420be458782a70059043e233836d021e2cbc28c8dbb1d36102457c410f821e10241b684671d3614840dd831f069604f20ddc51b027b461c56e410f86da043c0dd84670a8204f406e8e9b1612147c43f88750e5e3da436c82c122fd04f61b6810f027a06ee5bc84311615043e291810f064a0d24584418388ce148c82083250c320d1442040238046060c5958b1916e21b4c1af8a930f2e1e445828619040e0acc0f280af17522b620c1c1bb043e060c543421f843e2c341b684c3110a2be415f8ace843f150492981948377057454b8b2f163a0db492e8b79037602a436c8add0006) (ReplayFast.packedGroup 6 0x427c24e404786ca017c0508b7308ce055c0118b310f962ddc420862b0c321b6c09182ed15ea011c07581ed02aa2d6a075c01d117e1fa433e863f01d604da096c263161504761a38af88143017c54c8a8b06e2047454b8519025a10245418dbb01422a4a096c11d152e146402f8a9915160dc400e812d150636ec1338a92825b2a2c02f8a9905c6057c544811d152e04b405d8a80825b017c54c82e3124a007411d82e0823b00741768a81017b14f40d240a1803a197c0ad8a8f0a6a48ac071812c803b00740b490e70a7a02840ae81a1017a04740eb401da1ce05a4050801d02ba017c58f8165162200b414f82a706e2221405d8b1d15ee14640f187a91772186426f845f231e2c4a0b4c199017a0284873801d0342075c0b88b19162205a40dd41d795ee2b3419c8b108377148c1b88284834302845424199817a028458c80a121ce2a14233801d16220dc41a3814d07222c7443f8773046a21d4082846d03da2c4a05ec0a10179030e21b82250776030a096c45508e2136c12f83cf0a2e04cc243812c81430284375417180be1504191411d88e218d406e822508764aac061c009043d0286873815d03d2047405081990a321434873801d06a60dec29182ab01860e8c106887710f2078c22f8463215e42e430c879d047210dc31f800916aa0eec10f92aa818714f40ae8b49169611c406e81712556002410f80c30ad50666873815d03d2439c08e80a10a4600740cc8347064a210c1d1887f10ea07b40d0822716ea05c45ac41a185522dc45aa836502a906665a68227046a2d24236854f1686066448e411da1ce057454581e921ce0284291801d023a0d4c1928a930ef60a0c25383110f5205c448c411da1ce04741138a96823b028429190e7003a2a2c15d8a928143017c5a7805f21ce00740d0811d15be14641b6827104e62ddc0eb8b65014244842a3845f0375075e873801d06a60a0c02f848103ae13c443c8f9b074e0e3a0d0c11d00be2de456f851b169e0db40d08b0b10162a620d0d0e700be150443090df063222ba08ed0e7003a057408e835302ae0db428c805f15320e8c43f81e310ea18640b28225005a0b645ad411da1ce017c5bc8a990ee600740ab8235020a0d1c23683a3023a2d6a0ccc87503d9055e02f8b4e823b33740f641058ffe00b205ecb1f00bf017c87391d70039017e37590e700be4974873853f02b61dd405e80bf9dd200b205ed0e7023a02fc05e805f04b60d1c290810502ae061e8eb8b1882af148428c8e9f06da068443c8e9b09be42e422f840e820b439c08e80bf020a02f428c834708ce02e418f91d715ed041605e811d21ce017c12d80bf0a3215045418a93007636ec17d836d1512448c54240bd82b607a4873805f04b614840f3810521ce047405f805f04b62dc45848467068e0e8c18f887d0a0a141c40687e90582033405e8b3e823b439c027805e820b017c873825b152d03563dc830a817f095c873805f24ba2d2402f90e7005a1484545804f017e01fe05c8afc809f0b048eb853f02b60e840908389018e02ec144843f00fe12fc03686390c5a1264042804f016a061a05fc05f04b62d3205ec4670a820a7431f867d0c3210fc06180bc80bf017c37540bd815e02f416280f280bf017c15e90e681670c0c135405f81661bac10783530a320a0c05f84090622148415590e70a7e0a245a58541052a04740ab8b1b01aa0664082805e82af0db429b8ea516de0b3c0ab420f8166083c58e8b75169a0c0454b840909c20b941328b70841f02cc5a68b7506da320443f8875068e2a5c20481ed041e2d641cb8168816702cc873832f160e0cc48eb8b1a86632d2c28c836d1b76078c5b78619089d0cbe05986eb0556067e064802c8167067c05981e7a3ae2c72059cb09033e1bac0ad81e9169a2dd41808a97062621fc43a8775016607b422f846716b22dc4089821f0435067e5798b75169a0d1c0cf80cb096e21dc8598a970a82079c58e8bb704361f420edc23703b506461d0846d0322139a18ac0af1ccd0c465438a9705562a52185c4710cb6207488492b10e020102171c023150d0ab618682ac8143148405041e5a41e064a0b8c60308f605c41d884fd05b6108c03d81331d4501e60f2807885bf2ff490842d98a42118c26f854285872cac0b18b2e857f058c59d42bb868e0c92154cb1b064a2dba153cb1516222c7c0af8b0e853f2c545888b1f10862c6a14ec53f09b20e0c3e8427588b22fac1b98c3684e70d4445d88c71189083e1b6820e833f14941b7819e84e332048668eda81bb11c406e42358a7a08d210fc53d043d093626e84d484970d1c23a410b8702042a120c53b066508d60918356843f057414f40f78b4203da107c52109c20cc2105c877075d08261b2820883df04cc8cb41e982ca00b20f2c4712431077e44482a51f4d0766138866883ab128425284850776017a0decf7b20fe12bc83641a18046053c18a415f88a642ac178412182be121409d410984ee40b206ac53f03424452011c5410046064a046c2150a6a1342011c1210506008c2a081951ed244dc0468109001203520dbc15d0415063e1f29070830f4a142f1402f805e2d3a090c2830046099c09041819ee612cc83341218506008c0728283004644fc0c38283004605e437584a723a204842a08181024a02340ae8283031e140400480d50dc2)) (q (ReplayFast.packedGroup 6 0x28e0148b1280f313d4139400f872221dc3b78153033a14741198879104e42cc007825a805300a42378162805300a41b7807904122a34051846915a5028e10480a302c607dc10881da841307dc1c3802902ea058c10e8209157d08760fb838702c6089c10e8b58844f058c0fb807900520dbc1a48ad30cda451440580cb0a0642da104c21d0319028e0b182090053008c5ad8ae90052058a03ccaff03ee01e456981630a620024220407980f22ba40b181f706de028c01689b910ee42cc0dc91988147058c1c3837502c608445ab8237166a028c43c81a316b101e6131807883ef008c5ad407982c6008c5e38029976e44fc072866d0fbe15647354023844e2ba40fb8a8d004601e41b881630a3a202c0148015175500a6113807900462a341b8851d10162e3c014920f1785089e03c82ba83ef0aac569407980f2008e0118b5880f307dc569918702c607dc569818b069a01e45468029182e2e5c132852b04022f620fbc26903ee2cd41138b5700f200a41b881e51655089e0b182238516028a0fbc26900f200a459581a986120caa03cc079068e2a340148b5515d209942958201162501e60118b5902c614cc014837103162b4c1238b5505aa2d5a011c0790696008c56940798352058c0118ad303ee2d5c111880108fa18c47f687c324ea14bc03c42238052058c55e8b9d0a560abc1008b3517de05fc43b92c305ee2caa0fbc029050a2d52011c02902c6008c5aa41a982c6062c0b1815d0a6611bc05f829115a61dcc0148e7901e218643188abd17de2f0c05882b281e311bc114843d044e451205fc773062d02265698b8907220afc43c402986e2058c11f8ad306960aa4163887710f221f4857882710a2203415e82c30a5e11bc05f8aa3171e3d34058850302ce0c943ce810d172a18fc22d80f903ee032c11480f10c32022411181a9005200b478a805508a6244c1018881166900a675d83cf005102fe0b1846f0a5e00240ae80bf06e2058c4898b570f820ae2162c53302ba3ba2161c8270696058c0888abf173e2f141488f4d08962fc215ecad3058e21e40b182bd057f04445ac42bd86e22b4c1638877215e058c1478b57122600b47e8816485530d2c1b8847f02c508fe0b182a9047e0af415dc2bb15fd0af61558163047e2e3c1b8884f10ee42bc0b180090a5e06945ca926b02090aee1b882a702c50aa65ac8a6110ee058c15482ab8316058a154c17f15d10a9e1e0884e854b090c298877509520d040c6429da2322edc237829c853f103423e84130f7a0a7629880090cb6479c21c80251d210a26627819a850f13ec25242858c6234fa139c7bb223108261b7834d005a14a454690b7005e0e440658b1310ee14bc237817f08b619b45ad41b58d6a04340da41e58a3a0d2c1c884b510f21ad4413880f0eb9022e0c1808a807700140eb81bb068e06dc81b817b041222140d0816905e221dc01d81e503c5063e0a9834701620a1a0aac273050a063c1448e42829b15d43994137826e05541bd814c826f0dc41b6813682ef18dc0bb428d86da081c2be851085130a141f18e4e850b09cc0c783f907c239120c7c3fd07f6063a037c7bb00dd09ce2bc887b07fe0fa4834427184e2117418d839e84e3117413883f107b23912138ce3907ca41420dac775036a1c7c205400f8a52003a137c7bb09b1097e27f84790239096e1b792072331096617f86ef0e0d04b627984730259095e0cc917902f509360028156846b11bc297819b054a116a114c46f256e4402113cbfd2182066a107c57110a5083602a8dce817702ec0ca41ed8ee60d7c5d286130cc5007600e8258835f00740d74031803a00c20f4c01d15d9079e00e8b0283c7007458b41d9803a11aa0ebc01d168d06ee00e8b28836f007459c41a1803a2db20ccc01d16cd05ee00e8ad682e300745b54169803a2da20b1c01d16a5055e00e8a9082ab00745f4414d803a318209bc01d1801024e04992ba825b14ac0bd412389f21292047c0d9011d04763e0855a81f71ddc3bc801681d701ec1ea40b98762463c3c3849c8127139404940a5814a13a4786903b0e624282052c6b511963c348488737207902862b7824d014203ec1f8905a81430ff45d3407f803a0a3202fc52f0a2d011e1b88912800b0074002403b85fa1422017c5290401008e3e1889e803b1bac05c80470076007411d80eb005e04b402f815f05f610240118b71131e029202fc2bf167d00be023803b0a46028403f80eb16920284204803b0a46017c233811d0a32151c45c90af005d04760238b4c81d7011c01d80a102460dc408e802316e20534224845f08c618648c78b548047008c01d837101d621fc43a8877215e42cc02380a102b6058c39784dd02ca00b40ec81ed15e62d641148e6d232d04b601182c28247028401d8523008e047403fcb4d00fe2d2208ec5410176064a075c84f023a0e4205cc2670039011e87380bd003900ee00e805f05da2bd401d920f16e500ee0ab805f008e2de428c82ed15ea008c00e80b90812022c585803b13d20e9a05cc0a100be011c5bc801d0a4202e4096404780be0bb457a822700be0bb457a8047036e00b2023c0a100be2dcc233801d04c62c2c0ab802316620d3c1b2877305da2bd41c2815b0a421f2c5bb86d1008e2d041d3836b05e209bc172828510ee137426f85050a0e2d6c43483b1040a) (q (ReplayFast.packedGroup 6 0x1645bc81a1026211e454c807915ea14cc1c08189031604fc09c8adf22f22c2c01980c501f901660d0813101a60be403c8af50a6605745a7877304be2ddc17f830116822cc41c08f1f04ee0d7c6a78189027201640b3810f0065016613b80ad03a2084c02c809b22a642f20b3c07915ea2d3c0698131034214cc12f8b7705fe2d041c0877306022cc413b815d06be0d0c23c80ed03da08d4123413180f22bd40d081e51e3e062c56f80ed16e6034c54c8b4f02ce2cc41808b7704022de48bc8f9702622c2a100c28f052208d4078416780f22bd40d0853302ce079478f818901a60be413b828883cb01e457a81a103162b7c5a78a9901da2dcc0698b41074e0dac17f8b77012e2de48bc81e51615059e03c8af502ba05945a780ed01a601e457a8381074e2d0417f8b77012e2de41c283690342062c11a8adf03ca03c2076c1a100f22bd429982d501da034c0d082f900f22bd42998b4f16ee0bfc1808b4116620e0478f827705120622076c0d304e22de40d0847d153201e457a82691616062c56f851d22fa243c5a78b79069a08e2069c1a100f22bd40c58adf01a62dcc5a7834b153201e457a81a10282483c5bc8b1f06da0e2c43c882722fa443c58580af0479034e06981a100f22bd40768307052103b6338807915ea0684069853302ba03b42ad845b08ae08d421b85730bb203ec74840ed88de0682069c1a100f22bd40768b0b0ab2059c5bc836301a5059e5a781a100f22bd40c582f515bd04c643c81239d3e098c58f40ed953201e457a8b4f034203b43e18b790316477c56f40ed834215645b98b4f15320d2403c8af50342062c1898adf10f221f40589179104e1fa40b38b79021a1f045bb80c701ae0874076867e818f0ec40918787086d01e60ba818d00f22de40988303161501e65a78131161606841a689cb10f214bc0888adf02b60a540639129072e01e2098cb4f04da2de41008b730c4204c458f8407153104c65a7826d16f208045b9858515be056c0b28b650a52068429783a108de18841a48219153242dc1d7827b019621e443e812b0262116c85c87e9168218fc2c380830efe19f41bf81d107721ad410e84ef1cda048a100c267163e2d3c1368b790342080456f828b0a3d08060ad816516ca14a45a78267163e0d241008a9882132d3c17c830105fe2cc40848b4084e32d3c1428a6d16ee0c04598426d834214bc1368b1f02ea0b9c0d28ade84db1dcc5a783491532080401785031056041456f41bd88de4a0c27982a31ff644620c0c1bd030212c42568f6284cb394472981cd1c8d06be33c81ae80e7173403942519dee15320ecc89d03b1065e1a58196848f193c21e42458f6e218211fc619219d08ee06b907c83b30f5c0ec423787ae3c6200ac3f5002908b61fb8014844f0fcc00a421d88ca0052108c3f1002908261f7801483ef0fec00a41f389c600520efc3eb0029076e1f48014839b0f9c00a41c787ca00520dfc3e3002906761f0801483230f7c00a412987ba0052092c3db0029046e1ec801482030ffc00a40f787fa0052074c3f90029035e2f58014816f14ec0c840ab988609d204fc0ab0499025e05b824c80f31244169406b86f606fa02dc36b083d013607d809680930fb400a404380f2046a010c2850f6600c200cc88f1d3d002e018815680071c0c1cc400180020064042810109fe11cc216805b0022000c24d800b0ecd006627f80e3033a15643b5400b80320084898818b03bd000e00084ff024a1fbc27b818d0ab215440ae842d099a000a000c10109fe013403b801102c2076c3e280e902520c3c36c87ef03be14cc174855902fa000474785890e1a000e1db80fb2175000603b830f0fde077c0ba86d9050604040268011013e0f5c39282b7048a000c17581f304d647f4021823b04c201240fb83b700023bb4807806b108e071a000c049039a3b2480890070016035c00082510ace03da0fbc7050105077e08081470e2240aa074c10101d20c340ef40e9820203a40efc18b250d03a607487110316233a074c18b09fe1d9c03b8101009a00440b0902b0a5a120407486d5079a03ec28b41db80ee040427f81db0316051c815830d04d9076e0268129061e13da0cec49b0851063e2e9817989720f52039c073078905ae36691a681430284216801482c7077c04188888037006c00a411f902a047c30540418c5e010407d92e482ab06dc17d81ba81c710ac0aa8014817b109c1388014816702cc05e81e28167035411d80b281ab075c12681bb06420a140d081690147210c0bc40898a3a0d6441390b902d615fc7f0401f8f6e446400f82a48053122c21b4015802a2d0a011c46f0a5e19b43ef80f908b6038c89a401580462d6c0b180a306da00a40448163031600a40518015151a2d6457484070c321884237926315fd00a60b187b710c20054014867104d500560b1801503ee2d543de818b0539005605181f702c6005420c81f702c60a7c00ac0d515a6058c00a8c6a81ab2b4c0fb80d516ae058c3db8861041200b40ce836d03b62af45e1818f106221e43d19143173a0c041c480ab165506760fb8029033a058a104c16303ee00a4104819d833a2fba104c0d516ae058c0fb87b70aca2cd417f802921962b4c1a5838b10f2076c55e818f82c607dc3db88611786063c1b041db82c607dc0cec47d045903560fb80d516a9) (ReplayFast.packedGroup 6 0x21e2032c0650236071c71f40659c8e0844829405986960d24565403981c61564132803903b6077c84940279c9a06448374005804e1e4c027853f0712475c02c800f0786196c10d84ab08e2075c0b4818303c6115407085dd06da055c1ea8005037608fc8c740598f26013c338805900fe055a02cd1d70ce211bc16081ca804f2d343c9804f16ea2a5c0b8838902ba0f0c8eb800f163a009c1128619016e465c2008b08804f05c40c58add069605743ba80d7043a017c8eb8b1d074621f43f4867f0c7e46ec8a280f901c244d200cc793009e2b9c5788a81004e003c03280d7043a016431f867f11e21fb400c8af303d209145708793009e2bc4427831306d20c0404f8ae4803319fc47887ed11d642e44288ae700322b84459811515922b945d480af063a213a00ccae70032098c571405980b2032c8a281e880cb016406581e903360f2c0c684f900b70b6c0f74059804e07a402c805b00ca2bcc573834d15c6063474f815b10f202dc4288225232e0c545704065848a09aa02dc05903d219b423c8775031a3f4c08983ab00bd01660138793009e003c0f4853115e200b43ba81f301ae01643368a81004e003c10e8793009e2bc406b81e908de008c8a280f9041a04ea02cca81043a07a4571846f00b218fc8a280f9218e020402a91291f863a4483e405995ce19fc47488f110aa1fb40ac402783d2104c3de840d00b2086a007c00f004e2dc45a481990152003c0138b71169206640c58078804f0664237852f004e2c1402d815d017d016e02d818c804f066401387c116de1dcc5a4800f06e2213c43b90af02fe244c57782c516bd016e0cc8b49001e0dc4181818b160a0a9c5774027811e009c02d8f3e804f0664047852f08de44640138773220a10dc1968e90804f2b64047806510c22c140cc8b490c32009c0378b19056602c454940278c6e18ac297819b228a02441968026811f023c0078b7103322d240c580a983822bba047c00f16e206645a4807985ba2b62032c199223211bc032827f086d01964308b050ee6066488c800f0ee211bc2978b490c5618dc02d8f3f0f1a072456c832d1656054c032845b01f201bc04084b916322d7c066884316762dbc19f818f0559019602d8f3f15b2054c0e48b2b0f1a0cb419383290c5621845828b49001e0dc43c987710c7e0194065806f16324a6406690fd1676215c177887d015101be072818c80cb18dc3b9800f0f260664237852f012a08d202dc77303323f4c02f8199091a4462007c1990066007c00740538f6e11bc8a4805304ba0192007cb711692003c02d8aee801f2dc45a48775069a0664549800f15b2272c43b90b3020a1e8c12d81b91631003e5a4836f0f26013c5b7834d0332272c43c800f034600b202dc793009e2dbc0cc818b15b208cc5958a93069a016c59d806f10f20e8c0c3406f8a3a209c85c917d252649540da8b0480b71e4c0278b6f0332062c1118ad880b3016427c829d00b601bc09d405b853a241c6a1846f0f26013c29883350486009422883bf00b6405405e4059a202479c02c826a80df1e4c0278079120e01bc353818d08a2145423785310eea13e47488029003e0eb46a18293017901be28a846f120e14c43ba84f91d2200a46a18439218e11443d3806e80f314c43ba815d0a2e136488a84510d5e14c423780e1048213e41c49211058200a4037c3bf0179016e88c84f908de14bc004806e80b303fc0c6404f8066013c02c839b0a621dd402d846f00df128c0c6405b85ae09aa02cc193009f00cc010c02100872604131804302e2078c0eb8e9f10f2209c85c804f058203040bd40438a7e1eec23782b88073391c83790750aaa04048394021804200e40f34021804200e61c4826f03ba010c0c5806f08de03c489286010b5e2ff416f90c10179008692e8157004205c412681bb033218840eb80390cda078c74f828d06da160201cc1570062075c01081710332188412b824d037614fc1c48745070646ec0db81550dca1cec02d824f05620b2c10281e30256070c13080d901be00e40ea4033806602b40d0805916f21f0418684fb010e485436887650e1e05da02cc07915ea068424a8a9900b22dcc8bc8b0b011e043443c408f82462d3a02cc033034201e457a853305a900ce0568033153201e457a8b4f03422ddc02c8b79018e2c2c0698b3103160c2456f851d0e2620ac0d686b5163e0424093808e81a72ddc02c8b7900f22bd40d08b4f04661252063cb7700b22de4056807915ea2d3c0d0818b15be08cc0d48b3080b300cc03c8af500b2039458f4059969e2a64063807915ea06840c58adf069600cc06583a310fa203402c80f2818f031c22f807915ea068418384f903c1031e54c81a1043a05045b940ad806601e457a80e5168200cc0658a99169e2c7c05680c716e608740698adf069603b458580fd10f221f440680f3021a01645bc410d8222068207ecb4f03423a7c23b8b79051e2dda076c15301620e4c07985050fd60a82069c07915ea062c0d040c780f22bd40d08495018e2de43b78b1f168200cc0658a99169e054c1348b0b22fa0e5415040c782820682056cb1f00f22bd45a781a1015a2de41a6818b07460a2c56f40ad834211e45a7836b00f22bd4299825f16ee062c17f8adf00b2065c08680c7060d016654c81a1015e02c4880863b161500ce0f280ed16e6)))) (q (q (ReplayFast.packedGroup 6 0x11200bc139013204e400b85e50356008472682091c7e33042f2802903550086004822d01ee41646ec802080530024010c115011e3a4200bc0211982394c09c8009002e00a472340178042394c09c8115002e00c40e2803a806317542e985d11c5a391c0e182cd096601ca010c1390012005c01e8dd9210a008424b8f31005241bc018908d0092175489d9018809304540e288b6806300246ec802920de04540e28064805304542e98029011e05e422d4021827204540108125011e3764018403d827200f40248021022a023c09282111b5e00c62e984370d0600c42b04049838e04e400485a90092371c08a80f900be066c241807080930454092869300123f4c0da4029822a023c0928683005100f610881291bea04e400481ac802f005c06a8f7c802f005c7b08d371a7200f40248f71033a06b47bf40498092174c00b8f61007a34e469b90771c3e07dc7bf8115011e22dc22f86930051012601e80171ec23e0407b81bf1c3e3ddc7b8403d802e3d840338138802f005c04483a508be34dc024821103323dfc70f85d3022a012c0d4803a802f02241d2845f1a6e34e40778e1f007a04e42088f71035e3e1c2e78109086e017c2d287f7002e01343568f8b1f1217242cf8f17234a3fd20d7c0890b8a3c5c448910303ea3fdc7a740ef8112108409c408988be057c0de4067883a387c2028f7100ce105c7be841b1f0202240778e63086a06bc7c24089880a107420d84171c3e3dc40338f810b7e02247be41cb833603e207fc1ff01fd060e04c80ff015a06ec0d540ff8236026408d80c701fe031c0c1411b823601fa0e4cd4300a207020e2c3bd021211547e980dc80e701cc45540ed81da063a0c4c11502ed0056212801482cf044448b414d80ca066c8de41258ba600ea080c08501c503fe0929072813b048c04e402582ce043408080ff01e6196c0e28189004a05342bd809101f103b6076818c81e703cc0d1c1150271068609290730346414a092c125034100de08480368343068482e414d829a06248e341c5820220720e1d07b211a071c72d411d822a0472094ce3f01ee417a025c07b2182012c09f411b823604a20e0d211011506f67be82091f0104a6056812883770144022419983323dc20dcc127021a03320c3ca8900662a5c2c78a8a823702b40dc811b041241d2094c187025242120a5c56d029609f462741ab837a06ac0dd81c71ca506f6842906f03be39320ddc1bf035506e60c39053037e417a094c12920dd00a60148516836f035421b41b581aa10dc0d6c48b00bd06ae83a80f71c8d06a601884368337173c01d41999ec2046c7be4179810205e204ec127013901fe0cc807e808b350c0514015802a011400a819b1c6e046c72141a78dda00ca0cdc015038e08448274199833603a40cc419b8336067402490508337066c82b4183830604940d1c22720e9049609481252125060e82981830343073482f419b824a41a20ccc07f039a089c826419782c2145a0cacaa5153e2b1c5a6834b1396054443b407f80fe415482781bf20b501fe03f9067025241f203fc11b041241c2009c07f002501e603c8012832709440094191850e004a01cc0390025014e02980128047008c009401f803e004a078c0f1002500060008012831f0ad4009405f80be004a096c12d0025062e11a8012823b0474009418987a6004a0a2c1450025061e3fc801283070e7400941118222004a0bfc1a7002505ee148801282ef0714009417184f2004a07cc0f90025039e073801282d30a8c0094167881a004a0afc30700250566182801282af06ac0094155839e004a0a8c17f0025050636e8012827f45140094139a232004a09bd101002504c67a180128257446c00941278a5a004a091c4ed0025045627d8012821f13e4009410d89e6004a084c52f002504163e1801282031ef400940ff8a62004a07ec7b7002503ce3e2801281db14cc00940df8316004a06cc47900250356237801281a71f0400940cd8ab6004a063c559002503062f084bb1e2902f6009852f0772025205dc6ed0151001e7bd8f2f000e4222025c0131a86012c1689128816f004c2378637076502ce31e80b18b4a16b43b340ad8aae004a051c19b002502662aa8012811744a400940418026038c22f80388077002c30540318a6a0102009c15719d607a40188013007600140d081b703ae09340dd815f011500c601880990f9a1f443c9804e813302b40c9405b88da4b1427e809900b502260ec823680ff062c27983c7042a0384072817d037a01e404491010452015c25f407989121532022c1f7033a01247194007808a001a032c00b21dd009e01380651b9e0404655406583ee03a4659402780f232ba010c065004d0076005821680270074009819502ae0084059807e8043008400ec03303ae093400e8169014606ea00ec01d241e0074142817103c6007414280bb03ae09340a78137072221e443b90af098a00b40d081bb03ce149c3ce853d08e2081c31f8f5104421864061401d82ae0074056c0b3032902a62938371215a37fa009c00501aa0652005c151002617fc237800a8027004c2ac8150802717fc3008012804f009c82c409f81ea3b3a00ac01520aa38d40ed904c802b027c00a819120cd027e72081251c91023e25e920480271f440098194811311bc21b40799b9603dc6ee406f8112) (q (ReplayFast.packedGroup 6 0x532043c00d0249020e0848560810300340cd4001843a0002001c109000501d6006818a805f00bc0004073801a029a037c109094501ae084829a80d304240d240678212025202dc1090121013693d8000808f43e4000403f819e000201ac10908b500ae006826a805300343e4400f801a003a013c00d001e2b9c5a58027009e000493d8b10804f06340138029005a49f4599818d1696009c01482630212003408a813901aa04c4043802b0dca1cec3ee80cb08b602ac041921b07720642015c37f061a24fc91e805b029603d413e8063014500a601480090ffd009e0278b4a804b00340a6909280430264842401d801a0a4c80a807080030034084800101aa06240348121004208940db813701a20b041dd802502c20cd4008801d1f9e009a010c10900d2000406a8021006a00ac065845b016a3f4c1d040358ae23e8c1dc85a5090202840758070805700340848021000203540c48069027200ac22d811f016a0e846798cf501d233ba015c109001a0084000812101aa0624034803501160eec031802b066a3f0c00e8075004d00ae084800d0002048404583bb00c60b04010806901aa05043ba8a8b027639e41d090bb151e022404083d50056083c26782950982096c1c88aa500de2a6a01ac1091fa604ec1d08025016a46ec070913501f1009608480d502760e8401183668043042401091970002048403480d502823f4c1d080b501f20f2c0998005031900860849197015e0ec430c8001024201a409c80d503121dd45458fa30c7216b42d28515150600d425280a10566116c0b68fe70f4219b43d28615053202945554001801a01a409c8021000218dc01f87c8804300340348139044a002401287c91fa604240db8021044a035473c80bf01e10086084815b1d260e32000c04700023f4c00480471cf20082023c00d00d204e43e48773008e3f4c02f4047801a042403481390f9218ec3c387890ee6035428a848302c600d41dd90bb086a087c2754035811600d4252403b801a04e406a9197016e08941d8803b009a1e1c0b584a5006a058a01fc02500030ec4112806901aa3f4c023860908460f2400085131f4603ea000c00d021201cc04d8609007e089406a8517043e062c04a80ad0daa15a48bd830d0001011e02d818c804b00240fe802180662a3c01080690272034c5458047004a098c54580690272034c2608a8f01e2019c37280a880cf0034084813901a6083c249800701aa019c05980830fee3c9c22d40478212002406a84a3008d0086034813901a62a2c0bd8021030d005e084818f002d011e5458047150101a6087804b8212002406a805300363f4c748401b801a045409281230096006a029c00d022a072c0c1404782a2082c541403782ce49aa015d0c1226a47da012c00d152600943228a9d1542051455640258a96149c3ce891f0fda29840ca4021801a055c01090d115262a5c5428033069a3a7c19288790a56044454080df14fd00860128021150a2a0c0358a95006e18640158663150d00ae0068a93049621dc42a80530066142c421802b150248040164037801a2a4c06b8349040e00dc53f8153008e01a4543406b822a034c09c4069801a2a4c125887d0fd219ec32280530065011e0068a93012e0d7c54a817f01ae00cc0348645150219ec1c088e9061201aa01bc00d15260d940bf80df00662a04034818501ae2a1c04b8a94804b00345498a97150a2a0c1b682070c42147c2c182b310f229fc057822117522a1a010c109021e063c01080fd1506152c427887710aa00345498a85006600ac065818b04490086541800d15262a5c5428621022e0aca006c021004a003401680b9006e0d3401980bb01e62a5405c8021004a00cc006802d006e0d34054804715e2037c164850e808f00840128033017200dc1a680f3001a00b4054857704ce154a01bc0b9006e0034016810500420094079803316ea0dc4023891f0fda213c0f540b981e62d2c05c8037001a00b40828021004a00cc5458b4d24f2245c48e883302221e8c09540b984ce2c42006c0370d1a003401040ad8212100a01bc10901ce00860108037031900860b7810901be09a413380f10d0e1a547a8882f0041006e056801a8163035405e40ab81aa161a053c46d0231023e06a80c281130354120408581b2459203fc46d036501ce06c92c480e3108c03f4067822a02c2032c10f05b5014606c8112809b043c05c40378212056c01b847101ba116c04080df0012059402f8485026615b486b8695004100ee31d82248073042408e400d88e24a0a003c03b000e045400681fb01c5003608a803b000e003406381a1110e005a006c1150076001c22f8038800f0354006811502ee00ec0248027014204240ac811d05a60eec1dc8485000e0144026843c800f042408a803b0092009c05082d30a26003485d83b902b2003c09c87530e8e0474016804f0a4e05dc17c80850102025422d863f061a07c405581870f3a087448f80070fda1bec1898b3280a30424860803d08b501362898109074212140b1808100c20f540c684a3041d01261688030801b045406a8127019a002418787470ea60032022cb4d0c422bf2006c127022a12040b884cb032e00340e9403d80ae029a01dc75b034500a61be812c8043057c00bc021002e00a4018c07b038100a601080ff002d008600b805105a2) (ReplayFast.packedGroup 5 0x210c00d83130286013457d82f915ee06c457c401d802e007c1cb846d044a01948cb810f02660f2c00e80f8803f000c00b815b001e002406b800101aa01bc02f80070056008c842800b00d200a2003c00b000d006e12c8002802f05d40c6400d8016003401080248023000c000823a80171c940014007810e020407c40038006098c005800302f6004c01680e5027e18fc00d80d50072037c027800700b2005a003c00f15a22d3457e8045008d000e015801b022a002c0ae80110012010c0d180c7001e017c00f8001004e01d40be800301f23fec01e40038c5a18e400381150182016c179802f0ba601540018498805f08c424f40278012010c0d180c7004e007c0ae805f001e013c00381b7026e015c0178031045e127c101810b1e2900c602b800102ba17942e98093090a00b45ff808300da149c31f8369025d00be04780a2804f057402f806b02061244062806100ea10da00fc049014603840e440118036002c2368039000a11b400d81150016009c1e3801f00e605f407080db032601e4008874309a5009e00d800b02ea009c095802d009e003c2368039169a00dc5884027805a006c2368039004e0d2c007804f0a4e4af4192887902222c72013c01b009e002c016801b08da00e406f8527001e2b342b18adc8037002c06f801b15b5007e0b4817d00e5006e5a5800b0696006c58d80e523ae05ec09f8033002618fc00b802c8037002c0078b4b069605741d1887710f242bc0888b7502ca007c016926b0065005e1b892bd0a4e08aa005c00b0319005610380148017002c18180690055002e00580170052056c06a813902be002402981ad0035005e00b800b15e1005e00580c9005a2dd4294800b004e0d34140802f019604fc3368b1a802b1914857885524d61e64124802d0dca032c086807e8017063408a8015002e031c0058067006a02840188070806b019c0038009022a005400b80c702b601bc02f804105a200ac01a820300ba121403180b0808306ec0204067822a005400b80c700ce0ec4042806500f604cc21c4067822a005400b80c7076201c2005c609004e003c0c68015022a005c06380d30e860024000800b026a00f42f2804f09120004004815b00de0f44099843d00d605cc30c814f0d0247d495e400b807a056c02a806f0056002c033403d8302135c016401582b601dc00480d50112022c08a80150236221c0204015802a027404f4015822a022c01c8009002a01bc07c80a3052601f401e843c811700240ad808b19f615b2045c0090113041c02f407780ca045406c860900ee056c0a481470e220f1c0fc8e7880ef01dc080403584a6095401a400d801a))) (q (ReplayFast.packedGroup 3 0x2c00486e500020044016810d006606e40148015078e001a00ac011005a000400486e502d1004600181a70013005c57380170006002431f803301aa000414b8aeb0176210c1a5834915ca04f456440098012005c0198011109e0e44530834b15c22bcc1818ac880130024008c3710065002643b90af0f3200ca003c00702fa028a003c0171cca144c0078ae7031a01441b88303011a2b845718143002a21da000c0070006012c004800f0002035c0088dcf03e639e40164017802e067c0018017001e007c1cb815f003a03f4019837d1906246c42b801b15fa01a4588803f0c8a43f200dc0031906247c3f6837d0a52) (q (ReplayFast.packedGroup 1 0x1c06a8001002600b406f80ed000600ec0144003800e003c0018004800f005c003818d01920062001c00301fa05040aa845f01ae07cc006400781aa) (ReplayFast.packedGroup 0 0x354000810f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37772 : (runProg 6 (evenMask 217) (s37772,get4 s37772 0) p37772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h96 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,Z7559,(R u1 Z3 1)⟩,⟨(R u84 Z1035 84),Z4418,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1839,Z5580,Z1839,Z1839⟩,⟨(R u84 Z2669 84),Z6683,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z127 65),Z3619,(R Z7802 u64 64),(R u65 Z127 65)⟩,⟨Z1304,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1304,Z1304⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5865,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6991 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3857,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,(R (R Z4960 u12 12) u76 76),Z1426,Z1426⟩,⟨(R Z2293 u76 76),(R Z6168 u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3026,Z7148,Z3026,Z3026⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4084 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),Z5114,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3181 u64 64),(R Z7387 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3428,(R Z7631 u64 64),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),Z4494,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1864,Z5639,Z1864,Z1864⟩,⟨Z2749,Z6796,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),Z3716,Z7840,(R u1 Z195 1)⟩,⟨Z1346,(R Z4770 u72 72),Z1346,Z1346⟩,⟨(R (R u106 Z2185 106) u110 110),Z5988,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2887,Z7059,Z2887,Z2887⟩⟩,⟨⟨Z502,(R (R Z3899 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1476 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z6244,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3050,Z7206,Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4116 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5300,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3242,(R Z7500 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,Z7725,(R u1 Z41 1)⟩,⟨Z1165,Z4570,Z1165,Z1165⟩,⟨(R u103 Z2008 103),Z5671,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2789,Z6848,Z2789,Z2789⟩⟩,⟨⟨Z290,Z3762,Z290,Z290⟩,⟨Z1369,(R Z4867 u72 72),Z1369,Z1369⟩,⟨Z2223,(R Z6026 u64 64),Z2223,Z2223⟩,⟨(R Z2967 u42 42),Z7092,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z556,(R Z4026 u72 72),Z556,Z556⟩,⟨(R u93 Z1498 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6360,Z2435,Z2435⟩,⟨Z3082,Z7312,Z3082,Z3082⟩⟩,⟨⟨Z934,Z4207,Z934,Z934⟩,⟨(R Z1788 u39 39),(R Z5463 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3302,Z7527,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7761,(R u1 Z89 1)⟩,⟨Z1200,Z4694,Z1200,Z1200⟩,⟨Z2047,(R Z5746 u96 96),Z2047,Z2047⟩,⟨(R u103 Z2827 103),Z6918,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),Z3820,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1400,(R (R Z4922 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2248,Z6114,Z2248,Z2248⟩,⟨(R u106 Z2992 106),Z7121,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4064 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),(R Z6400 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3099,(R Z7361 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4326 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,Z5526,Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z6636,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3325,Z7543,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3388,Z7583,(R u1 Z8 1)⟩,⟨(R u29 Z1051 29),Z4447,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R u84 Z2674 84),Z6696,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z141,Z3637,Z7815,Z141⟩,⟨Z1316,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z5869,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z7037,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1441 84),(R (R Z4964 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2305 45),Z6192,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3031,Z7156,Z3031,Z3031⟩⟩,⟨⟨Z776,(R (R Z4102 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1595 93),Z5155,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3199,(R Z7396 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,Z7705,(R u65 Z28 65)⟩,⟨(R u88 Z1122 88),Z4502,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1868,Z5646,Z1868,Z1868⟩,⟨(R u102 Z2763 102),Z6808,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R Z7848 u64 64),(R u65 Z226 65)⟩,⟨Z1353,(R Z4814 u72 72),Z1353,Z1353⟩,⟨Z2191,Z5996,Z2191,Z2191⟩,⟨(R u49 Z2908 49),Z7063,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z3975 u12 12) u72 72) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6268,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3055,(R Z7247 u64 64),Z3055,Z3055⟩⟩,⟨⟨Z883,Z4124,Z883,Z883⟩,⟨(R (R Z1734 u38 38) u42 42),Z5305,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2551 113),Z6556,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3258,Z7515,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R Z7731 u64 64),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),Z4582,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2012 103),Z5697,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2805,Z6856,Z2805,Z2805⟩⟩,⟨⟨(R Z294 u72 72),Z3767,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1376,(R (R Z4904 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2230,Z6052,Z2230,Z2230⟩,⟨(R u106 Z2975 106),Z7097,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4036 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),(R (R (R Z5008 u12 12) u76 76) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6368,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3086,Z7316,Z3086,Z3086⟩⟩,⟨⟨(R Z958 u20 20),Z4234,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1797 103),Z5494,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R Z6600 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3312 u96 96),Z7531,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7770,(R u1 Z99 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4700,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5783,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2831,Z6949,Z2831,Z2831⟩⟩,⟨⟨Z354,Z3826,Z354,Z354⟩,⟨Z1405,(R (R Z4927 u12 12) u76 76),Z1405,Z1405⟩,⟨(R Z2267 u12 12),Z6128,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3003,Z7128,Z3003,Z3003⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4068 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z5048 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6416,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3103,Z7365,Z3103,Z3103⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4351,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1827,(R Z5537 u96 96),Z1827,Z1827⟩,⟨Z2642,(R Z6650 u64 64),Z2642,Z2642⟩,⟨Z3335,Z7547,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3401,Z7594,(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),Z4452,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5606 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z6708 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3644,Z7821,(R Z164 u20 20)⟩,⟨Z1327,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1327,Z1327⟩,⟨(R u106 Z2171 106),Z5942,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2877,Z7045,Z2877,Z2877⟩⟩,⟨⟨(R Z480 u12 12),Z3879,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z4968 u12 12) u76 76) u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,Z7165,Z3035,Z3035⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4106 u12 12) u76 76),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5217,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6529 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3209 u110 110),Z7492,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,Z7712,(R u65 Z32 65)⟩,⟨(R u88 Z1134 88),(R Z4530 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u102 Z1963 102),Z5650,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2774 102),(R Z6838 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z261,Z3733,Z261,Z261⟩,⟨Z1357,(R (R Z4827 u72 72) u96 96),Z1357,Z1357⟩,⟨Z2199,Z6004,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R Z3990 u72 72),Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6284,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3062,(R Z7271 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R Z907 u20 20),Z4167,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5432 u96 96),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2555 113),(R Z6568 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3263,Z7519,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,Z7735,(R u65 Z65 65)⟩,⟨(R u88 Z1179 88),Z4675,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2022 103),Z5701,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2813 u39 39),(R Z6868 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z314,Z3793,Z314,Z314⟩,⟨Z1382,(R (R (R Z4910 u12 12) u76 76) u96 96),Z1382,Z1382⟩,⟨Z2236,Z6080,Z2236,Z2236⟩,⟨(R u106 Z2984 106),Z7101,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z564,(R (R Z4050 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1506 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2471 80),Z6376,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3090,Z7323,Z3090,Z3090⟩⟩,⟨⟨(R u84 Z967 84),Z4247,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1809 103),Z5500,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),Z6608,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3316 u96 96),Z7535,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,Z7776,(R u1 Z103 1)⟩,⟨(R u29 Z1261 29),Z4710,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5787,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2840,Z6953,Z2840,Z2840⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3832,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1409,(R (R Z4934 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u106 Z2271 106),Z6140,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3009,Z7138,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4074 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6428,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7369 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4366,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1831,Z5549,Z1831,Z1831⟩,⟨(R Z2651 u20 20),Z6664,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3351,(R Z7551 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7611 u64 64),(R u65 Z20 65)⟩,⟨Z1095,Z4466,Z1095,Z1095⟩,⟨Z1856,Z5614,Z1856,Z1856⟩,⟨Z2734,(R Z6763 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z177 84),Z3651,Z7830,(R u84 Z177 84)⟩,⟨Z1336,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1336,Z1336⟩,⟨(R u106 Z2178 106),Z5964,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2883,Z7054,Z2883,Z2883⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3883,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u29 Z1472 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),Z6228,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3046,Z7180,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4111 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6536,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3233 u64 64),Z7496,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R Z7717 u64 64),(R u1 Z37 1)⟩,⟨Z1146,(R Z4538 u96 96),Z1146,Z1146⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5666,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u102 Z2779 102),Z6842,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3758,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1362,(R (R Z4856 u72 72) u96 96),Z1362,Z1362⟩,⟨Z2217,Z6016,Z2217,Z2217⟩,⟨Z2953,Z7087,Z2953,Z2953⟩⟩,⟨⟨Z550,(R Z4003 u72 72),Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R Z6292 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3072,Z7307,Z3072,Z3072⟩⟩,⟨⟨(R u84 Z923 84),Z4188,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5449,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2575,Z6576,Z2575,Z2575⟩,⟨Z3295,Z7523,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,(R Z7747 u64 64),(R u65 Z69 65)⟩,⟨(R u88 Z1183 88),Z4683,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5705,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u103 Z2819 103),(R Z6882 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z340,Z3799,Z340,Z340⟩,⟨Z1393,(R (R Z4917 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2240,(R Z6098 u64 64),Z2240,Z2240⟩,⟨(R u106 Z2988 106),Z7105,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4055 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2481 80),Z6388,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3095,Z7345,Z3095,Z3095⟩⟩,⟨⟨Z979,Z4314,Z979,Z979⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z6626 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3320,Z7539,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7795 u64 64),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),Z4726,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2067 102),Z5855,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2852,Z6957,Z2852,Z2852⟩⟩,⟨⟨Z406,Z3849,Z406,Z406⟩,⟨Z1413,(R (R Z4953 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u106 Z2279 106),Z6152,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3017,Z7143,Z3017,Z3017⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4079 u12 12) u76 76) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6444,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7374,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1031 84),Z4399,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1835,Z5576,Z1835,Z1835⟩,⟨Z2660,Z6676,Z2660,Z2660⟩,⟨Z3359,Z7555,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z7560 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z1039 84),Z4422,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1845,Z5586,Z1845,Z1845⟩,⟨Z2671,Z6684,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z128 65),Z3620,Z7806,(R u65 Z128 65)⟩,⟨Z1307,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1307,Z1307⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5866,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2867,(R Z7008 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4961 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2297 45),Z6172,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,Z7149,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4098 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),Z5121,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z6504,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),Z7390,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,(R Z7696 u64 64),(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),Z4496,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1865,Z5643,Z1865,Z1865⟩,⟨Z2752,Z6797,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R Z7841 u64 64),(R u1 Z200 1)⟩,⟨Z1349,(R Z4774 u72 72),Z1349,Z1349⟩,⟨(R (R u106 Z2187 106) u110 110),Z5990,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2893,Z7060,Z2893,Z2893⟩⟩,⟨⟨(R u106 Z503 106),Z3955,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1477 29),(R (R (R Z4980 u12 12) u76 76) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6252,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3051,Z7207,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4118 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5302,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3243,Z7512,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7726 u64 64),(R u1 Z42 1)⟩,⟨Z1167,Z4574,Z1167,Z1167⟩,⟨(R u103 Z2009 103),Z5693,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2791,Z6849,Z2791,Z2791⟩⟩,⟨⟨(R u102 Z291 102),Z3763,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1370,(R Z4899 u72 72),Z1370,Z1370⟩,⟨Z2224,(R Z6027 u64 64),Z2224,Z2224⟩,⟨(R Z2969 u42 42),Z7093,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z557,(R Z4027 u72 72),Z557,Z557⟩,⟨(R u93 Z1499 93),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),Z6362,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3083,Z7313,Z3083,Z3083⟩⟩,⟨⟨Z936,(R Z4210 u96 96),Z936,Z936⟩,⟨Z1789,Z5469,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6592,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3304,Z7528,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,(R Z7762 u64 64),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4695,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2048,(R Z5747 u96 96),Z2048,Z2048⟩,⟨Z2828,(R Z6931 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z345 103),Z3821,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,(R (R Z4923 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2250,Z6116,Z2250,Z2250⟩,⟨Z2994,Z7122,Z2994,Z2994⟩⟩,⟨⟨Z671,(R (R Z4065 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1535 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z6408,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3100,Z7362,Z3100,Z3100⟩⟩,⟨⟨(R u84 Z1019 84),Z4346,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1824,Z5527,Z1824,Z1824⟩,⟨Z2626,Z6640,Z2626,Z2626⟩,⟨Z3328,Z7544,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3393,Z7584,(R u1 Z9 1)⟩,⟨(R u29 Z1057 29),Z4449,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1849,Z5595,Z1849,Z1849⟩,⟨Z2675,(R Z6700 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z148,Z3639,(R Z7816 u64 64),Z148⟩,⟨Z1321,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z1321,Z1321⟩,⟨(R u106 Z2164 106),Z5874,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2873 88),Z7039,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨Z1443,(R (R Z4965 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u45 Z2312 45),Z6200,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3032,(R Z7157 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4103 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5180,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3205 u110 110),(R Z7397 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z7706,(R u65 Z29 65)⟩,⟨(R u88 Z1124 88),Z4506,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1869,Z5647,Z1869,Z1869⟩,⟨(R u102 Z2768 102),Z6809,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3726,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1354,(R Z4823 u72 72),Z1354,Z1354⟩,⟨Z2196,Z5998,Z2196,Z2196⟩,⟨(R u113 Z2921 113),Z7064,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R (R (R Z3976 u12 12) u72 72) u76 76),Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6272,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3056,Z7257,Z3056,Z3056⟩⟩,⟨⟨(R Z904 u20 20),Z4143,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1735 u38 38),Z5421,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2552 113),Z6560,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3259,Z7516,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R Z7732 u64 64),(R u65 Z62 65)⟩,⟨(R u88 Z1175 88),Z4584,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2013 103),Z5698,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2809,Z6857,Z2809,Z2809⟩⟩,⟨⟨Z300,Z3769,Z300,Z300⟩,⟨Z1378,(R (R Z4906 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2232,Z6060,Z2232,Z2232⟩,⟨Z2976,Z7098,Z2976,Z2976⟩⟩,⟨⟨(R Z561 u76 76),(R Z4038 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1503 29),(R (R (R Z5009 u12 12) u76 76) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6370,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3087,Z7317,Z3087,Z3087⟩⟩,⟨⟨(R Z959 u20 20),Z4235,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1798 103),Z5496,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),Z6602,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3313 u96 96),Z7532,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7772,(R u1 Z100 1)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),Z4702,(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5784,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2832 103),Z6950,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,Z3827,Z357,Z357⟩,⟨Z1406,(R (R Z4931 u12 12) u76 76),Z1406,Z1406⟩,⟨(R (R Z2268 u12 12) u42 42),Z6132,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3004,Z7129,Z3004,Z3004⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4070 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),Z6418,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3104,Z7366,Z3104,Z3104⟩⟩,⟨⟨(R u84 Z1023 84),Z4352,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1828,(R Z5541 u96 96),Z1828,Z1828⟩,⟨Z2645,(R Z6652 u64 64),Z2645,Z2645⟩,⟨Z3337,Z7548,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3405,(R Z7596 u64 64),(R u1 Z16 1)⟩,⟨(R u93 Z1082 93),Z4454,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5611,Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R Z6712 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3645,(R Z7822 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨Z1328,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1328,Z1328⟩,⟨(R u106 Z2172 106),(R Z5950 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u88 Z2879 88),Z7046,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3880,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u29 Z1468 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6216,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R Z7166 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z4107 u12 12) u76 76),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5223,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6530 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,Z7493,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7714,(R u65 Z34 65)⟩,⟨(R u88 Z1135 88),(R Z4531 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u102 Z1966 102),(R Z5653 u96 96),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2775,Z6839,Z2775,Z2775⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨Z1358,(R Z4846 u72 72),Z1358,Z1358⟩,⟨Z2209,Z6006,Z2209,Z2209⟩,⟨Z2942,Z7084,Z2942,Z2942⟩⟩,⟨⟨(R Z533 u12 12),(R Z3994 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6288,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3066,(R Z7277 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z908,Z4183,Z908,Z908⟩,⟨(R u102 Z1750 102),Z5433,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2556 113),Z6570,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3291,Z7520,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R Z7740 u64 64),(R u65 Z66 65)⟩,⟨(R u88 Z1180 88),Z4678,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2023 103),Z5702,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2815,(R Z6873 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z322 u39 39),Z3794,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1383,(R (R Z4911 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨Z2985,Z7102,Z2985,Z2985⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4051 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2478,Z6378,Z2478,Z2478⟩,⟨Z3091,Z7324,Z3091,Z3091⟩⟩,⟨⟨(R u84 Z970 84),Z4248,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1810 103),Z5501,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),Z6612,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3317,Z7536,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R Z7781 u64 64),(R u1 Z104 1)⟩,⟨(R u29 Z1266 29),Z4714,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2061 103),Z5788,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2841,Z6954,Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3842,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1410,(R (R Z4935 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2273,Z6142,Z2273,Z2273⟩,⟨Z3011,Z7139,Z3011,Z3011⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4075 u12 12) u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1564 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7370,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4374,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1832,Z5550,Z1832,Z1832⟩,⟨(R Z2652 u20 20),Z6668,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z7617 u64 64),(R u65 Z21 65)⟩,⟨Z1102,(R Z4470 u96 96),Z1102,Z1102⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,⟨Z2736,Z6766,Z2736,Z2736⟩⟩,⟨⟨(R u84 Z183 84),Z3656,(R Z7831 u64 64),(R u84 Z183 84)⟩,⟨Z1341,(R Z4751 u72 72),Z1341,Z1341⟩,⟨(R u106 Z2182 106),Z5968,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u88 Z2884 88),Z7055,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z491,Z3884,Z491,Z491⟩,⟨(R u29 Z1473 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R Z6232 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3047,Z7202,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4112 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6538,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3234 u64 64),Z7497,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z7720,(R u1 Z38 1)⟩,⟨Z1148,(R Z4546 u96 96),Z1148,Z1148⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5668,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u102 Z2780 102),Z6845,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z281,Z3759,Z281,Z281⟩,⟨Z1363,(R (R Z4858 u72 72) u96 96),Z1363,Z1363⟩,⟨Z2219,Z6020,Z2219,Z2219⟩,⟨Z2957,Z7088,Z2957,Z2957⟩⟩,⟨⟨Z551,(R (R Z4006 u72 72) u96 96),Z551,Z551⟩,⟨(R u93 Z1495 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6350,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3079,Z7309,Z3079,Z3079⟩⟩,⟨⟨(R u84 Z924 84),Z4194,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5451,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2576 49),Z6578,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3296,Z7524,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z7748,(R u65 Z70 65)⟩,⟨(R u88 Z1184 88),Z4686,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z5713 u96 96),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u103 Z2821 103),(R Z6883 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z341 103),Z3800,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1394,(R (R Z4918 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2241,(R Z6100 u64 64),Z2241,Z2241⟩,⟨(R u106 Z2989 106),(R Z7106 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4056 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u110 110),Z6392,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3096,(R Z7352 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z980,Z4315,Z980,Z980⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R u113 Z2614 113),(R Z6628 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3322,Z7540,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7796 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),Z4730,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2068 102),Z5856,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6958 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R (R Z4954 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u106 Z2280 106),Z6162,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3018,(R Z7144 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4080 u12 12) u76 76) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),Z5067,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R Z6446 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,Z7375,Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4402,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1836,Z5577,Z1836,Z1836⟩,⟨Z2662,Z6680,Z2662,Z2662⟩,⟨Z3373,(R Z7556 u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R Z7565 u64 64),(R u1 Z5 1)⟩,⟨Z1042,Z4430,Z1042,Z1042⟩,⟨Z1846,Z5588,Z1846,Z1846⟩,⟨(R u84 Z2672 84),(R Z6688 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z129 65),Z3632,(R Z7807 u64 64),(R u65 Z129 65)⟩,⟨Z1309,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1309,Z1309⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5867,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2868,(R Z7021 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4962 u12 12) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2300 45),Z6180,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3029,Z7150,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4099 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1593 93),Z5125,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3183,(R Z7391 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3451,Z7697,(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),Z4498,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1866,Z5644,Z1866,Z1866⟩,⟨(R Z2757 u38 38),Z6798,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,Z7844,(R u1 Z206 1)⟩,⟨Z1350,(R Z4782 u72 72),Z1350,Z1350⟩,⟨(R (R u106 Z2188 106) u110 110),Z5992,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u49 Z2895 49),Z7061,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z3973 u12 12) u72 72) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1483 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z6256,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3052,Z7209,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4119 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3246,Z7513,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7729 u64 64),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),Z4576,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2010 103),Z5694,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2796,Z6850,Z2796,Z2796⟩⟩,⟨⟨(R u102 Z292 102),Z3764,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1374,(R Z4900 u72 72),Z1374,Z1374⟩,⟨Z2225,(R Z6028 u64 64),Z2225,Z2225⟩,⟨(R Z2970 u42 42),(R Z7094 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z558,(R Z4030 u72 72),Z558,Z558⟩,⟨Z1500,(R (R (R Z5006 u12 12) u76 76) u96 96),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),Z6364,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3084,Z7314,Z3084,Z3084⟩⟩,⟨⟨Z953,Z4216,Z953,Z953⟩,⟨(R Z1791 u39 39),Z5471,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3307,Z7529,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R Z7767 u64 64),(R u1 Z91 1)⟩,⟨(R u88 Z1231 88),Z4696,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2049,Z5776,Z2049,Z2049⟩,⟨(R u103 Z2829 103),Z6946,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z346 103),Z3823,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1403,(R (R Z4924 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2259,Z6118,Z2259,Z2259⟩,⟨Z2999,Z7126,Z2999,Z2999⟩⟩,⟨⟨Z688,(R (R Z4066 u12 12) u76 76),Z688,Z688⟩,⟨(R u93 Z1536 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2494 49),Z6412,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3101,Z7363,Z3101,Z3101⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4347,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1825,Z5529,Z1825,Z1825⟩,⟨Z2628,Z6644,Z2628,Z2628⟩,⟨Z3331,(R Z7545 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3395,(R Z7587 u64 64),(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),Z4450,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R Z5598 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6704,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z154,Z3641,(R Z7817 u64 64),Z154⟩,⟨Z1322,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1322,Z1322⟩,⟨(R u106 Z2165 106),Z5926,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u88 Z2875 88),Z7040,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u84 Z1448 84),(R (R Z4966 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2318 109),Z6204,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3033,Z7159,Z3033,Z3033⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z4104 u12 12) u76 76),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5182,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6524,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3207 u110 110),Z7490,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7710,(R u65 Z30 65)⟩,⟨(R u88 Z1125 88),Z4510,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1870,Z5648,Z1870,Z1870⟩,⟨(R u102 Z2770 102),(R Z6817 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z244 u101 101),Z3729,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1355,(R Z4824 u72 72),Z1355,Z1355⟩,⟨Z2197,Z6000,Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z7065,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,(R Z3978 u72 72),Z525,Z525⟩,⟨(R u93 Z1487 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6276,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3060,(R Z7264 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R Z905 u20 20),(R Z4146 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1736 u42 42),Z5429,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3260,Z7517,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,Z7733,(R u65 Z63 65)⟩,⟨(R u88 Z1177 88),Z4588,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2020 103),Z5699,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2810 u39 39),(R Z6862 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z302,Z3771,Z302,Z302⟩,⟨Z1380,(R (R Z4907 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2233,Z6068,Z2233,Z2233⟩,⟨(R u106 Z2978 106),Z7099,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4042 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z5010 u12 12) u76 76) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2468 80),Z6372,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,Z7318,Z3088,Z3088⟩⟩,⟨⟨(R Z960 u20 20),Z4243,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1799,Z5498,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6604,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3314 u96 96),Z7533,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z7774,(R u1 Z101 1)⟩,⟨Z1254,Z4704,Z1254,Z1254⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5785,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u103 Z2833 103),Z6951,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z360,Z3829,Z360,Z360⟩,⟨Z1407,(R (R Z4932 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u106 Z2269 106),Z6136,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3005,Z7131,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4071 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1555 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2502 49),Z6420,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3105,Z7367,Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1024 84),Z4354,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1829,Z5545,Z1829,Z1829⟩,⟨Z2649,Z6656,Z2649,Z2649⟩,⟨Z3339,Z7549,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7597,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4458,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5612,Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R Z6730 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3647,Z7825,(R (R Z166 u12 12) u20 20)⟩,⟨Z1329,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1329,Z1329⟩,⟨(R u106 Z2176 106),Z5956,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2881 88),Z7047,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3881,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u29 Z1470 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6220,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3043,Z7168,Z3043,Z3043⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R Z4108 u12 12) u76 76),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5225,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6532 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3229,Z7494,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7715,Z35⟩,⟨(R u88 Z1137 88),(R Z4534 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u102 Z1969 102),(R Z5658 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2776 102),Z6840,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3737,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1359,(R (R Z4849 u72 72) u96 96),Z1359,Z1359⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨Z2946,Z7085,Z2946,Z2946⟩⟩,⟨⟨(R Z534 u12 12),(R Z3998 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6289 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3067,(R Z7282 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z920 84),Z4184,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1751 102),Z5438,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2557 113),Z6572,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3292,(R Z7521 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,Z7741,(R u65 Z67 65)⟩,⟨(R u88 Z1181 88),Z4679,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5703,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u103 Z2816 103),Z6876,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z323 u39 39),Z3795,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1386,(R (R Z4915 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨(R u106 Z2986 106),Z7103,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4052 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2479 80),Z6380,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3092,(R Z7331 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u84 Z971 84),Z4250,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,Z5502,Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3318,Z7537,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7786 u64 64),(R u65 Z115 65)⟩,⟨Z1278,Z4716,Z1278,Z1278⟩,⟨(R u103 Z2062 103),Z5853,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2843,Z6955,Z2843,Z2843⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3843,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1411,(R (R Z4936 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2274,Z6146,Z2274,Z2274⟩,⟨Z3012,Z7140,Z3012,Z3012⟩⟩,⟨⟨Z724,(R (R Z4076 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6436,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7371,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4375,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1833,Z5572,Z1833,Z1833⟩,⟨(R Z2653 u20 20),(R Z6670 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3355,Z7553,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,Z7625,(R u65 Z22 65)⟩,⟨Z1114,Z4474,Z1114,Z1114⟩,⟨Z1859,Z5616,Z1859,Z1859⟩,⟨Z2743,Z6770,Z2743,Z2743⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3689,Z7835,(R (R Z189 u72 72) u76 76)⟩,⟨Z1342,(R Z4754 u72 72),Z1342,Z1342⟩,⟨(R (R u106 Z2183 106) u110 110),Z5976,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u88 Z2885 88),Z7057,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u106 Z492 106),Z3885,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1474 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z6238,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3048,Z7204,Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4114 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5273,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6540,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3235 u64 64),Z7498,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z7721,(R u1 Z39 1)⟩,⟨Z1160,(R Z4550 u96 96),Z1160,Z1160⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5669,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2782,Z6846,Z2782,Z2782⟩⟩,⟨⟨(R u102 Z282 102),Z3760,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1365,(R Z4864 u72 72),Z1365,Z1365⟩,⟨Z2220,Z6024,Z2220,Z2220⟩,⟨Z2959,Z7089,Z2959,Z2959⟩⟩,⟨⟨Z554,(R Z4011 u72 72),Z554,Z554⟩,⟨(R u93 Z1496 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6352,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3080,Z7310,Z3080,Z3080⟩⟩,⟨⟨Z926,Z4199,Z926,Z926⟩,⟨Z1765,(R Z5459 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3298,Z7525,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z7753 u64 64),(R u65 Z71 65)⟩,⟨Z1186,Z4690,Z1186,Z1186⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5716 u96 96),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2822,Z6887,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z342 103),Z3813,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,(R (R Z4919 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2242,Z6106,Z2242,Z2242⟩,⟨Z2990,Z7119,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4062 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6396,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3097,Z7353,Z3097,Z3097⟩⟩,⟨⟨Z988,Z4318,Z988,Z988⟩,⟨Z1821,(R Z5521 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6630,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3323,Z7541,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,Z7797,(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),Z4732,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2070 102),Z5863,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6960,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z3855,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1417,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1417,Z1417⟩,⟨(R u106 Z2282 106),Z6164,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3021,Z7145,Z3021,Z3021⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4082 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z5109,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3176,(R Z7376 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4407,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1837,Z5578,Z1837,Z1837⟩,⟨(R u84 Z2663 84),Z6681,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3375,Z7557,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,Z7578,(R u1 Z7 1)⟩,⟨(R u29 Z1044 29),Z4446,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5592,Z1847,Z1847⟩,⟨(R u84 Z2673 84),Z6692,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z130 65),Z3633,Z7810,(R u65 Z130 65)⟩,⟨Z1315,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z5868,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2870 88),Z7029,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4963 u12 12) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2301 45),Z6184,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3030,Z7152,Z3030,Z3030⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4100 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1594 93),Z5132,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6512,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3195,(R Z7394 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3452,(R Z7704 u64 64),(R u65 Z27 65)⟩,⟨(R Z1121 u24 24),Z4499,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1867,Z5645,Z1867,Z1867⟩,⟨Z2762,(R Z6805 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3724,Z7846,(R u65 Z221 65)⟩,⟨Z1352,(R Z4811 u72 72),Z1352,Z1352⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R u49 Z2901 49),Z7062,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1484 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z6260,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,Z7218,Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4120 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5304,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2550 113),Z6552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3255,Z7514,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7730,(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),Z4578,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2011 103),Z5696,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2802,(R Z6855 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u102 Z293 102),Z3765,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1375,(R Z4903 u72 72),Z1375,Z1375⟩,⟨Z2229,Z6036,Z2229,Z2229⟩,⟨(R Z2972 u42 42),Z7096,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4034 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),(R (R (R Z5007 u12 12) u76 76) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6366,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3085,Z7315,Z3085,Z3085⟩⟩,⟨⟨(R Z957 u20 20),Z4231,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1796 103),Z5472,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R Z6598 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3311,(R Z7530 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z7769,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4698,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2050,Z5781,Z2050,Z2050⟩,⟨(R u103 Z2830 103),Z6948,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z347 u72 72),Z3825,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1404,(R (R (R Z4926 u12 12) u76 76) u96 96),Z1404,Z1404⟩,⟨(R (R Z2266 u12 12) u42 42),Z6120,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3002,(R Z7127 u64 64),Z3002,Z3002⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4067 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1552 u96 96),(R (R Z5047 u12 12) u76 76),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2496 49),Z6414,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3102,Z7364,Z3102,Z3102⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4350,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1826,Z5531,Z1826,Z1826⟩,⟨Z2636,Z6648,Z2636,Z2636⟩,⟨Z3333,Z7546,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3397,Z7591,(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z4451,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R Z5604 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2694 49),(R Z6706 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3642,Z7820,(R (R Z162 u12 12) u20 20)⟩,⟨Z1323,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1323,Z1323⟩,⟨(R u106 Z2170 106),Z5938,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2876 88),Z7044,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z465,Z3878,Z465,Z465⟩,⟨(R u84 Z1454 84),(R (R Z4967 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2320 109),Z6208,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,Z7161,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4105 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5212,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,Z6528,Z2522,Z2522⟩,⟨(R Z3208 u110 110),Z7491,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7711 u64 64),(R u65 Z31 65)⟩,⟨(R u88 Z1133 88),(R Z4516 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u102 Z1962 102),Z5649,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2772 102),Z6829,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z247,Z3732,Z247,Z247⟩,⟨Z1356,(R Z4825 u72 72),Z1356,Z1356⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7066,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,(R Z3982 u72 72),Z530,Z530⟩,⟨(R u93 Z1488 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6280,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3061,Z7270,Z3061,Z3061⟩⟩,⟨⟨(R Z906 u20 20),Z4152,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5430,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2554 113),(R Z6566 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3261,Z7518,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,Z7734,(R u65 Z64 65)⟩,⟨(R u88 Z1178 88),Z4674,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2021 103),Z5700,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2812 u39 39),Z6863,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z308,Z3774,Z308,Z308⟩,⟨Z1381,(R (R Z4908 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2235,Z6072,Z2235,Z2235⟩,⟨Z2979,Z7100,Z2979,Z2979⟩⟩,⟨⟨(R Z563 u76 76),(R Z4046 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2470 80),Z6374,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3089,(R Z7319 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z962,Z4246,Z962,Z962⟩,⟨(R u103 Z1808 103),Z5499,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),Z6606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3315 u96 96),Z7534,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,(R Z7775 u64 64),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z4706,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5786,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2835,Z6952,Z2835,Z2835⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨Z1408,(R (R Z4933 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u106 Z2270 106),Z6138,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3006,Z7137,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4072 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1556 29),(R (R Z5051 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6424,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7368,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1025 84),Z4362,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1830,Z5547,Z1830,Z1830⟩,⟨(R Z2650 u20 20),Z6660,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3341,Z7550,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7604 u64 64),(R u65 Z19 65)⟩,⟨Z1091,Z4459,Z1091,Z1091⟩,⟨Z1855,Z5613,Z1855,Z1855⟩,⟨(R Z2731 u101 101),(R Z6747 u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3649,(R Z7826 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨Z1330,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1330,Z1330⟩,⟨(R u106 Z2177 106),Z5960,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u88 Z2882 88),(R Z7052 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3882,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u29 Z1471 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z6224,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3044,Z7174,Z3044,Z3044⟩⟩,⟨⟨Z830,(R (R Z4110 u12 12) u76 76),Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5237,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6534,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3232 u64 64),Z7495,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7716,(R u1 Z36 1)⟩,⟨Z1140,(R Z4536 u96 96),Z1140,Z1140⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R Z5662 u96 96),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u102 Z2777 102),Z6841,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1360,(R (R Z4855 u72 72) u96 96),Z1360,Z1360⟩,⟨Z2211,Z6012,Z2211,Z2211⟩,⟨Z2947,Z7086,Z2947,Z2947⟩⟩,⟨⟨(R Z536 u12 12),(R Z4002 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),(R Z6290 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3068,Z7285,Z3068,Z3068⟩⟩,⟨⟨(R u84 Z922 84),Z4187,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u106 Z1752 106),Z5441,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2558 113),Z6574,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3293,Z7522,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7742,(R u65 Z68 65)⟩,⟨(R u88 Z1182 88),Z4682,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5704,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2818,(R Z6877 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z326 u39 39),Z3797,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1390,(R (R Z4916 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2239,Z6096,Z2239,Z2239⟩,⟨Z2987,Z7104,Z2987,Z2987⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4054 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2480 80),Z6384,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3094,Z7344,Z3094,Z3094⟩⟩,⟨⟨(R u84 Z972 84),Z4251,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1818,Z5504,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6620,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3319,(R Z7538 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7789,(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),Z4718,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2064 103),Z5854,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2846,Z6956,Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3847,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1412,(R (R Z4952 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2276,Z6148,Z2276,Z2276⟩,⟨Z3016,Z7141,Z3016,Z3016⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4078 u12 12) u76 76) u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5055 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6440,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7373,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4378 u96 96),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1834,Z5574,Z1834,Z1834⟩,⟨(R Z2654 u20 20),(R Z6672 u64 64),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3357,Z7554,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R Z7626 u64 64),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),Z4490,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,Z5638,Z1862,Z1862⟩,⟨Z2745,(R Z6778 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z194,Z3691,(R Z7836 u64 64),Z194⟩,⟨Z1345,(R Z4766 u72 72),Z1345,Z1345⟩,⟨(R (R u106 Z2184 106) u110 110),Z5980,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u88 Z2886 88),Z7058,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u106 Z495 106),Z3886,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1475 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,Z6240,Z2382,Z2382⟩,⟨Z3049,Z7205,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4115 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5275,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6542,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3237,Z7499,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R Z7722 u64 64),(R u1 Z40 1)⟩,⟨Z1161,Z4568,Z1161,Z1161⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5670,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2787,(R Z6847 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u102 Z283 102),Z3761,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1368,(R Z4866 u72 72),Z1368,Z1368⟩,⟨Z2222,(R Z6025 u64 64),Z2222,Z2222⟩,⟨Z2964,Z7091,Z2964,Z2964⟩⟩,⟨⟨Z555,(R Z4012 u72 72),Z555,Z555⟩,⟨(R u93 Z1497 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6358,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3081,Z7311,Z3081,Z3081⟩⟩,⟨⟨Z927,Z4206,Z927,Z927⟩,⟨(R Z1786 u39 39),(R Z5460 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),Z6584,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3301,Z7526,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7758 u64 64),Z88⟩,⟨Z1193,Z4691,Z1193,Z1193⟩,⟨Z2030,(R Z5743 u96 96),Z2030,Z2030⟩,⟨(R u103 Z2823 103),Z6890,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z343,Z3818,Z343,Z343⟩,⟨Z1396,(R (R Z4920 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2247,Z6108,Z2247,Z2247⟩,⟨(R u106 Z2991 106),Z7120,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4063 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R Z6398 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3098,Z7354,Z3098,Z3098⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4322,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6632,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3324,Z7542,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7801,(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,Z5864,Z2073,Z2073⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6970 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z429,Z3856,Z429,Z429⟩,⟨Z1420,(R (R Z4956 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2285,(R Z6166 u64 64),Z2285,Z2285⟩,⟨Z3023,Z7146,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4083 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),Z5113,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3180 u64 64),(R Z7382 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4414,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1838,Z5579,Z1838,Z1838⟩,⟨(R u84 Z2667 84),Z6682,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3378,Z7558,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37772 ok37772)
