import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s35322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 1153056760912593012) (lf 57349)) (node (lf 57728185999369) (lf 17046683726) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 1130533257969762312) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 9002947931467330224136) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 7379481348182792060968) (lf 4362461225) (lf 4362461225)) (node (lf 61028331806791) (lf 828747553519894548) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248886993) (lf 7305586271203111387150) (lf 17248886993) (lf 17248886993))) (node (node (lf 1243039680132456452) (lf 1135014320159031342) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 35737953558581) (lf 9371765739143089799212) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1130538757541249062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958569) (lf 7305658333195195957270) (lf 958569) (lf 958569))) (node (node (lf 1351843) (lf 100067101294636) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 7822284278442500816950) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 140754334580840) (lf 17248821469) (lf 17248821469)) (node (lf 3293463) (lf 9076861025044543668262) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 1044936279962452104) (lf 8264898036627138740254) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 1130494775330652172) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1152999579327774732) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 878294296917508126) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 7896026211044618059816) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 1130504671606538262) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 8560117990604973473806) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 963880282359513160) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495992488) (lf 9371864818334892130348) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810643) (lf 1107986673805738040) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 6789149506826970382372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413499013) (lf 116559910174766) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 9298113881832055013440) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1130538762775740532) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8781587028970692018232) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 9371729702649489375262) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 1107970729880502284) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 8707610877302113878028) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 107213658636328) (lf 5301985295) (lf 5301985295)) (node (lf 134702859460773) (lf 9298077839840896450600) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 882795697320525860) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 7305586274501646270484) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237141) (lf 1144031966183538774) (lf 1237141) (lf 1237141)) (node (lf 2056371) (lf 7822320302841473335342) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 140754334285892) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 7674728330355460833316) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100617059377319) (lf 109963377180726) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 1135023662652096590) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 7231763262812585050120) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 12080930868) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1144001175227056158) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 1130512367651176462) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 8560226075896518934540) (lf 16040943791) (lf 16040943791))) (node (node (lf 106505) (lf 918828892922937388) (lf 106505) (lf 106505)) (node (lf 101717107957927) (lf 7527055302971760164908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 140754334023716) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 7674728321559367811092) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 7527136372163099492404) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 1130531063778312272) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 7305739406784581795878) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 112163608428616) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 1130485978969063432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 8560036922513145774088) (lf 7986815079) (lf 7986815079)) (node (lf 3539279) (lf 1153055658313941062) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 138552827412566) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416069) (lf 1130537656016338952) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 9076861008551869251592) (lf 1908841) (lf 1908841))) (node (node (lf 13490004103) (lf 14362632278) (lf 13490004103) (lf 13490004103)) (node (lf 368681) (lf 9297942731852075089960) (lf 368681) (lf 368681)) (node (lf 61029271330887) (lf 1130512368053829652) (lf 61029271330887) (lf 61029271330887)) (node (lf 140753462198480) (lf 7231862345302922264590) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12147925125) (lf 1135014320561684532) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 7896071249239915102252) (lf 4362543157) (lf 4362543157)) (node (lf 794711) (lf 1130511270958104632) (lf 794711) (lf 794711)) (node (lf 2056315) (lf 7674674279463350894614) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 11543363628) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9371846809433940754486) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 1130537662727225452) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 8560172056890246201400) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 7527046288075924013086) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 1130511268005314572) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 1008895937332641822) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 7822284270745919422504) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 1130531059885998102) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 7674728318260832927758) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282224791) (lf 112163272900684) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558540946620442) (lf 7379517380278345973806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130512371275055172) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 8560036937906308562980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6641602578041397330052) (lf 139649654702126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 918844280381472840) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 140754334695542) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 9003056044246666379320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 9371756724247253647390) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 698139315632504846) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 8560117989505461846028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 1135014319756378152) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1144006672785195048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 936838892849070116) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 8560027921910960783380) (lf 2023543) (lf 2023543))) (node (node (lf 1515671) (lf 92369580261406) (lf 1515671) (lf 1515671)) (node (lf 9224227824150015983770) (lf 963865983540903982) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1130531063107223622) (lf 8389369933) (lf 8389369933)) (node (lf 17249067233) (lf 8560226089090658467876) (lf 17249067233) (lf 17249067233))) (node (node (lf 127005875314855) (lf 117659958689846) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907571875973) (lf 9372081013107238862932) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 1152999579059339272) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 9003056050843736145988) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (node (lf 105015105872015) (lf 9372080983420424912926) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 1130531059349127182) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1153035863212032012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080049508360) (lf 1008900885470511148) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 100617327796375) (lf 9371729710346070769708) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365782) (lf 1153035863748902932) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10671546511) (lf 100066832859176) (lf 10671546511) (lf 10671546511)) (node (lf 4362592311) (lf 9298023803242437673012) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 1130534362313244752) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 9076626837863919976486) (lf 3178761) (lf 3178761))) (node (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 1130494775062216712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 7674674271766769500168) (lf 7449927751) (lf 7449927751)) (node (lf 3277145) (lf 1153052360450097232) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 139654889193596) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899512329) (lf 140754333794312) (lf 4899512329) (lf 4899512329)) (node (lf 15638241481) (lf 6124958620587021942796) (lf 15638241481) (lf 15638241481))) (node (node (lf 900812293645844612) (lf 15033172035) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 7379508369780556333096) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 1130533258775068692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913395) (lf 8781388847497343172622) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087049461892) (lf 1144021519950659638) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 900814488709169196) (lf 12416639157) (lf 12416639157)) (node (lf 696393) (lf 1130517868027969592) (lf 696393) (lf 696393)) (node (lf 2089211) (lf 7674728322658879438870) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 138550008840236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 900825483825446976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 9076680890955053170744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 15771984011) (lf 6715398556030482104350) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747652) (lf 1130517865075179532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429720636300764741676) (lf 7305649320498383061004) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112159649513604) (lf 783718705078321192) (lf 112159649513604) (lf 112159649513604)) (node (lf 99517816152213) (lf 900812289685913640) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1130537656955863062) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 7674737325460087685134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429905047) (lf 138551552344142) (lf 14429905047) (lf 14429905047)) (node (lf 1548443) (lf 9371765740242601426990) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130531062973005892) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 7231952429390097743908) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 963880277192065096) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 9003083065844430651448) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 9371810767442782191646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 1130493675953225742) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1153022669072302092) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988614) (lf 810742501865848876) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 8265105207707556298792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 1062939682415673380) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 9002758786880050085908) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416360585) (lf 105563719991326) (lf 12416360585) (lf 12416360585)) (node (lf 8389140541) (lf 9298113871936450363438) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (node (lf 17249050817) (lf 9076734923155465437220) (lf 17249050817) (lf 17249050817))) (node (node (lf 8486322024707362447522) (lf 109964048269376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7822338331541218279556) (lf 129752774959212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 7231862342004387381256) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 1153051260133146692) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 13423108168) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 7084324435803647606824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 1098963530759962638) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936173) (lf 9076861010750892507148) (lf 17248936173) (lf 17248936173))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 7822230229749414133804) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1130517866820010022) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050110474928310) (lf 1153049057888632852) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8191210140077751713934) (lf 11274928168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 1008905279020580916) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 140754334384208) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 9002902911963730853926) (lf 3326217) (lf 3326217))) (node (node (lf 2751766537) (lf 117661435084876) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575395639430) (lf 1130511267736879112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 9076861061328427384936) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 7084306415907579953182) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 698140415009931276) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 7674485122781442850828) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 16913031292) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 9297969753449839362088) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 140754333892628) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 8781397854696597929998) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777031044682629126) (lf 1144019866924638272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288703145) (lf 918828887218683948) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 1130533261190987832) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 1153035863883120662) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692598437) (lf 105564793733166) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559293) (lf 954868679756595264) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 1108016360619688046) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 9002902921859335503928) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 3020201997) (lf 7822203200455068467230) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249747592) (lf 1130533258238197772) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 1153011673955860492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112161729912964) (lf 900812295390167080) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973625493) (lf 9371846801737359360040) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 9003056021156922195982) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 963886881576763476) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 7896071250339426730030) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130534361507938372) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 8707691955289546227748) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811120685952419553314) (lf 123157382692916) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 954875276826361932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9076428662987640897544) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 7674737355146901635140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 11678277678) (lf 1543577607) (lf 1543577607)) (node (lf 3154436111) (lf 954849988058923038) (lf 3154436111) (lf 3154436111)) (node (lf 100344237589254090412032012) (lf 1130504671069667342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182222) (lf 8707745985290935238668) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5435940877) (lf 878307491996762156) (lf 5435940877) (lf 5435940877)) (node (lf 65424767508503) (lf 9372080988917983051816) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 1098968479434702884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 8560117993903508357140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 116558836432926) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 9372080992216517935150) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130538759688732742) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 1153049058962374692) (lf 3187075) (lf 3187075))) (node (node (lf 1384489) (lf 117660629778496) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1130481580922486792) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1153011673687425032) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 1153035867104346182) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 13690830915) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 738675560972320788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936145) (lf 7305577264003856629774) (lf 17248936145) (lf 17248936145))) (node (node (lf 1220629) (lf 918841538044854318) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 1130533259983028262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913337) (lf 7674584207470803320854) (lf 7986913337) (lf 7986913337))) (node (node (lf 1843393) (lf 138549740404776) (lf 1843393) (lf 1843393)) (node (lf 8523341855) (lf 9298167918430513791028) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 1130534363923857512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277077) (lf 1153035864956862502) (lf 3277077) (lf 3277077))) (node (node (lf 57727112224777) (lf 14227767374) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1130517864806744072) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831)) (node (lf 3473761) (lf 1153056760107286632) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 101716168335525) (lf 138552693194836) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 1071941932593037320) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 9076734907762302648328) (lf 16577781927) (lf 16577781927))) (node (node (lf 2751537159) (lf 14227767363) (lf 2751537159) (lf 2751537159)) (node (lf 385065) (lf 783718699374067752) (lf 385065) (lf 385065)) (node (lf 44535523106831) (lf 1130504671472320532) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362330144976) (lf 9076473702282449567758) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12147925139) (lf 1144009973803499566) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 7379562415175108132908) (lf 3825655861) (lf 3825655861)) (node (lf 6510272597) (lf 140748629696550) (lf 6510272597) (lf 6510272597)) (node (lf 7852597305) (lf 8560036930209727168534) (lf 7852597305) (lf 7852597305))) (node (node (lf 1368227) (lf 105564659515436) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 1071986464089030764) (lf 17248821457) (lf 17248821457)) (node (lf 3359007) (lf 1153052357631524902) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9371702681051725103134) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 828747552983023628) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 6789068428839538032652) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 774708756708950046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 8264961092519480180776) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 1130511268676403222) (lf 6510223433) (lf 6510223433)) (node (lf 8389566579) (lf 9002839848374808018958) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159251) (lf 963880284506996808) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 1008900880974069804) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130538758749208632) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 7231871364596804927524) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229502117) (lf 117659421818926) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 9371900858127027437632) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 140753864188020) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 9002947957855609290808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 810734799580200990) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1130538755796418572) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 1153012773467504652) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863667727) (lf 954870334661230632) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460757) (lf 9371864816135868874792) (lf 134702859460757) (lf 134702859460757)) (node (lf 7852433477) (lf 1130511269615927332) (lf 7852433477) (lf 7852433477)) (node (lf 1103514964915290292) (lf 8559964871516177481748) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659209) (lf 1135030264486920288) (lf 10134659209) (lf 10134659209)) (node (lf 1400987) (lf 7896107279136445759534) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 936857584546742342) (lf 8389402717) (lf 8389402717)) (node (lf 17249067261) (lf 8560172045895129923620) (lf 17249067261) (lf 17249067261))) (node (node (lf 96218610196615) (lf 112162400469046) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 1144031961552699470) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 7305550239107557474312) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 8707800059272789360708) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 13087703092) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 9298113863140357341214) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 936833944174329870) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 8707800028486463782924) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435924489) (lf 918841537910636588) (lf 5435924489) (lf 5435924489)) (node (lf 101717107859607) (lf 783720898397323308) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667591) (lf 828753601303609382) (lf 7986667591) (lf 7986667591)) (node (lf 140204310323383) (lf 8560172037099036901396) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960965571011592206) (lf 94569274638376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 864790089736650804) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1062963871671484496) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 7674674288259443916838) (lf 3482023) (lf 3482023))) (node (node (lf 3825541159) (lf 13422411848) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 738675560167014408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 9002758780282980319240) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 9003056057440805912656) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 139652339056726) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 1107970729612066824) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1153055654153191432) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11342520453) (lf 14362001475) (lf 11342520453) (lf 11342520453)) (node (lf 532525) (lf 9371729708147047514152) (lf 532525) (lf 532525)) (node (lf 61028197523471) (lf 1130517865612050452) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753462165712) (lf 7305649321597894688782) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14295408773) (lf 900827140072210486) (lf 14295408773) (lf 14295408773)) (node (lf 4362543145) (lf 8265006130714777223212) (lf 4362543145) (lf 4362543145)) (node (lf 712777) (lf 891813891691561016) (lf 712777) (lf 712777)) (node (lf 1024123) (lf 8560117995003019984918) (lf 1024123) (lf 1024123))) (node (node (lf 29140078370853) (lf 116559775957036) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 8265105215404137693238) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 1108015258624950299) (lf 827459) (lf 827459)) (node (lf 3490079) (lf 8707746009480191049784) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 7822194193255813709854) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 891797947766325260) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 7674521151578461880332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 1008913529518686238) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 8265006128515753967656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 1062934734277804054) (lf 15101206733) (lf 15101206733)) (node (lf 7852433461) (lf 8560172033800502018062) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429708439) (lf 116553870327875) (lf 14429708439) (lf 14429708439)) (node (lf 1564861) (lf 819750794927980590) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 936856485035114564) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 8707610890496253411364) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113757855906) (lf 100067638165556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 7822338331533634011208) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 5239505895649074839560) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 9076843020541638803512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 9371765731446508404766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710789) (lf 698140415144149006) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 8707691942095406694412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86871016292486) (lf 1144006672784883747) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 7896161319033439420456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1130517866685792292) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523800691) (lf 6789149498030877360148) (lf 8523800691) (lf 8523800691))) (node (node (lf 12416376969) (lf 94568603549726) (lf 12416376969) (lf 12416376969)) (node (lf 1548349) (lf 1008901980485697582) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1062958374113345606) (lf 15101305045) (lf 15101305045)) (node (lf 17249067201) (lf 8707800041680603316260) (lf 17249067201) (lf 17249067201))) (node (node (lf 100617059360903) (lf 123157516910646) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 9371954913417183887446) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 9076843027138708570180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 6420241649148895789096) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301325) (lf 1062934733740933134) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452463) (lf 9003056020057410568204) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 7084360466799689891884) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 891803996086911014) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280365750) (lf 8707908119275567382548) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12819095695) (lf 105564391079976) (lf 12819095695) (lf 12819095695)) (node (lf 4362592303) (lf 7822320306140008218676) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1130537660848177232) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 1153022670817132582) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999399) (lf 139651399532616) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 828747552714588168) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 8560117987306438590472) (lf 7449927719) (lf 7449927719)) (node (lf 3359067) (lf 9076897076931306881104) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 6346436652957855711262) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 698136016963354636) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 6789041407241773760524) (lf 15638241449) (lf 15638241449))) (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 7527082322370501181480) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929432590) (lf 1130534358286712852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 9076536752677232869390) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 7822320301741961707564) (lf 106115288719529) (lf 106115288719529)) (node (lf 794697) (lf 1044936279022436408) (lf 794697) (lf 794697)) (node (lf 2056435) (lf 8560172038198548529174) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414894044026257412) (lf 139649520484396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575609) (lf 7822320312737077985344) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 140754334613612) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1153029269094957112) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 7084333437505344225310) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 1044920335097200652) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484331) (lf 7674584201973245181964) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828891447050372) (lf 819747502097350696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 7822320299542938452008) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718215763) (lf 1107970730551590934) (lf 7718215763) (lf 7718215763)) (node (lf 134706483601589) (lf 8560181040999756775438) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 139646433083459) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 7379562416274619760686) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1062957274601717828) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 7305739405685070168100) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 12080234548) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 1144024264971239496) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 9076897063737167347768) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 11544059948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 900806792127774750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 747682759824424974) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030076637231) (lf 7305793435686459179020) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 783713206178758790) (lf 810742495423397932) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 9371909852132142661672) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130533259848810532) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 7231952420594004721684) (lf 8523800631) (lf 8523800631))) (node (node (lf 1515657) (lf 109961766567966) (lf 1515657) (lf 1515657)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1098987171132375110) (lf 16980353237) (lf 16980353237)) (node (lf 17248821441) (lf 1153035864822644772) (lf 17248821441) (lf 17248821441))) (node (node (lf 8486285992611741450374) (lf 112163071557696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 698134917183275016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 1153055658179723332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 13422362691) (lf 10134610055) (lf 10134610055)) (node (lf 1071952929991475342) (lf 7379472340983537303592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960209) (lf 1153051256375050252) (lf 16040960209) (lf 16040960209))) (node (node (lf 14161191059) (lf 878307492130979886) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1044926383417786406) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 9076861015148939018260) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1581215) (lf 116559507521576) (lf 1581215) (lf 1581215)) (node (lf 8523341879) (lf 1144013269854961716) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1062977065811017832) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 8560226090190170095654) (lf 3375377) (lf 3375377))) (node (node (lf 7046766629) (lf 123158993305676) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 891797947497889800) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 1153051262549065832) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 7379454321087469649950) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028745) (lf 738675560435449868) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 8559928838321111941132) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 17046986878) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 7379517376979811090472) (lf 16308953267) (lf 16308953267)) (node (lf 5436465225) (lf 747682760361295894) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 1153012773601722382) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 918844286085726280) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526453) (lf 7822338316140471222316) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1071957876786708536) (lf 778315) (lf 778315)) (node (lf 14020088513050675216444) (lf 8707908120375079010326) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517145063557) (lf 109962840309806) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559289) (lf 1008911876090347584) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 1153030368606601272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 7315234853) (lf 7895990176750040891422) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249731208) (lf 1071941932861472780) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 7231871351402665394188) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 900827139132686376) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 918826688195428392) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1130494776941264932) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 1153049057485979662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782210711) (lf 1008922877850550356) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 8265006131814288850990) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130537660042870852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106302) (lf 9002839860469435924516) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811084653856798556166) (lf 138550545711156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 963882476215320652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1152998479547695112) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (node (lf 7449468967) (lf 963857187447881758) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947084) (lf 882790748645785614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538450182190) (lf 8560181039900245147660) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 122889) (lf 900814494413422636) (lf 122889) (lf 122889)) (node (lf 65424633159703) (lf 6641611587432091074604) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1130537657895387172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421719) (lf 9002839851673342902292) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 117658348077086) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 7822239241346715402292) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 140750777180230) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 9076861023945032040484) (lf 3195139) (lf 3195139))) (node (node (lf 2751782949) (lf 123158187999296) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 698139315229851656) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 6789149491433807593480) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359055) (lf 9003056051943247773766) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 13691805772) (lf 13355901063) (lf 13355901063)) (node (lf 3154485289) (lf 9371720700947792756776) (lf 3154485289) (lf 3154485289)) (node (lf 8707854109071898132620) (lf 1130493676355878932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919785) (lf 8559955861018387841038) (lf 17248919785) (lf 17248919785))) (node (node (lf 1243039678052057092) (lf 107214061289518) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 819749695416352812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1071947981182058534) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974953) (lf 8560027923010472411158) (lf 974953) (lf 974953))) (node (node (lf 15033958558) (lf 139649252048936) (lf 15033958558) (lf 15033958558)) (node (lf 12953575607) (lf 9371954894725486215220) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 1130537662458789992) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 8781695105466144456742) (lf 3162391) (lf 3162391))) (node (node (lf 3825541129) (lf 14362001486) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 1044920334828765192) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8560181037701221892104) (lf 16577847527) (lf 16577847527)) (node (lf 3490145) (lf 9076870070726705397868) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 139652204838996) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528713) (lf 1130534357481406472) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 1153035862943596552) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152082650513412) (lf 14228676692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 532527) (lf 7895990182247599030312) (lf 532527) (lf 532527)) (node (lf 61028331806735) (lf 882790749048438804) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753462198504) (lf 6125057700878335901710) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14295408787) (lf 819754099167117364) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 712789) (lf 140754334040102) (lf 712789) (lf 712789)) (node (lf 958521) (lf 7231952421693516349462) (lf 958521) (lf 958521))) (node (node (lf 1400995) (lf 109962706092076) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 900819986267308086) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 1130534364192292972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408159) (lf 7305793459875714990136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 6420241643651337650206) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 1130504670935449612) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 7674512144379207122956) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 878296495940796446) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 9371765736944066543656) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632502292552) (lf 1130512368188047382) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727329415253) (lf 9076626824669780443150) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642899) (lf 1144024267454660680) (lf 14429642899) (lf 14429642899)) (node (lf 499739) (lf 9371954890327439704108) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 140754334187576) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 7305658340891777351716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692565637) (lf 123156980039726) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 9371909865326282195008) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 140754334679156) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 9076734934150581715000) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 7822230222052832739358) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 140747891376140) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 7231952416195958210572) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938911371) (lf 1008898686447255592) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 963862685006020648) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 891802896575283236) (lf 5704818709) (lf 5704818709)) (node (lf 9298262528114529304756) (lf 6125057704176870785044) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12416376981) (lf 1144037461594194016) (lf 12416376981) (lf 12416376981)) (node (lf 2056363) (lf 9371846805035894243374) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1130517868967493702) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 7674737337554715590692) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127005338443943) (lf 12214452278) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377215173) (lf 9298122900026426048596) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 7674485120582419595272) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 9002947964452679057476) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971431) (lf 9371900839435329765406) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 1130517865209397262) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 9002947933666353479692) (lf 16040911023) (lf 16040911023))) (node (node (lf 663565) (lf 94568939372588) (lf 663565) (lf 663565)) (node (lf 135802102669479) (lf 7895990184446622285868) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839052823) (lf 1130504672680280102) (lf 5839052823) (lf 5839052823)) (node (lf 140204310192311) (lf 8560181044298291658772) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399830) (lf 95668786282536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1135012671898681516) (lf 7822284277342989189172) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 1130533262801600592) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))) (node (node (lf 2751782921) (lf 116561655005256) (lf 2751782921) (lf 2751782921)) (node (lf 127008023060679) (lf 1130493675550572552) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1153012773199069192) (lf 7047274535) (lf 7047274535)) (node (lf 3178841) (lf 9076843033735778336848) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 138553498501216) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1130538755527983112) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 5534662810227242549260) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004101) (lf 14362894422) (lf 13490004101) (lf 13490004101)) (node (lf 532521) (lf 6715425583125804515368) (lf 532521) (lf 532521)) (node (lf 100949364644900102929465414) (lf 1130531059751780372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753327947984) (lf 7674584203072756809742) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14295670933) (lf 100060793167926) (lf 14295670933) (lf 14295670933)) (node (lf 106115288719541) (lf 9371810775139363586092) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510256201) (lf 1130512370469748792) (lf 6510256201) (lf 6510256201)) (node (lf 1040507) (lf 9002839852772854530070) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 117659287601196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9371954895824997842998) (lf 17114325151) (lf 17114325151)) (node (lf 827427) (lf 1108015261108060268) (lf 827427) (lf 827427)) (node (lf 3522847) (lf 8781532985775163473976) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1130512367516958732) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 8707538819708075819020) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 774711505823563816) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 9298023796645367906344) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 1130533258909286422) (lf 15101206729) (lf 15101206729)) (node (lf 68727329169461) (lf 9002893891570336563214) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 116561319460942) (lf 12282159239) (lf 12282159239)) (node (lf 1548467) (lf 7896026214343152943150) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130517868833275972) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 9002758795676143108132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 7896125307828606435400) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 1153049060304551992) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 864777995108745246) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 1130485979371716622) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 9002839847275296391180) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667109314694) (lf 783720904101576748) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 8265096200508301541416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1044925283906158628) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896983) (lf 7305658332095684329492) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220745) (lf 95668115193886) (lf 1220745) (lf 1220745)) (node (lf 4362575925) (lf 1135002771931119662) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1130533262130511942) (lf 15101305037) (lf 15101305037)) (node (lf 141304358772929) (lf 8781587017975575740452) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 85221681618958) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 1153049061109858372) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 6641602578033813061672) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323533) (lf 1071941932995690510) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 9076842996352382992396) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7379508371979579588652) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1130512369261789222) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280234678) (lf 9003056024455457079316) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14966579343) (lf 109962437656616) (lf 14966579343) (lf 14966579343)) (node (lf 4362592287) (lf 7896107282434980642868) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130538760359821392) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 8560172046994641551398) (lf 3260681) (lf 3260681))) (node (node (lf 57727112241161) (lf 13690847308) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 1130504670667014152) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 9002839845076273135624) (lf 7986798663) (lf 7986798663)) (node (lf 3391835) (lf 1153055658985029712) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 6420223629252828135454) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047094345) (lf 698139315498287116) (lf 7047094345) (lf 7047094345)) (node (lf 128108474212521) (lf 7231763265011608305676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 7822230227550390878248) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1130537656821645332) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 7674593210272011567118) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 1008911880586788928) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 9298059827641410191404) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145634376) (lf 1130531062167699512) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2056427) (lf 8560181045397803286550) (lf 2056427) (lf 2056427))) (node (node (lf 99517413531813) (lf 98967723868206) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 918839882334961728) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 1099009161364930670) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 7674737348549831868472) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7379481342685233922078) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 1130531059214909452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726093) (lf 8707601870102859120652) (lf 15906726093) (lf 15906726093))) (node (node (lf 112161729912970) (lf 878307491728326696) (lf 112161729912970) (lf 112161729912970)) (node (lf 103916265447589) (lf 7896107275837910876200) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1130538756467507222) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 8560226076996030562318) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 139651063988302) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 864786791201767470) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1130533261996294212) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 7674674287159932289060) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 30239724216359) (lf 116560312827956) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 7896161336625625464904) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 1153055657374416952) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 9371846796239801221150) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59929625468997) (lf 1130494775464869902) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438291503) (lf 7674728317161321299980) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1006739465) (lf 819749701120606252) (lf 1006739465) (lf 1006739465)) (node (lf 31339772698647) (lf 9298167911833444024360) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 1071946881670430756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165137297544) (lf 112160789856286) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389107765) (lf 9298167915131978907694) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1130537660177088582) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 8707908128071660404772) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8486322021408760414342) (lf 12885540928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 1130480481410842632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 8560226107782356140102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 7527046293573482151976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 1130538755930636302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936169) (lf 6051198666989325418510) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9297969755648862617644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1130531060959739942) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 1153055654958497812) (lf 7986913385) (lf 7986913385))) (node (node (lf 1843359) (lf 117659019165736) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 8265096207105371308084) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1130533264412213352) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 8707800042780114944038) (lf 3457297) (lf 3457297))) (node (node (lf 31338833158153) (lf 138552156323916) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 1130512367248523272) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 9002893888271801679880) (lf 16577798375) (lf 16577798375)) (node (lf 3375457) (lf 9076897090125446414440) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 756691604051656734) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 1130493675819008012) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 17046683715) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 819747496393097256) (lf 16308920467) (lf 16308920467)) (node (lf 6510223439) (lf 1130494776001740822) (lf 6510223439) (lf 6510223439)) (node (lf 16309182643) (lf 7231952417295469838350) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044239291965446) (lf 109962102161480) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416622761) (lf 8265060173910305767468) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608356753915930) (lf 1130534360702631992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 9003056025554968707094) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229469349) (lf 112161863598126) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1144019866924728384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 140753461534830) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 8560226100085774745656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 8264925058224903012382) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 7305658327697637818380) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154370575) (lf 918841537642201128) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025301) (lf 7822338313941447966760) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 9076861011850404134926) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 1135023667417153620) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 9371810776238875213870) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1130538759554515012) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 9076626836764408348708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120682653817520134) (lf 139650057355316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 1144026463994495052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 6124958618387998687240) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 9002902928456405270596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 13087653934) (lf 4764803079) (lf 4764803079)) (node (lf 7449600047) (lf 1008893184392675358) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 1130511268139532302) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 8707754992490189996044) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435940873) (lf 900814488306475052) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730989123407855654) (lf 7084333445201925619756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1130538757407031332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 9076626827968315326484) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 123155906297886) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 7896026217641687826484) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 140754334302278) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 1153055656032239652) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 138551351017536) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821735768226848834) (lf 1130484879457419272) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 1153049061244076102) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 639043) (lf 13356032135) (lf 13356032135)) (node (lf 4362461229) (lf 6715398561528040243240) (lf 4362461229) (lf 4362461229)) (node (lf 8707854107422429315212) (lf 747682760227078164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709713) (lf 9002677718788222386190) (lf 15906709713) (lf 15906709713))) (node (node (lf 1243039680132456466) (lf 954870335063883822) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1130534359494672422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815033) (lf 8707601875600417259542) (lf 7986815033) (lf 7986815033))) (node (node (lf 303139) (lf 95669054717996) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 9372080995515052818484) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 1108013062084804712) (lf 17248821471) (lf 17248821471)) (node (lf 3211543) (lf 9003056034351061729318) (lf 3211543) (lf 3211543))) (node (node (lf 7046897705) (lf 15033172046) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 1130531058946473992) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 1153030365385375752) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 9076897092324469669996) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 123159664394326) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 1098963530357309448) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1153049057083326472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342520455) (lf 14362001443) (lf 11342520455) (lf 11342520455)) (node (lf 4362444841) (lf 8264925063722461151272) (lf 4362444841) (lf 4362444841)) (node (lf 61028197556295) (lf 1130511268542185492) (lf 61028197556295) (lf 61028197556295)) (node (lf 130857723298000) (lf 6789140487533087719438) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117110136283283) (lf 954870335466537012) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655849) (lf 7822284272944942678060) (lf 3825655849) (lf 3825655849)) (node (lf 6510272585) (lf 882806692436803640) (lf 6510272585) (lf 6510272585)) (node (lf 860217) (lf 7305739397988488773654) (lf 860217) (lf 860217))) (node (node (lf 1466531) (lf 112161729380396) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 7896107283534492270646) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 1099008061853302892) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 7674728341350577111096) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 7084324430306089467934) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 882790748511567884) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020005387) (lf 878297595452440606) (lf 3020005387) (lf 3020005387)) (node (lf 64325255864341) (lf 7379562412976084877352) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 1130517865746268182) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566549) (lf 1153022669206519822) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 1007677) (lf 8264952088618760306734) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 891820488761327684) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 7674593222366639472676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229436549) (lf 138550143057966) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 140753998405750) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 1153035866164822072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 116561319460899) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 9297969747952281223198) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 140754333827084) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906480301) (lf 7674674273965792755724) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911367) (lf 1008913530189774888) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 1008898681950814248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433429) (lf 1130512369127571492) (lf 7852433429) (lf 7852433429)) (node (lf 1135041811574325428) (lf 7674584206371291693076) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237129) (lf 1144037463741677664) (lf 1237129) (lf 1237129)) (node (lf 2056347) (lf 954858784151945262) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1044943975603830854) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002305) (lf 8560181053094384680996) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 100616656707719) (lf 116560447045686) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 9298167936022699835476) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 8559928836122088685576) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 1153035866970128452) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971407) (lf 9371909846634584522782) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 1044920335231418382) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 9076734909961325903884) (lf 17114718383) (lf 17114718383))) (node (node (lf 663561) (lf 107213927071788) (lf 663561) (lf 663561)) (node (lf 135802102669463) (lf 8264925065921484406828) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667543) (lf 882796796832153638) (lf 7986667543) (lf 7986667543)) (node (lf 135805189939383) (lf 8560226080294565445652) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613777399822) (lf 98967321215016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 1071971070926241872) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 9002839861568947552294) (lf 3383707) (lf 3383707))) (node (node (lf 7046766631) (lf 123158724870216) (lf 7046766631) (lf 7046766631)) (node (lf 118210990497927) (lf 747682759421771784) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 7231952413996934955016) (lf 7986864231) (lf 7986864231)) (node (lf 3211609) (lf 9076861048134287851600) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 139653010145376) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028805) (lf 140747891343368) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 6051171644292049518604) (lf 15638257833) (lf 15638257833))) (node (node (lf 13490266249) (lf 15033720928) (lf 13490266249) (lf 13490266249)) (node (lf 1369129474180087848) (lf 7084360464600666636328) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 100948774286038799349235726) (lf 1062934734143586324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 8560027918612425900046) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 963877534855512118) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 7527172396562072010796) (lf 101717107974313) (lf 101717107974313)) (node (lf 794709) (lf 936849887965347896) (lf 794709) (lf 794709)) (node (lf 2072827) (lf 9076626829067826954262) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 123156845821996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9372080996614564446262) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1108015258960576620) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 9002893914660080746552) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 6641611579735509680158) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 936833944040112140) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 6125057699778824273932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 94567463469188) (lf 878296496611885096) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702591025331) (lf 7527172394363048755240) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 1130534358420930582) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 1153029266276384782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 117653516173379) (lf 14429642887) (lf 14429642887)) (node (lf 1548459) (lf 8264961095818015064110) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1044942876092203076) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 1153012775078117412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526037914533249156) (lf 109963242962996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 954873077803106376) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 9076861034940148318264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 8265006123018195828766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 738675560569667598) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 9076626823570268815372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95668115988618) (lf 878297596391964716) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 9298113868637915480104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 1130531060825522212) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523800679) (lf 8560036929110215540756) (lf 8523800679) (lf 8523800679))) (node (node (lf 1515669) (lf 98966650126366) (lf 1515669) (lf 1515669)) (node (lf 4362575917) (lf 1144009971320078382) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1071965573368102982) (lf 16980386013) (lf 16980386013)) (node (lf 17249050849) (lf 9002947946860493013028) (lf 17249050849) (lf 17249050849))) (node (node (lf 6715398561535624495238) (lf 139650191573046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172896167502018) (lf 137999849668635) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 9076861041537218084932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 6715389554328785485864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 1130534357884059662) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960233) (lf 1153049057351761932) (lf 16040960233) (lf 16040960233))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 7527082324569524437036) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 936839992360697894) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 9076843000750429503508) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 105014031999119) (lf 112161460944936) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523358271) (lf 954862082686828596) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 140751448268880) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 8560181054193896308774) (lf 3293449) (lf 3293449))) (node (node (lf 3825541157) (lf 116561923440716) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 882790748243132424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 7305793433487435923464) (lf 7986798631) (lf 7986798631)) (node (lf 3473755) (lf 1153056758496673872) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 6715371534432717832222) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416009) (lf 1130484879725854732) (lf 5436416009) (lf 5436416009)) (node (lf 15638012073) (lf 7305550241306580729868) (lf 15638012073) (lf 15638012073))) (node (node (lf 9597722763) (lf 16912449603) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 8264952085320225423400) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 1130538756333289492) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 8560036925811680657422) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256632915856606773254) (lf 1008913531800387648) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639145) (lf 9371846803936382615596) (lf 12416639145) (lf 12416639145)) (node (lf 778333) (lf 1062950677531951160) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 9002902903167637831702) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552453) (lf 100067235512366) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559225) (lf 9298077853035035983936) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 8560181064089500958776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 783713201815928862) (lf 3020251173) (lf 3020251173)) (node (lf 1044945627757707400) (lf 1062934733606715404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726061) (lf 9076536751577721241612) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828891447050372) (lf 900812289282998307) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859493557) (lf 9298059825442386935848) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 140754333909014) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 1153035863346249742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 963886879429279828) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 7822284274044454305838) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1071964473856475204) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 8560118002699601379364) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88858040197222780681601030) (lf 117659824472116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 9298113886230101524552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 9002641686692668473352) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 1153056756886061112) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 13087637548) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 8265060166213724373022) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 828747553117241358) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 8560172032700990390284) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 122893) (lf 864785697394393132) (lf 122893) (lf 122893)) (node (lf 65424767508519) (lf 9371954888128416448552) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 1130534359360454692) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 65428660084791) (lf 7674674278363839266836) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269787) (lf 10603839518) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9371954891426951331886) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1107994370387132486) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 9003056033251550101540) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 116561118134336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 698136016694919176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 9002749773083725561864) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 9002947965552190685254) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 13691543628) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 774711500119310376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 140754333843470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040927441) (lf 6789068429939049660430) (lf 16040927441) (lf 16040927441))) (node (node (lf 7748434236364146507923) (lf 900827139535339566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9371756731943835041836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1062940781927301158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974965) (lf 7305649325995941199894) (lf 974965) (lf 974965))) (node (node (lf 15101075615) (lf 123156577386536) (lf 15101075615) (lf 15101075615)) (node (lf 8523341871) (lf 8265105214304626065460) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1071984265065775208) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 8781587019075087368230) (lf 3195157) (lf 3195157))) (node (node (lf 57728185999397) (lf 139651667968076) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528773) (lf 936833943771676680) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 1153029265873731592) (lf 15638257863) (lf 15638257863)) (node (lf 3408225) (lf 1153055660595642472) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 7822176178857304195102) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 747682759690207244) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 9076437672385918910476) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 17047249022) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 7822239234749645635624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 828747553654112278) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 7674674275065304383502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279781031942) (lf 109964249645128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526441) (lf 9298077842039919706156) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 1130537659237564472) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 9076861016248450646038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905424130181) (lf 11677581358) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 7896161332227578953792) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 140754334629998) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 8707800052675719594040) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 9297942726354516951070) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1130537656284774412) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 7674593209172499939340) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301854223) (lf 92364211552291) (lf 5301854223) (lf 5301854223)) (node (lf 103915996881045) (lf 7896125290236420390952) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 1130504672546062372) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 1153052356020912142) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551422750854) (lf 1008923977362178134) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 900815588220796974) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 140750642962500) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 7305793448880598712356) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 9298113888429124780108) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 6789041405042750504968) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 1153030369411907652) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 12080021539) (lf 1543626759) (lf 1543626759)) (node (lf 7449468943) (lf 1134993975838097438) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082829) (lf 891797947900542990) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718443) (lf 1153030365653811212) (lf 17114718443) (lf 17114718443))) (node (node (lf 663567) (lf 900827139401121836) (lf 663567) (lf 663567)) (node (lf 93696104730989123407855638) (lf 7379481350381815316524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 140748495478820) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805995245751) (lf 1153022669609173012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 138549069316126) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1044949473161969744) (lf 6510338079) (lf 6510338079)) (node (lf 3260675) (lf 7231952430489609371686) (lf 3260675) (lf 3260675))) (node (node (lf 22542605918217) (lf 139650862661696) (lf 22542605918217) (lf 22542605918217)) (node (lf 98530627489893313900199942) (lf 698140414741495816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 7674593206973476683784) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 9076861042636729712710) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 1597518) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385069) (lf 7084333443002902364200) (lf 385069) (lf 385069)) (node (lf 8707854109071898083468) (lf 1130494775867523092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919761) (lf 6051207674188580175886) (lf 17248919761) (lf 17248919761))) (node (node (lf 10182981059645083369476) (lf 1008913530592428078) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 8264961094718503436332) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1130537658029604902) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974905) (lf 6789149499130388987926) (lf 974905) (lf 974905))) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 864791189248278582) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 1130538761970434152) (lf 15101305041) (lf 15101305041)) (node (lf 3277079) (lf 1153049059096592422) (lf 3277079) (lf 3277079))) (node (node (lf 7046766601) (lf 16912449614) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 1062934733338279944) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015)) (node (lf 3539297) (lf 1153056760375722092) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p35322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4582378c031077645842608f4f0b921bc28c2c17f0be206f28c1c5f92151460630d865aa2ff09640dd517d874205fc2f881bd07c60b4c27086eea2f7095c06951798fa245b40dd5177874217b427183e2a2eb013c0aa51738f9220a48b8c769010945be82987caa2db1fcc3d0516b8a5611d28b4c5a50cd9459e86a8806a2cb00b40a08ec6a2c7096c0dd5161873e170426183baa2bf036c746816921b7036c86d514f874205843e7876d07be021405f914f21b7441474644ff8752108486d44fd89fa14a427f507380fa41ca8aec4b509f5456e34985d50b5d45660a68ec6a2af13141dd5155a296046a400c3a71001454e0239108a2a30b6c89d514f805e00ac719514d87420f8c08c914ba25e1f3a8a4c5ed09d20f8a8a3c80d228b02148a1c7f30edd0bee300807107dd0be617c833505f5450601f9118a27f172430c513d8d7a0a5c360513b82fe44da89cc17f03d243ce0dd90f3010944de2f2806503790fa61d483e8a26b05fc07682d5037a44ce08d91318f3e44be40e877e85a301dc1f642cd85a20cb4166512d82b21c342ae83790e5e403c0b2505180fa414257ac12b0ae613ea363c6c716d20d5c57546c786a20d341a78af48d831b1c2cb86c097431aa43558ba0a25717640d844cd899a14ea894c097015d449e34986bea24b1a4c2ea86bea24719b4343511f87060bca7f1c5ad004d3a868918ea09d47447c7f191249c9b39ac72487011c993a8675087011d45449688f8f9ca2471c1c3828eb89fc71c147f151218f5e203a735c7070e0a39aa0c7c17d006a08fc0c7511f8e0e1c047d1511d8d26443a88dc0970191446604b80b281df03bc04b8026a22f1c4438787548de31a4c36146ed8dda167c37851158306075e30181d6a0d30df48345113819a08a404b8252a2230e9c2a5854d07ad1eb642283290f761eb2413c2df107e1ea641387a8a21f17ec39a86eaa21b093412a82290161442e37586e905e213e2884c0970161441e0af80b0896f12dc34f5105812e032a881c1850452009a880c2d7037943fe00c85aea1fb17c41f0c3a107c143ee38087071f6543e61d0806907c543de1498348a1eb060c2ff85aea1e703443b450f1866214ea877c0e501ce36e23c8c79121db20ac3b550eb90161e9641287a4a1d3182c0dd90e781a2201a3f1d0d50fc543963e488290ed1427e00b909ea1c710641ff8bf4a1c3089c13750df9a3e0a8c64a50dd8d4e325286dc04507a943662d787130d3214ea0c9c17d2096064a86bc39f07710f761d083dca1ab20a43e44a9b85ae2a6a869c17d031d1c6638587188d2b1c4c34a50d1873e16dc20583b88d2b1a5429d50cf844e027406450cd8d721c92865c12b0ae605c205cc575071a1cfa05ac0b5001a02e2864c551077e11da863c7110ae21b9439e50c582b20dd40618166a1871ad435785aea1830d5c317871c8f6f1fec3fe87b68e9b15bc388874d217f0e0439f47278aaa1c9a85ec70f0e4a1c9c34985cf0b5d42ee0c080430bae0aec10781aea173013c1e850b7897a009400b84fb09f218041f6475d803a005c2b980ca8eb700243ae875aa16b188c223445f8136117c05950af80f642ba859c5790e6242c641c87f4a15f0ea427a860107e142b61c58740a157172c1e750a983060b8c10581d4a14f16e40c744cf870e1cea265c4cb099e14ea852c57702f5428e2fc81d4a143027413180c8a13f0074065509d85360d227f2c55108f53e967f28f9d0df63e927f2c7070dfe3f923a0c7110e81426e1d3818100a2009a84cc4b50a750b0615982c10691425e2e8846f079d425620f8798a127174423783d6a12320ac3bb48179052205a847c35902f542366378c6d0a75422e8438808a113176402883d28f8b1fcc3e2508790561e42842c169019d420e34986eea103108c3ccc5f720f503c607883488ec31d843cc40a382be028a3f4c81d0fd141fe04f80caa0fb0ea41f5507b87520fb283cc60504e141ce1d49072a0db065c0134783a0da1e0a83bc65104e941d624788418ec61e223b3c7670f051f7e42087dea0e718141f650718c060752837c18303ad41b641d87f4a0d704140858026a0d3089c13a50678aa2135a832c3a907e1418e8278578a0c30ea482fc60507e141760c1860503ad416e25a84dc8fb720ec3ed4779903a1de2409c8251025416634986bca0af153c1b090558e1e1c9a829c82b0f7d414630281d48ec71d8c3ef47678ece1fd42bc504f905e1fda826c96102e6277a825c7c50fe61e5a824c35b205d411e3df882b0fcd1cee388873aa08b1efc4158808a087056c0af80caa0831aa41aa871aa07f089c138503d844e192c0cc824ca077164c37550398bf61baa81bc10f079a137a81ac839105940ce17e833d04f140c60c28187069140be1138250a05b110c29d502b865e09c2814c70f06c61934394502780d6024400680caa04b40641c85023832a0d7c12547a790621e9a810c3ab075a14ea80fc0ad0342094a80ec2932037089c1af8348a03320bc3d948018baa0f523dcc78f01a320a43cd40cf819e005406847658eca1ee23acc75910021642420c8231081405e25a84d8a02b066c10e482f906220ba809c7b1202320ec3c1500f90861e2e3fe878a907320ec41c500d86be0932805c591100e20a44005009907220ec3d850078ab615e2802c44108e9400e31383430a75) (ReplayFast.packedGroup 6 0x46a634986e889bf466c0a484df1e4e466c02a8ef91ba63d142f883a109ca0f8c3e488290ed2053c763802d03ca02128d3c0db1ba5466e7a2919b00de01b402a8f270be23cd477c83a109ca0f8c3e887f30f42078c0ea50a989ca42a28d2c5e909160f828cdcf45233601e4097812d1e4e3cd46e981e921b63d442fa86ef0d261c147a750a9874242a226fc4df1ba5466e77c8dd31e6a3d141d0805509ca137c79390a983d217c48cd81d489bf01d48e341d585aa4612003cf49000e374c8cf80071ba63d240a981471e6a3d140ea808f1df2137c2728067085a3d041d090a922b1137e16982d509bd42a68d2858c83ab453c79a90a90122010476380451e82004403383a109ca075479385f103c644d20eac5f903aa186416985b10b1942a603390a8a33f0ea42fb842707d9428e0c1905089bf3c9c0c190a289b7136c29084dea1b701a486d43d5874e0f528cdd16d07c5463e298852b09ed457e19e826ea1530e840ec820d1e4e05fc2f882d5215206f28a7c1471df142a63d187af0fa6425627283e28f7f165c374477b8bf208343bbc42d233d163601d84c501da0eec08d811d8f7a045e414877a800f3d2408b811d000e16340ec87768b1b46c42c685870f7e3c9c02d80850ede1fcc3d081bb231e3d2c2de90948f7f082c3bbd1a1234d045e79a81fb2336045c8af8ef8822f001c08e91b100b202143b5876f10561fcc3df87770f4242a479381170dfe3d42854c58d0b0e0ede16a81bc822f036c746811d236217dc1d480070b62162c6658cc90306045c7a085bd0b823d2c7a786930b5e42a476384c501da0edc07f8449054202d431c86bea153036c7468047235e18ec89446f1874e012c8de411d9e8a1bc40ec805d03f6079406d80e11e6a3c9c7468e33030617e485481d51df20b9408e8f50a1b745dc8b691008de33d1402e80070b62161c04080db01c23a3471980970de23cd48a78f27030617e410590a921b618628a7c0e11c66036c746809700ba161c8da91b88de3001c7a280db1d1a0384719809700ba16c42c380810dfe3d442fa914f1e4e060c37881d50c320bc486dc4331df20e9c02584e521b6009c0b080eb22991bc62fc805d0b62332c664861723523d0401885c10de20212880c17f2201001e003919b81c238ca041c61b0c61001e00380832335462634d8348877303b408d40838bf2060c00381d903aa0b4c04181fb01b63cd474690a905ca025c77c8f51023a3d141d483b909ce1ef4414877b023603ac07691ad004d04762fc818303b2075416991c509d21f3c40e877f023a05848824007800e016402b80e11df23a348e18e32800f001c7a29189236317dc1d491b0a38f036c7465189810a001c7a2876b10561efc1dcc5f707520ee48c451658b42168c013400780ba001c7a891c71e4e472c77c9165239146d60bf876f0fe61e848da51c9800e01748e48084a3970e8416d9149230a45b68b687d0a3933d443b887af0fa645f28e3c0071ea2060c02e8ccb1992036c0708e8d1c66025c8e287c910521da48e38029006200b47a08ec7074e46bc013847108c603cc29d816d21b5471e02e8084a38b0e848a48ef9238705a488251c18f7e20ac8dfc76b010946f623983d2a3770164042519181c238cc018802d1e823b1c23991ae800f464400350f388e2118c29d4007a1e63d141d485f5000e46c601891888b1f13ac29d4007a1e63d140038f2700b646c42c78084a3633c9c02d8081042e468404291b11e8143ce00390f31e4d46e60a78085005a3b1a879c0db01c23a34719914f21e63cd28c6c75d0a75453e0708e3301b63a348a785f100b646dc12b9138a29f000c8a791651df1453e2f8805b05aa139408d914d0efe20748a750f3a1e600b48c650f38be2016c0bf91b704ae43ca8dbc097019946d60dd91b384ae03328d6c0471d8d001e00391ad1e8946c63b5882b0f7e0ee28d6cccb1992036c0708e8d1c66045c7a0803107721efc415876b010a01648578ef8877300c41cf80e11c660ee41dd8449098a46bc76341178b96107c8d4400783063d2c2fa83a100ba46b40e981d505a60bc477c8007010a000c272811b0efe20743e783e30bd2036c7a6826b1d19001e12b805d074217d43b587710ed220ac3d7882910061f4c410877b01b603847468e3304d63d3430d85e90cb60f8c39584e1220a1ba40b0868f022e001c2c851af808e036c8848e8ca35b01741d08ccb1992036c0708e8d1c66025c309861723523d0401880850ed620ac3df83b9077611242628ec72357011c05851a9812e060c1d3804b07a60f54013847108c612e429d816d0195469e7a091a58b7a46447a5517d80ba45da175c2eb05de0d22378cf4f0d26162c2c387710ede1ebc3f987d30f420f8c8be84e109ca1bc479351a38306075284ad0951e8146862fb841f233f172c30c519d8fa219743f9881ea3370794793519982fe016c880c5ef2201465e12d865ca32b0b940ea518f8cde463a8c9c6930e3e1af28c8c67b1ea51bc637782f11df1163e3b5882b0f7e163c3cc841f1e820e7c01883bb098a1bc47638f5105b6051477c518f84b63d32378c39f0de1163e02d817f0ed61dbc41587f30f7e1e840de858f0bde3d443cc841f1e821bc601883bb22c213143788f4f057a3b1a8c6c14f1d8d462e1178348a3133d0420f83eca1db43b43df51878062)) (q (ReplayFast.packedGroup 6 0x6ea898c1fd03c63ca2885c5ff03a53cfe20483fd1e7d43363bc8008a18310541fe8f4687df18141f750a98bee0fba853c60322154106033914ca06f016c89c4f278bca3c9a7a0c5b31e81118e2f48462a00701a48994f5380d242a241dc715200520c61d391309053016c8bf4823874e456a402c06923951ff61d0914883ab01a40ea47fb82fa429a3f9c70b21811fc638790cc8fdf154481b416782b2059a0c6c17d031906460be8190876b0e7c1da43bd873e0ef20b2c15902c9058e0ac8162837f05fc0df41b782fe06da1f1c3a107c506ee0bf81ba837305fc0dc47338e1a1cca397c70d0e5d1cb6386872c8fdb1c2c820471b8e161c6a1efc3a107bd1c76385871c8e631c3439847bb881e3d4a3c6c7bb0f191f663fe87fa8f5f1ff43ec47718f5e1dc23e8c7f30fa11e063f987808faf208c3eb477590461dd23afc8310ebd0ca641883288fab20c43ea47ab90761eaa3abc8290ead164640285908a3b1fc428e47eb8fde14723d5c7eb0a391d7e3f6851c86531eac19440098ebe00223abc757001145e62f8806909060f828b3c0632349458e034918485f70ea417d5157880a45f2168c3a905a144ae0c0912a896f1c4c25b418f8b7e063a87ec06921f9432e0ad90caa16b0eac85a47278e1e1c9a862c569218942e61d390b8a17f1c4485f5097874e425a849c3a7212542ae1d390aaa14301d485040f782ba03da34fc7130d3d08ce0c282328e731c4439c473d8e221cf239fc7110e7d074e0c181d283a3060c0e844478756111a0d8c181036106be0c081ae835706040d541ad830206b20e7c183039d0f461d383d087af0e9c1eb46278e2a189a392c70f0e491c8e38787228e431c3c39043ef87520fba14fc187053d06a60c081a882e3056c0b847298e1e1ca21e9c3a707a50f3e1d383ce9d1b01e4746482b8c0220aa89dc0792305431e1c390c681731c4405c505d80fa4172844c3a7211140a62aa9028a26f018c0348e84a26311a41e95121867a0cdc17a50e9896a13da12ac121004d093e127832f04a94256210907aa0e301940bf83b9226244da407c40f101d4146300907a87d701c41d484e107d54076038907a9ea700ec4074f2783ce3c9a7a8c0711e9f17f483d46f18ba21bc27a6c38320393d2e0b480c89e8b01bc10488188f471ebc3d14f4183fa182a1dbc1eb076d3cd6221847a9e4f05fc12d90e89df3439c3054ec79e6a054c0034e8d83060bc48384dd3a2ce182a664c75b0f9520860c182e50c06074240cc1831991203e1cf85b722ad1e6e01880848edf0e8484a476d803a0442079c0f30a75133626884cc8cb713241ddc39f077506f60bf81bc876f05fc2f283b688e30d841a4446382fe4694130917883af01e40c182f103ad0fb62e79192800f374c00383ed09c211c47a28f3508c6196c77c84f52321196e00381ff09c211c47a290511e4e448420d91b9000e17940bf81ff0ede1fcc3d0913b03764544169825b1ea23d343808f4f223a3d4a231cf351ba60fb427084711e8a001c304821b08c63be427a9191000d118e003841b03fe016432d905f010a118c763465b800e464427084711e8a01f400381ff08361dc43d7876d20ba095c410880f0c0a001c3808f4f1ea61a4c88786eb1e9a1cac2ef865b0b12182a3b6d195000d118e23180311e8111c6003841b0742178c02e876d07c50fb66e984711e6a20641f643f183063d2a1f6d121000e106c0ff90511e4e17941f887a30f361ebc414880f07d90fc600385e5075207fc746916307e14146003818320a2465617291918df63d4240cc4710752001c30488190435417e0168084903301f482f4471800e374c20d81ff0c123d1421c85e300ba3cd440c8f27043605fc55a84e509c63be47a882e723223b1c01680850ee21dbc3d787f3101e1e840dd825b1e9a17ec238481980ba001c2f1841b03fe4644763802d010a1db43b891770f5e3d444078818a323017400385e30742106c0a2876d212a3be279ac0070e0e3cd28b1c6050bfa3c9c7a68f4982fe458a746c00700fa01dc7938f491d19448602d912103063c9a8c6c18305ca4142890c05b00b23c9c77c8f4b85c641427a4c5e522fd38ce03b9064999716dc2ef860a9993180c8ca48198c060b94238d0830c1616d47a74463809e0e9c0c18ccb1992036c0708e8d1c6601d404b91af004e11c423180f323191f2689087708edb001c20385e303fe1f443e487f3105220341f6c769010a46447a585b30c15001e7a4876d0bee0ea400383f310320fb46e9458f89e2163a8a7c3a9234d20ae1d4807b09ea0fba40cc76d229e01dc8e348038cba164440c882b100544d60329134a37b154426c43ed80e20fb28d3c3f307d9453e3b6800707e61e647a450b38aba42ca412c4d102a920761bd82f68eff186c32e476d9e8a001c7a4914f080a0fdc3b68dd31e823c9c10a877702fe01a42f885f30bea052c0a88f4d1ea23be476384e301da0b6c08d877f103a1e7c12d81be9037209440d519b847a16f422b8082a2b30074069513385b613a48999184a29f3d140038f350eda3c9c2028dd3229e078c2f8806909ca44d48ac476d800e3d2420283f71ba61dec7a044df8efe20743b64007800e137c03b8e8d00e2469a26fc0071e92466c0a984dea36b03b48d8c4c5007603fa26fcf4909be001a8d6c35f059d45fe0bf81e522fd) (q (ReplayFast.packedGroup 6 0x3fc42138e31215202447c084e103b2085412c8faf05aa06dc3cf912f077247ea1dbcf1f02363af41f58e71007e0edc7458f8100de38c40488ff10412442a745c4e500be00fc12c85f11d163fc48b787d30f46075479f516f89ca0f8c8d983f722673f9c7e785cb10613a2e2f8840303ce44cc1f143b787e63c7c2728ebd00be0edc7f885e307c61f2c8298e8b1fce10ac7e787bb23f53a2e06f8ebc876f3af421780df1fcd046e1f58e71007e3c7c035811b01220fcc7458f8100ca0edc7ef84e50be20f8c3e587d320a61e8c0ea8faf02a23bcc076904102c2446c12b81bb03b648447ad8ff1217610b47fe91d51f9d0ede1f98421084e3f3c7f881e7076d3a2e03583eb1ce200fc08d809703063a2c7ef83a90c0a428c01381d307060a640a982f69d1701ac08d8e851ff60fac738803f01220fcc78f8d911b1a019c27285e907c61f2c3e89053101a3a2c7f8842d241a3f3c7ad85c5007a435c22491089d1701ac304921123061a1c9028fce82370fac7388f1f02363a2c7c08209041a485a745c3f3243a3d6c0ec8e8b1fbe10842138fcf1fe217948d24e8b80ca076404b806b09ca17c41f187d30f463a2a08dc3eb1ce23cfc035803f03b2025c78f87071fe23ffc1068f8100ca0b548b7879f0f4244bc3e886751ff617ac08d86811fce46cc83d8fdea36713941fe83e2823716842d185f7004e3f7c07584e5023545be8d981b687d73c7c06b8ebd22de484c0ec91f91f9e01140a9814d1f5e3bcc076803324320fac7ad82a3031a1e543bc80ff0982131c1ea85d51ff90fae0a68ef302a63ebc0ec820504263e047f885e523e644d41f58fdea43308e490c51f9a42601ac01b91f9243608e47ad921d841e084c90bd2171f5d486e0ec8153029a3ebc77984c5242a48667ad8213242f1c1c7f852158b8a434c82583baa42701ac0528091008a010c7e78f5b049e08e48fc8a7303de3cfa8fcc409081e0fdc7f391f91fe145be06b8ebd00d63c7c047916ea42307f40f98faf1eb642ec907c7011ff945be1f980e51fce1094902842f029a3f7c7e78ff11de6019c27280370bc645bc407520d8bf21734905d1a303a606bc7a681aca41317640d75207866e0942902c04508560242901c5d90359467e038919e999303b404a8033074233243b75201808606a2866c03b073e03b486691b4a3ff01c43cc51fd80e2109c04851fb829a3bca8fcd0811fbd47de3bc8794a3eb0bfc17c82d5154147ce2f88153028e05347d78f1f239a3bca8d2c03d0b72182c4049053210e435c8698449046a4502059d0d321ae08d405943b78bca460c404880720a603443dd8ef302a2050c7d783b71e3d456e0a9910b8e0e3eba873c5e521cd3cfe0a98fae9d2717940f681ba88ff016c0f6905e88f311e4291847e9d2317c4034825b0902456a747c5f100d20344745d1b303753a2632386869d0f09ac2ff906e9d0b09ac8854e7fa34a45e273ac4bf0d3603da3bdce8500de3cfc3bd90611d151dee79f8e850ef60fcc0478e891d2217a40a38e7f00ce13943b787cf225e01bc0a681531cea3a1c1dc82d305b2468c3018e929d13023c1d0806f07e617fc8d182d3029a051c73a8e7f00ce13941dc912f0f9e1dbc2c385e30b1a3a3c2168e888edf019c3b751f185260b1a8f7c60303a547b614d84b6a3d708bc2d751e381ee009a89bc25f0cb93a1679f81471cfe3a143bd91eb1d1617c489b83f309ca0f8c3e987a323c607560f181d4a3d70fcc21384211d1e3a242f281e72306202482987bb029a39d28f4c4c100760eea868c44f21a1479e2a78720a3cb17441eb51e382a63a1a8f0c5fd20c90ede03283b6a3bf152c26b514980c24522873d0e7230902ce22480b2a3bb153423a51db820e03da8bcc03722f147662e083baa3af06f48b683e2a34f09640dd514b86560bf2898c0450b960f4a860c5f50c311dee8d391310ef600fc0a390c11e7e39fc74584e500ce05340a98e751c623a1c74282d50be20ee48a583e2a3ab00ec8b050c19e7e430474751cd89ca44d28cac7cf225e0ee28bfc4c5232544c67638f3f239a01c4854917e9e7f037c7634f21969204545954e31841a01bc0484e298bea46a25d6d1311e6e079c790477b8ef6051c7638f3f1c52383c7448e7f08a238c474584e5175a053473a84c5232a2ed28b7d16f07c538c603890a91c623a3a8cac55109ae14c423b4f3f9e7e01c485491948ef7051c7148e7f21823a3c8e48e8b09ca05340a98e751d0e1dec74291d18be2078c89a50c182a61c1c7434e3185f61bec7494e29a182051c7638e31090638a45d84e31a3a247247188ec6a3a70f4c1e885d509b147460a991a72182051c76391d109063d1c3838f32a3a32ec47188e2981b2139471451cf89a620028d3c07120f9430676390c1234e47248e6c3fd1d15472603890a8a34f472403891a6a39717d43bb51c9a18242a48d351c78dde1ba41c291c58aea05c2801c0ed2005469e76383fd1c63036471850c19d8e469c03890c0a373110c05151af998a331c29d5033870640ca8d3cec720fa43028d2d0452305439e8739182a32b10542048f42a327460c2db803b1012414c1dd51918bc60f828c2c06104b217940dd51838b6e182a8bfc4151d1d45f68b69162a2f31144868515ba26643f28a6c5d107a545268bc85f104b244ca89cc48309023a42899c7d30f46) (ReplayFast.packedGroup 6 0x46c7049041004a0fcc7a78fdf080e10049308ff0804b05bc77992551ffa046c70480b3248a3a147c0805b004a3f7c8208f4f1b221c047f84d91a432046c704841f1f9e189601882c1a38245820b7c0b302de3f3c89b811b1c1202cc9228e851f02016c90c826d805a417c876880e82df41040128fdf01663d3c02885d9083e06bc7f887011ffa0aec8854025a08202cc9228e851f02046c70482c11fe217348eb8ef3005a3d2c012816f05760ad47fe826d035a18948ec8fcf074e426c881809704a1189608d8e09005a016c90c91c084db046c704802d24324914006805104da3f3a0b7c11b1c12475c779802d05823fc42e683d9208202cc9228e851f0248640d7800d00a23f3c0b78ffd04db48c48ec416f816617cc08d913f01eb19dc21940259e96046c70491d71de600b41608ff10b9a02cc2f992451d0a3e042f890410302016c90c8d911b1a003c0d782ad05760ad401292691e3d0096012801d01ea1a7c2d78625069209b40b780d29e97046c70491d71de600b405992451d0a3e042f890411f5e499481b8257241e00747a5520f816649147428f810be2046c704805b23ae3bcc0169219010a1da486a83e309c203448b182d324ca41040b4813ea3b313248ec51d785823fc4026925524863ff43828fae8cb7138416991d685830b047799255241d0b0616080b3248a3a147c085f10236382402d9219005a02143b587692286034440681bb04ae196c15d8ffd0b6a182a32dc11b1c1200b4829865b208249140d7800d01990b0605992451d0a3e042f890410236382402d92191b2236347d7926524a23bcc0168085206e1dac3b4825720a6034486a865b22c60f8c16984e10e063ff4933801d058205bc09f52679e964912160c00d013a0b040d75251a4aa49423f5c7630fd5410605992451d0a3e0403b8fdf0be2046c704805b243201cc78f8fff1fe2101c93387a10376095c067816124d6000c2729040a4d7046c70484070be2016c90c9269810a1da486a876ea4cf1f443b75265816649147428f811e3e046c7048f531f5d3a1603a8e84a4c701240d6418d854606326c5c5d91b15498633b8fe69fff3ffc059525f809a490a92ec34924b71a5c14f52598bb20144905465b8b6217642eb865b1f9d495e03c82e32345495602685d7058a06ba929c04b07a149463818ffca49f13cc83240358b7200d2915c5d900a20f5a8fbc09b216944de7f88fff8cea3ffa119c625046544ce2d285950d8541862dc85df0f3e00d27fdc05b1e910fc610183f0816702cc9158e709b1701441ea40b381663fc408d8e090836362a75ed1f70321362e08d8e091b16015402c80571e3e470c75e4d8b81663fc46c58f5b0b72493c7fd85df2432046c8a38e089b17493c90c811b1c12418475e8057010a418475e8d8b1fbe3fec0598ff10bbe48643b49143102e20348c1860b1f9e16242d89137249a12147f35061809206049278d8b1fbe0ea40598ff12432046c704809700ee009c075910502c24184042876901a2045c89984e10266046478f50618236382402c805b1e3e3e040999060a26701dc08d8e09019a419412b86052265493e6c58fdf0166046c704802f00623d6c7e785d90d0e493620e88309b17046c704805d1ff602cc7f885df2432362c014804b1f9e16dc8a3d1470c1544ce7498f809b17046c704805d1ff648646c58ebd22ce1f4c3b88085016644cc34352478b6e491a899c0b31fe2046c704802f006200b47ad8fcf1de6176423483d71ba7134c9074d8b812e046c7048d8b00623f3c058846901ce3f9a6c5c0971b163f3c6e98fe708d202c26e9c11b1c1201747fd80b31fe2177c90c848122e60f826c7c5df0902374a6c5c11b1c12017490c91c101663fc42db811b1c1201740528ffb0bbe48646c58d8f010a1da486a83e107c6121c2448481248d02ce08d8e0901ce3f9c0708e7124923f3c018924524523f7c8999219016601240238f5b1de617141db811b1c1200c4899805d238102ce08d8e0901ce3f9c0708e7124923f3c018924524523f7c899805d243202cc042524b8b8a435c8698449046a4462059c11b1c12039c7f380e11ce249247e78031248a48a47ef913300ba025c90c8ffb1b2236343b5876920a6421c0688f491f0201d49068f5b0b8a02ca924c5cb085220c28e7c04f239d20c60258830a48f0eec86b85450962116c3eb87eaa41b081c90652278b96489a7a4c5eb1e91491608d8e0901b63af2921c2110b9a490615c81aea4770a9491d523f80f61e6291ec5c521ad48a62fb9228a477170c0c8523981a243540dd876f04ae421478f5237821a0b2a91ac4410c4d48ce14982f6a4633a3c3de51f7a3ee03fa917c4c5242944ce08d8e0922660fec0258fcea45b01cc7a5522b82360384704522988460b4232dc65b1ff9489e20f83d2a44b18140e95133823638241f9840107f644ca90cc11b1c1207fc9118ff124323f9a911c11b01ce3822910c3ff0c15374e6e983e0a43f435c90ed0450c15486e03580971d1d48663408ffe806b00d411c90d2a42700ec1518190a423019416a81bca3f7175c0d751f985260e0c17b51f38a3e13ea8d2c59320f545be1af902ea2b7043480b4f3f824a03da745c5cd03591e7e84388090c150fae03485f11e910ede26283ba8237051c78f83eb1ce200fc08d8ebd00be0edc7ef807122b6)))) (q (q (ReplayFast.packedGroup 6 0xd0c19c904304de304c48082590c5e23e2480cc1f06860cc419c852704de304c12c867920aa24028d3c1ad0302166401348e386620d0c12892e7089a469c293853908fa410c47148e786da0e42472c8e508a6113c61348e5985e115c69548e38686057419c815f02b609bc97188a5004e239445192f111c122960ad88e711c62294978c0c318b6115c60951a786620d0c128815d02be0e9c4298026a2f745ec0ed81f117cd45ee65c81e517c52f465e881f303ce32e25e8cccd03b633ca226c15d02be30dc22680270302334411c83310686094442945618842107c10d444d86620d0c12892e719ee30dc328815f02b60e9c1d48d331a9600dc2f88069089a334411c85c503b6434c2b0878e889b16640d6844d1ae6084c978456181a2469c8bd444d83b233dc1d48d4b00d217c41d38d33006e2f441a1815706720fe42db92f50f8a1f441dd90d722f20f841f18545089a12c42b0875f0fba124405d825904de217297ac0690be2057c0ad87a1230a45ee0dd917b18d54b9e0ae815f0306009c2cc92e7186e4bac66881ad25e70814978c0e117fd4bae11c8856a5cf149c29c83a708fa0ea48a3823b0b7e238c9738c27185600f49758c330bc60fe4977c1f325db1e7c3fd52eb8a4e14e41d3847d0476238c9738c27089e19dc61752e7874e115c22992e71a554ba633b8d2ea5cf0e9c33c8d3ea28f16641d483a7228e08f442b5147984e30ac60d85bd035a0764102820717a630cc018841300ba178c8a352e5987630dc2d98331068609440ae833902be307c138825b25c608ec60d81812136009c61383a9185601a41fc8f26a5c705740af88cf119a009a970c23b18354b7e0218bd325bb057c0ad80db0196304a96dd04318254b660e3821e8fe3154c1b087f0a5af181403e925883570aec0d552d583820c5c10f52d3821a0c740aa52d18cca41ea967c6350c7e16ba966c5d10b9e1352965c543204a1c723dac7a90f694b2638a92c78c4614ea962c185030609ba09cc4a9078610ea099c1330272009a961c4a90c86155425a83bf2566135480290c2a58312d426b52bf845a09d295ec63d0c6616ba95dc6b10d6e16ba95cc59f0b261b0a95bc43b086617dc83252b58c8611f27f3c3731fcd4ace30692b187ca10c2957c5310a5613ea528c55d0abe2942956cfc11bfe0fec7ea52ab8c3e111a954c0770a0109de18b81c7042d09ce13b833704e54a9e3218474a54b070417c52a38e924a7e333929ea5231b9494852a1838244868908270a53f0e2c39f529d8d521aac5db529b8c06074294cc5430fd94a5e25e80f6a52b0d7482a52938a4213ea948c13105ed1cc61bc856b0e614a3e2b890bea51b174c0d6528b857a1afa3d6c70d0da60a443d6872ea0ef02ec83b52898ba606aa943c1c104e14a160d585d70ba61ca27f3c55d1fcd1fce2a487f2a507070c013445b887e116a940c1cb223d49fe32086370b5d49462b19250a4fb0dbc397527b86aa1ab438d526186c6498293cc227071609d293bc52b08f549d62e883d4a4e7071c17952718ad63fc2937c53108f549b60d982dc8f0f1ea43c352618a9e4982935c5d507a549a62ff81d0a4cf199c1c5827100ea09d2932c4b901ed49863a7920ea4a31b44397524b849649162e981aea487065491c871f049948e60ca82c8a46312d427c52238fda26ba90cc075004d485e0438220a41f191482a4841908212428ecc3790e5e475e8078166a39318041f451c18cae1cc28b8c82f0fd91f7e39887df0921456619e824ca26f0cdc126510b8a8e1a9c38d50e58ace3fc2825d0891cb1410681a871a9fff0df413a4ffd8db21cba7f8c3731fcf1b4c3974fdf8c0240723d7c7af10693f3e2eb81aa9f5f111c29d483390661f5c22d4f8189b21354027914c9eb701340d44f4b82261b2417b4f1f838209ba779c5cd035539c602d84050be2021487283e288e307bc2384e098b9a374e02181ac8b17109c8e44471807a48ec82591608237011c08840259ffe009208bc5f1037502ce36186bd052611c2012c11b1c123fc47a58f5b004a016402d805d1e3e3e047ef83f1221500967f88dd31fbe39c47798f4b1eb602cc2fe924500ee453c08d8e09005a3f9c8a1880d0ed2045c068876b20ca138401292190e0e3ebc1018f8102fe1794749860b04ae162c0a48f1f01da04643ad81610126034a738cff1029e442a6e9cf4b1eb63fc408d8e0907b23ff40148031005a00ac7e78ef31ce217646e983d5245611a421c4ffd823638247f884070bc63f9c3b490d50ede3ff2743c0751d0d3ff67f885e3023638242038fe70ed243541f184e101a248649228f1f1ffa3e048b18e9305a6095c0b4807322b204fa7fecf4b1eb6009410192169fcf486408d80851c113d2e0129245023606247a5807504353d2e08d8e091ffa046c0c48025248a02cc04b821b04d603320b7c5b90c15009605992451e9636440b7811b1c1200947ad802f1d0a3e0402d921924463f9c914841d1fe23f3c1368ef32082095c749879d01c2414c8438e71008e492a820d2451e9601dc08d8e09019a025c7fec0e11ce13d2e7ef80b3248a05bc08d8e09004a3d6c0178e851f02016c90c9171016649147428f810be205bc08d8e0900b6486491c416fa48a02cc08d8e0907e636447ef840702de3fc26c8c0771e9d05be059811b1c12100493040258166) (ReplayFast.packedGroup 6 0x33ec020818103062f444274041997a0cc41a1871f15c6010c125883b0c6201046ce8c150472258a6cec5350a4e010426b804312c6367420784c5011a2aca318c0410086020429385350c6231e426b84c512e532f638f8ae3008620ec0fe81f302a632f2571c83b0e3e05740af802710a207f41d4852f0a4e14d40a6814702a6135c64084f9193e341c68584c509ca24e241dcae3107630ba571ccfb18663f8c8218cfb1aee0d0c19c827518ce097c67d8d7718661c7c1a18331234e48940e98c671a8e203c24580430496333411c8ae29fc70d0c19c8271234e035c6334cfb99f630ba6d3c5e3230536766ce8c269b4705740af83a7008a009a617cc2f2086368c06f8c129b4703946174c4586860ce46224d9d847233026ccc1810086009a617cc2f01ae410c6314d6f8cf635ba6a9c23919bd1f2618e82168e3f1c7c6a98d990f922fea6cccd530f92303c0c44d9582620552607c67b181d354e38f8cfb186603845fd4d1b83f6344a67dc67d0311311613891a68f731ee40dd483b8ce6062238fc189107619cc38f490187e63d3c20d8bf307f22fba38fc9010e3e20ec1f98419080e350c6c88c4181b6318a58dcb1b082610646954b1b97ee102c5f7483b90761f24480c90117a520ee38f83f31076101c0708c2b01a62c6a41dc83b0311034e1a1833902be056c069907905a1301e2d2864e9637036c0708c12907719fc607403583e600d238fc18902ba057c38f883b17a62fbc84d8be303e64184469cc030ce2303a3e4c0e111a51c7e0c483af0e0e1c0437d871f03fe1f2238fc5270a6a2fac6038c0f1816173c1f686930e3e4a2c26b47c983121c1c3e48cfb20a6202466586fb0e020ebc29385351882135496684d7163636646ce8d1b0d261c7c9454c418312354c58dc67118891f2601886fb0e0216dc3b5914320a620341dd8ccb0982354c3e485e30bca2c6c1d486711b4e31046d14d539b3236741f68d949a0701741f14c4581c2311267dc1ff00621eec67d80e1184533ee0708c15028a021402c8c189883173c34983ed1b3a340c60dc61d21e92c6e6ab8d5b07da354a57bc3a7075210da56dc4e5124529d60ae815f0b563f8a47cc46707a5239602e81f5010922960f48084901f05740af91648b231d842c8479f85ae2a320c4c189186e035c226d04318d506260c483310686094429c8527089a20ec40788e5008a11f445288f90c622b6c21784251a5e1e7c69348a58a4e011429c847d101e08f445280450c6229d456dc0e51a5529d67a78d2725d21e7e2df81f30bc6100c3cf818e91cb0624226883b06620d0c12888e4920303945fb48e5901e410c06b8bd6901f00a429c852717a60114021804108fa309c9708c1b182a203c619867711ca305461385270a6a135c2628b1a901f07cc3fd87970f8a203a469c0e7185d20ee07092dc902b057c0ad879384d6034a347c8150f8a435a32ac0cb04e918c63188051008a2f8a318cbef00863302226c343067211348218274889b113467d815f02b6035c31880c917ad18c6070844d99f60cc41a182510312240453a92e10a4e14bc29c8535107600a460d8bd30b7e07c4869878f01a2451c2268ffb183d113630d8c1b0b7e00a40f890d30f26204c318908710121e3c0be801100264b8c61985f9041641bc32a8c2711ca0e7c22687590d1e184c2d7444d8bd230ac914844c8cab308c60d817d0022004c198833f009e172c60a82c70b5e0a8c34788d315b61d642f3865518821b7457b52e38bbe106c305514786620d0c128815f02b64b9c5354cfb86620d0c1288189120229d49708cfb1836451c0ec81f303b630cc96f8c1ea28f469c609825f011629aa67dc5270a720624022847d06620d0c128890114ea4b840af815b19f6451c0c787931026466c06b80c918b5451e022815f02b6330422b8ae104be03246274cfb808a076467d8cc108ae2b8412d9147197133ee0ec804503e6076c67d84571a5e4b7c6734cfb85062b8253ad2e10a72149c61d8cd525c64b94601804508fa34dc22b8a7503e6076c67d52e581c230ea971cc3b01c2022c6014cfb99f635dc96fc5f903a52406293853902be057484d847d03120cc41a182511201451e570852f0672074c30187411642195c58c49018086057c0ae909b25be23e40708bee91f308f4452c457130d113606d8c1283130cc41a1825102ba0ce40af844d114a06040c4909b11f2009c1d4890125c608f48a38c3b184e30ac60f92e504e2096c61982130c2e2f4c1fd88f6a5c70d0c19c8c371b064bcc1388cf704b621723e4c7c923052406198834304a222940af815d0302215c01348a5889a0cc41a1825102ba0ce40af8901114a09c40c1802725c2215a452d2e102be056c97188a51b06097c0648c6a914b4b8c0af815b01a605740af92db0306009c1d388a4a5cf097c0698c12a5c34b9c9708c3692031134198834304a214e40ae83390a4e057c23e83a7004e060c13891a725b64b8c9738901186d4b9e11c823d19a14b6e96d825f04b233ea96dc5390a5e149c29a8c5304b642328d3c15f02b6034a480cc1f1826306c12c823b25c523e60ae815f234d238e0ed8ec6889b1134198834304a24b9c29c815d0a4e057c471823b047a306c0c0909b004e11f41d48c2b11f22394617892909064b6a47cc23d02be057411d8c1b2136149c29c847d183e)) (q (ReplayFast.packedGroup 6 0x29c5fd88f903e62f8a607cae303fe036c6334bff83fe346a571cae303b2029c47cc04911f12b8e0c48c0f03e219ec66f49398e02336249bc93717f62f9c0f58bea926f24dc68981ed19c524de10081e919e523e62e98249035906260a3814d11f22b8c0a981d91272308c2168427126e01bc0af80410312441a49bc52f0a6a13e45ff81e30a6a149c26b815d02be31f4675893719cd308e0ec815315c624e471881e30b8e07640f78cb9035a09240534bff83c6326a49cc9391c622ffc67149399902327c0ae852f0a4e14d40af842d084e135c68384f91a1624de26284e5127224dc044802697ff327c032817f190214bc29a809100d601c462b84f91a1613942f88bff0c621bc46878c2307fa33225ffcc810a4e14d426b8d07098a0fdc5da48f991f22b8e005803f00812b6e02f83b891f32b6c0a98d1303b223e40f18cf295b7054c0ec88f903fa079c67148f982ba057c0c1806f1b46009c02083a90f72203e21880908f7311b4883444d84c2122c7908a36884713245a3426d82ba057c47c41898c8e02ba08dc7b9186e358c08d8bff084a352c2178d730bc60fcc0c487bd21aa1dbc65587070296345a0c4c7b9186e358c08d8bff085e35cc4078d3315c633442e2803d07e60edc647815115b5046e08d8d4b00ba203c6998ae319a200f43dc83f30a5e14d40c48cab09f209b40f8808484db1ee4040811b101e10dc6a58d3315c633442e2803d07e60cc4293876b0ed2414c86a91870776455c3b78d87098236342f485c90d2638a46c186bd0e6a41520c4c7b90102046c407843703122b8c66881df03ea33dc89d8d168313046c6a5805d101e34cc5718cd10b8a00f43dc83f30282323c1db90ed20bd046e4078d3315c6334401e87b907e630dc6b184231ae607e40c4808504da323c5718cd1186e358c3dc84231ae607e44078d330b8a00f41f9815d0ed6414c84383bb0322130415081110236351a0c4c26d191e0ea402a805b19ee35dc023818884db2b8c6688c371ac61ee42118d7303f2203c69983f304da015402b844c95c72b8c005804903112b8e61b8d630f72057c25480b1014d2b6e3838d168b87170c1548ebc8f731ee4699880f986e358c6a980a68f731ee4407807500de31ac06d8bfe901f1ee44078bff00622b6c67b8bff15c6352a56dc80f15b62ffa571c1e515c632ac0398f52901f33dc40787b9068614bc19c853500d601c40368c6b04de352c65584f904b213945a1480f901e2ffc1fd8d4b15b71ee403b8f52901f1ee403883f71a951ee60c48d991ae630dc6b18d531a6616dc56d8d4b1e9e360c3dc8029007e01245ff8cd1082607e440790d708923fea407cc371ac6354c69990531012332a3dccd991ae630dc6b18adb1a963d3c6c185df0752354c69985b702ba057c40780af1aee009c168823519ee06046358cd100c2098401e81e10f71354e0258469220d2b6e6cc8d73186e358c7fd84691a660fe41ec8343066214bc29a815f1fc62ffc01f80af028e093465584f915b6354a7fdc3430662057c05880b5009209326cccd9917fe3f8e8218f5381b631aa6cccd99031239c601f80909b330d0c198815f04260104126803f015d35de0ae815f030601f401347b98f72434a61bcd991aee30dc24a83430662367612685390a4e057c05a80af009611d26cccd77186e125429c815d0a4e057c0248d991b3a037c6354d9d80d6039c5ff4d99a13611d48834d779aee038c5ff4d7781b231ac052806b0311354e0ae815f1b31351e00581889a6f0ae426c4cfb8ad6059a65ec5b303da182a659c06b2085312e08a86d9196530ee8098390985f01f49124c1f82b605ea60cc1e503fe33ca60ac31b0739304e1c7817a97bf09645354bd385e6078c16a8a7c9077119c12840fb8ce609d2053c83b014e035c06d8bd2814f20ec02080a717a6304c03b807500e630ac60f8c1903ca03ec61184051ea503ee07d8ae389ca39c207dc02d029e3052053c83b01c22f5c070883b008201dc5f9807517ce17c40bf83a100e62f7c0728bf700aa002c1a183310a5e14d427284f915c6053c5ed80ed006630bc61d879d0f4242443ad87d1014e0f8c07d898d07e60fdc260825124ea2fba61dc15b0376095c0674c2f90762f9c020800b06860cc40ec917b03ce2fec745867d04a12b8e070883b17be13945f38339067e2fac17982d5139120ee020806d00de01c4035883b15c613940a9814d185e035c62b8c5323a23122617cc23183e474460a4c278be244d2571cae3185520ee60c80d718951c7e51d80c114b50106617871f10760624318808f00812f468218c4e9077062438f8c2f0c620104045883a91f316642cd802690770624617867d11f2057c0ae883b004e062438f8c2f0c6201045e886730cfe309c1028d5310ad309e1a1833904e2469c96d885c97a323e40af815d1076009c1d481890e3e30bc318804106860cc419c824b040a30ec5e88d2719ce19cc1388d37234e096c6138c5a987719cc1d48d4719e60d0c19c82711aee469c12d8c67184f122c47d4bd187520d0c19c867304e2469c96d88f707f22b8e06b8c5e91f3057c0ae883b004e0ea40c4871f185e18c402081d9185618c46138673187619f42f48c3307f216dc305880721aa1dbc0a38c189077062461783430672060c3398271234e4b6c42c46318ba2011421588f88083) (q (ReplayFast.packedGroup 6 0x418636e85aea0bf0704047821e88b702a424c845aa05708ac91a501386d240927fec76507213f8e30b86869ea715940b34f218cd248d278fc19519360b1a77cc22b0c4d382630b8e089d7b04542b281649d2714c423a4e83821a136a73fc33d04a538260478dbd832a08826d1c35f03463666113824c9b1f198433285ae9b1b1c348594cef8aaa33ba660c37d19812fce1fc8bf291a717c446947b9840a1ee265ec5e51979361e1a892ca914b016c45248e5880a23926c1c3ff1b1d35de2f192209ae7102c73f4d6f8816439a6b3c387252109de04382769ac7155495a4d538ad647626a7c35f247111fe20d847e831b00e40c64d4b83e641826a3c0672365350e01e9214876f00ec1db4ceb8ad633aa671c37319c52f5e0388bd69a6700f491e411780d2045a0d5c5d70355349e2a3927a9a3710448c34d1783ce46123fec0670ff91dfe24585e904be1dfa689c6fb21f530de2e98c369a1f0ea46bb4d0b80a2480a683c2131c1133de216913087df01f41f74cf380a244aa677c70f08ce1174878905499d70de43974ce78382447a671c5631ff9337e2a684ab0b0933662b590111072059416c872e99ab33442d78713052e406a668c1c50cca40fa666c2c70cf6326a664c74b217d331619b832b04993306815839c997342c43974cab87063c7a2a2c575071a1cf228ec43f0a8a147264fc129070a0bca64dc33d065a06541264c8584e209d404b921898f30d7c8ac82c898db0d448854c6b8c8e0942633c4e31d05317e326872698b70e2c333873a98af15a439e873906ce19444208166989f0e348e24c37809209240d8446f88c211bc29d4c038b9e306a5f9c0310ed716dc2f180850ed61da482990d5077614146814bdb80b63a4a5ebc4251ce124e62e982470359234e3b7916d24211ee6037860324b1118e23181ff03ca3a5a231cdbd03ce371a0abc15d02be055a0c4c00b20f503ee77c81ba800f001c49c80fb17ee234c08dc0df17ad03ee08d88d306860ce407d811b0cfa118c0c187b9000e24e44698bd7014e062408d8bfb186e300c12f85df18ae2fcc1d48d77189e011c5f78bdb081e45fa62bc15d02be0f64201848b11f62cfc013804b086d118e003893911a62f5c0c4811b17ce018462b8bf318b62fec20184630ce6300a62dc67d0235315e5f380a7189e19cc5f78c0318a619f45fd4c538b6e103c79347b9814e046c00587b891a7029c08d904300161ee40038939208601dc5f9807517ce062408d8bf707fa3a444694c49863e085a622cc451a8610246934c4587ee0ff46954c4182a608625e8c14709f52f3603484629273029c08d803f12712c6e01e85c521a524e60af80af01a7191c0584007800e046c05387b901a5240603a9104902b039c6204487803643fa003c00b008201240258029000e062408d83430672205449c85f916362404243827503a6082c5e6805d188a2f4462d808500ae1da486a8c6a97a3002c020804717a1311606d8c5680af015c8a28796979b036c62f4b1b800e19bc08d49399272046c003866f0016311406d8c529273205408d80070312240433e866f0366002c62280db18be318c7488c6c9203002c020804b0cfa24041fd840d1a85240669384011a552056003800b2102034e003811b01ce35ba02bc5c52425001e040811b014e001c1f986f100ae101c2098b1b1a4e2054005890101a6316a40ac7b90235055e0c08049004d001e0038057814e056c02b800b01b6441463340578236039c3dc8d5e800f029c040811b02be015c1d480e7102a00a4018802f005a35dc64d8157016e313c1248006902b039c0538815189224e4053805701ce205462483a9179a35dc0258c78979b029c02b80e7102a312408d815d02be31e484d8c4f1d8e359c67785b9179931e68218c5b81b6316a627c5d12499312608d8c9b0016441a40ac0e700ae029c08d8815001601dc3dc8c40902b039c40a8939986e410c6204815902a16dc82180db18a624e45e6c05b1e4d205607380570752029c6bb8049102a01f404083430672410c5e64815875235dc024804700fa20545e88c410312046c23680b5046a036c9178c4e97a3036c6244bcd84ea30bc82e8317044124e629c852f0a4e14d4821908c8f2716dc244c5e50c15055e6608c850ba623e412481b10572087a02bc0a702ae015c0148031005e00b4073811b02be326c05b8249198231e42e883d709a624e202bc0810312046c0af805701ce02c43dc80af0f2608d412487c70912001a3c9c44918fa326a02bc11b0312002c3c980b50892015c8298c7d01ce326a3c9c0490016062411a8057210e1fec06d8bd080af46fc0af815b00ba016c02b8ceb0f26317a244c7610ff5055e053811b0a7214bc293853501b6039c64f8157211a359c3dc84878016410a0abc5e30312046c0ab8c9b220e02d4014804b009208d466085b925d9055e2f1805d014a06240ab815b0062332c2db8809100e414c86a90d707c20f8c2248489090e441c923800b220a2f3264fc1890236353c6a1846d0f72354c05a80290092349c11a8cc51996422c3fd4c9b88da11cc6954c8f908649c2640c44918fb16dc86b4c6b989e459c66a4c378ce6046a611c6e50a01303e20e8ae297c7418c38e4ae388ce42220c4c11b03b22b8c0c48be311f2010460c8075181d2f8e0ff81f119990626571818903b2) (ReplayFast.packedGroup 6 0x934314800719a9046e59d866b0306046c0e581cd1b46224c9a387130e2a16ba08dc35f073a046c3a58a0e926f2ffc5fd81fd17d5046e59d817306be0e744bb866b0306089c49b801b00ea01bc13a86750cf24ccc5ff811b17ed24de1af91a30cca180c2fc906901764414817867f0c8e24dc52e8a5709323e9249bc37919f61e2c4219271139522ae29a852f09f119ae18d866a91530fe46fc466b86be0e74666835f16760e740b9822704de40fc454866b00360064035874b0cea4ccc49b8ad68cd719ac82189448cd7089c1af87110196410c88280210496068c33548a9844e09bc81f90fb115222ac5108675266632cc49b50fb86f249ca633cde503ce381a4a3c29305e525164a3894526652cee972931316760a0c972931321f6319a878c06d21e14c4e18d8c66a26310dc25740d381a6092a867c147042d319e6338e81a5ca276a633c35f073a4d649aa819502e6319c14981c71a9e0d7c14982c711260504084810d02060bdc88183ed0499319e0ca905d1d0208842fc906f00ea01e40ca835f226225744e590cf1a9e0b1c9a8810d0d7a1a4c63350cf8016005419e82971936408c2e380b10c76121a740d05d262601bc867913112ba272c0a38c6789fa281c08a8c671d014d765f681fd17f94d461af93509d4b2d5c36991311d494d6e35e82c8a6b30d7c1ce9355199b065410b8219032a0d7c0a68ccca6af183c2d75355934a0a0c4bb535382e6033a90bd2171bc94d460d185c905914d3e2fa86ea819301ac048800d01914d362b2837919c60454986534b85620d229a4c03f04954d1e7a692f902be001c05380270c5202b47fd534582ae029a939c22704de40fc05d865124e633ea9a1c37d266d4d068ec933f8bf209c299ec1a318f14cee03791eea67301bc8d153339b46198433293331b1d4cde3a5839ca66b053416353338e26485266acda30c6e3352994c22104324c4e0379114a5cb0e3c38c5273a01e1cc209bd103026e49ca335c38b0cd5368e3208da2a5370e24333931f23b1490e09d82f6a4434a6c82e81cf00f213f290bcdd903c2381a5aac3510e3523fe37287408e334b941468719063a25da38cc28d26520d8438787190c8a23fc62f872316aa4c6c35886b7118e23146c79311244123fe14688ff263625da47fc645050a0d848149313032a4cc4995824d058e490c05680ab030a08ac08188ff2576009c3079216a663191464d532f8c6a48d2996c10d059939fe1af8e7f058d4cae0ca824ea6531c64506466b8cd619a490a53278706056c0948c9f0692098c6275243844e0d849215325a04242f2991c19b058d4c860cd82cca63f0e2c33582710c06422a98ec1c1193d43fe04784ae96ab0a1487f8ae716aa0d7c98b931b86c20654322910d19364c6608482c6a62f190c39353158c8e09328e0c56723811c6638c831d26270a344bb5311871205ea7fec36d216504067fe884481fb04bc1f384fc8007040400180fca61f33ac986d00f02c93d2e6758f4b02c94c2e6c585210a6211f2980c38921951c6638c92e58516263a090c10d052a048296ec147189e05ea912c2270716199c62d91d90c0640fa66cc66701711c6638c9301051a0d7c66c829312ee06540e08ce7058e050c10b50778e6241dc67d4cd986de089c1af835112ee065412686290c8e18dc3208007244a1c7441688370eca272c1c88893111e336466a838912b949de22b8f86a4cf147c93b4719941e4c0414692dd0e320da44e547198cce0e2c81f8183044e0d7c1a88719106e1d941c892e5032a093431486370c82001c4498cd48e331c6493353098c8e442238cc667071640fc93c8711044e056c845901b0c06476438c90231936191c8a951658e2a08ac1a442558ad64592093c12704a94c1e03580908e330d7c0ca8718a60b182410f5303852e0b1a980c285134904860909264a5ff12bc3444719858e0b3464d86a10e314bf60ca8218a5f70dd40b352f982ba0a5480d528b818e4a2a97bc1a102120b323d7cf791e320b547d3445b8fe61ebc22d4aab95562c2a972c30b25c94bd62548e88a5e7068488452f18d421c6a976c3bf25814ba603c81d2a5cf1af416552678cce089c93c9267220a408c4bb52e5860a2a8a82fc61720bd4b8e1df8478a5c30b3468584daa5bb0a4c333838b0e22089c80d927924ce410a38cc6290e31116e2a4862f08b54b6e2649192a5970d7c19e82b104954ad619e832f06864712948c33d065e0b22945c0c5004d49ee0ce9259811e0882923c103004d48f614b869ea4730a5c917c2c9059601340d652258a9227ca910c22706be40fc13a916f049a060c04b80751ff606540d0920b2036168490cc295004d48561af901b20620a5c2d752138aa20efc74984d4a4072c2c13f8b3a95570a2455551eb813e025c23b50618dc641828ecc271234e09d28e8c04b0875471681891eb06912b9e142828b15cd46fe0249128a36701dc21b51a780ea468a8c3c1950435446e59d82831555433e867911b204546160a48c4ea2ff0a5c1a45165817a059a8a3c5970b261bba8a2c349206208ac2d750b186be42c2898d131169602fc51e5131817a030452e512b80960f5a87fc28d050a2a1a34cc6990b5d43ee18e8aaaa1e301ac62750ed80de073a873c3bf08e942ce05f856902cd42c6126908d855a0d22845c575071a1d0283cc66b0b5d))))) (q (q (q (ReplayFast.packedGroup 6 0x4d462e6824ea5c712a497153478796176a99bc369072141de1bc90769d7b0dc475e52098b261afa3c3c05124110b7e08a856505be1e1c0b253338b921afa998c37d07394cbe128824d264701248fd531d975a4c74990c1f303e237aa98ec1ef17594c6e0248047058d446e3a18cd8a0f3446c3d84e819c8e37a406a8e9e8cd319a483c48c7863a231a08dc11b1d014c66882807700d610d2989c2cb009a0b22988c021002602ba987c19b26314b462b5837902c93a961b086b90aa61ca267dc14d25a130561bc8cfa82373a941be811b06c21d4460a5303879a043c83352d19c6e010c16352c587e634ca555c3e508711dee2e685c905991c661b78567072240247f8411ba58a1dec08d8719063a2aaa962c31b0ef54afe32880bb04e54a0e25a9273877e419a91ac1a70599475e369918b817e354a877c185030609c2733c22d0195393e39883790ad6475a480c275120209c2724c0cb258938de16392030359387e0e282729b731c548c54acd896a15441df84d494af4c3403c826e8ef71dec74048c785264c723bdc77b14ae0a241ac8ea506fa0e743a58ea506fa05cc7528977141e25740e088c692870dc4859477b86b23a941be839d0e96295c70f89430cea19e41448db90ef605cc71b80a706b23a941be839d12ee399c8bf910f1c922b347274e498df21bd47244e67867a0994165814d043d38de91a80df1cc9387e06b931302e643ba4a1ca57051236e41ac8ea506fa0e743a5877b02e6387c4a1931306b23a941be839d0e9605cc05d90ee959b1c0c736494386b20df4962827504e64afc19e82cb0212040c0868acd12864a0c56a4acd959a070c4498026959b1a9c5664e1f85123a941be8977246a02ec06d827504e636dc10292909b730d64752837d073a1d2c3bd80a714ae4c4c6dc86790ce24474012823b047a38dc6218e670566037c1a482671c3d36e61ac8ea506fa0e743a58173246a02ec06b8db8a46b4c4c877ca0f1aa625726dcc17306b23a941be839d0e96295c144897726261dec962827504e60cf411781c51b720b1c0a6810d04424bdc34090ef1ccd36e614489772626175c1028a0f112625742d78d530d26036c6dc4a578236263a3bdc35914ba046c1ac8ea506fa0e743bd9235225202bc98792c50042057c11692bf22fe19d46c7819d14ae0b328bfc71322fd48d6023804905991dee1ac8ea502364c444c7931324e61dec91a5273867a08b40578047264548d605a835906fa0e749398221042e19ec30786130cea060c13a92352252004c02393030b5d49ce1be835903020acc2eb819b225202bc13a802102be49cc6c7477b86b20df41ce803f011e05340438147225202bc11692bf04de19e433892d1040a0b1c14b910f09fa009411d877aa627272c3698a0ea6230d64752837d02364c3c005804700920b1c19e81731d4a0df4882930da61a09d2987d129015e005411692bf261b09bc2ff91a2a133154484c4233813a08ca351c6a30eb14bde349903b0d794b9625e853aa4c7480c93182c69e9715ac1bc8f4aa4e71c4c1a44f4ba02220e47a55203858e175c1654ae795ce480a938c2c90ba648ba921c0bd1aa544de2aa86430e51446e41c8cea9ed704249904ea58236263c13f89a499ab023c30b821e999b0a4c9214cb38ae604ec0b84ba78c021baa59dc6030dd529761c09336922f40e427e49158cbe4cba393c51f09ad1ade299852509ad1ac60718dbe826f19146cc411b8e4e065408d835f122a19346cc811b122a1adc0bd8719122e1c9c326831d032a0d7c998932b058e093435880ad02060cdc09b491582361c9c18e931a8e4f1c9c35b89150236089c322931116751f7e2b387de949f01ac037826e825b04b494049158d6e1c6448a89170e4e046c3878a4f25f2089c52e92f702f6307c945933304e929763938a4f0d6e089c08d870f06be307c80d82b30c8a0932527c7270d6e0e241c583830e322e0c5d38a5d149d326e19e82b30499323e3878545017215d42fd93248e4f1adc38c911a8d6f0d7c08d87270632065464746b1832a0d7c64d824d18f20b1c11586b10d6e053410b82210bf2121c8374c8f8ea219145ffd13707392cee387835f2162093429382bb0e511c9e18d811b06be1c9c551c37d0ea20e72393c17302360d7c3938381150f1d1c1ce473386be1adc32487228e4f1c9c51e828314411c9e3938732918f15ac1bc829305ea251c462c6c902264c3a399c11b06be1d441ce837b165e0a0c551472782360dc43938a8715ae09542b5878b10862314463835f0ea2191498b839d0e464a5419b86b10d6e148c36987330ca22cea5cdc7510c8a1a12393c11b05a60d7c3a886450e4e41541ce87230a460cdc35886b7049a09440c081a1016244240108283060e2cec81c8ea496771a2434286270b5e18342574a5d8da62e6c6a9411b96764b9408d836706fa0e2c1c48a4f07062e0c5d38b9b14b92fae0fd81ff03ca3d925cdc0bf17352cee740811b0726046c1bd8b3b066e0cd41af9355032a408c12682c70c8e46ac00a906f029a17e41104b3b82360cd41af8b3b02360dec4e5897702360e545f583071ed52fae0da89a49677065499a821694bb33ec3c58c8e8237046c740494586f215ac986873082370c6c08d466b9c0e07cc6ec411b8cd62cec08d81831126251252bc14d04412516113835f032a) (ReplayFast.packedGroup 6 0x2c6aa35cf3b09863cc2080c10124f929fe2ae8a7f24f937b66f384c31bd951a6298852309a9519e28f84d4a8cb15b491854638a52161265cc55d19710ef62a884d48327064c1de4bff86b62ffa80bc54b202d51861498311246d517e1ae8751262d51761bc9250a70b0d349c248418186210282fc31720bd2fce02e8bf291cb00bc4724d6f83ce35ba9b5c31726d53dae18e8f6a9e4308bc79051c186ee4702a2dc343000e18a41988250990b43bc64247ad86e61eb28fac11323e916361cf858ca8b3150c5f1539d82ba4e7299ec5c92679509e1d48183284d515e16491cf058d51561ab871aa8a715742af8a22a8a3143c4ac44df8206137aa27c8850d4e2262a26c55d0abe1564533544b8baa0f5a97dc0bd25f55126a0086189b67036c06b80df1b6536ae07380e51b55511e00a800b015d4fce9f98578a88b18142d7512b88e644aaa21ce8d09ed51061188626a87f14c429184d894ff29fc4214cb9997215e2586c27f161950f62ae927c95d30a141458ae8a8770cd419582c8a873076c0f88dde944f060451352f386be09349798250a86f0dbc6c654359fce2732a19c33d05264762a18d05d043d476e25084a313c1456605881a122b24c6a6a5c4191a9512e625c91da9d4b1914752535da6ba07ec0ff8d14a85f144c55c4a27830a0932509ca27051a284a79fc5d30c9d137e25e8f3e8233137c08c4ae1850a2b82a15d42b130650b6142897ca8570a2c13f8998a853144c4cd54278c0a4b3aa12c51312d9508e11d8ec6a84304c44a3541f847608e47314bab894612842878baaa83b1754166541ba7fe1a1aa0cc60f20dd505e2e485cd059150562e583d4a827150429f89eea8231b4c4e44deb9b5a03946f44c9b86be326a6edc36125761ca25f5cbeb1bd6079c0fe8dda9bd72fac6f081e31bd5301e2cb8c06a8030604a00540f8abe1d9c0b151db852a476a2d4c59b0b52193aa06c5d31ba53cfe14a8f3ea8171aec16454098a8615044fa44b7866a12daa03cd0b09ae0b1426a54058ba21a1a8a2c35f2289500e25d86db09f549de2a1853f1405428693b8f9e955b2ab48505247808e491aa00c183042d4ffe2e883cea257174489553fd866a0cac16753a9870e1b749d450638abe418a9fdc34f06a226429fcc1510296478a9fbc07127eb010c04853f38f0605929f8c0a912a94fbe0219306a11b0ad484653ed82d205529f5c5d50d794fa619e832f059d4f9e1af81a30b92093463c833d029e0b3a9f2c12b09f14f8e0398075128d284e1458a12967309fc59c4a71a7aa29c297ec5430a822e5a90cd03124320d2256ec31d25f929fe3ec857894e329fc141827f14e129fe56e828914fd4f862cf85930d794d6e0c0818726b54f7e039806b02a91f260ca87c894332864142828d14292866519828314314d6e2d6859b26b54096636835120492896145828514494f762af836d27b715e43c18166944f28641448a26a7b3079c08b4b938a26143c5c94bbf8a86150429f8bbea7af0b2c34992e7a4064b9a9eac28b050a0a345354aad955a0d5c53853d38b56168437750a19552442c5564bc7802e002c08842e186920b841374b798bae1afa5bacb75178e2de25bac6a916e9015e01880569d7742841754791810a1e448694ea79d761c1c75353d18ba606c29b9c00d26e54f3e006800b01951a6681086990a754f3614f8348a7970c541ce53c9863a066c0458216a78f1a6c14f53c585220b7e1b882dea6d7048c9b54827822a209a3b6c76d235509561bb8254a78715cc8ae535587064d525bac6a716e94a267e792890e454f061a6834f15e54efe1a8871ca1b312ec29d4b8d8c024362194c37106f22e32112c22506a60ca29dec59f22d123161c181c106f215ac67388c505e9317e1b18c5e8f6b0a441b493370f6a0b7283cc19720f1392600f80191c914eee1b18348a773070418b8c9ea76f175436153b5833208629abc61326ad4ece2ea80b28c9b40a432687350dc240ac8614639871a1c440ad90310c7241529bdc01d002e0332647c35b26f518e631c8c8ea763449426c4bc78d562f1a9d7c6970d7d4eb62e7847ca7571b948ae5079815a092a34ec69d097a0a7a5c1c6d320f12d7e5c18b67060a2d7a5c1c30906062e0a9d4c29b05e94e9e0e0838321f54e960e08383207d4e8e9cf80e501ce36ea9d0ceb701b638129cfce6901c238129cec713053a0d229cdc29f2733007400780b0a0ef404441c9076a72f0d349c35395825215540ad8573096a4574373853b0882430a9c9c6170d094e460cb808b04414e3e0c081830431124621f849909214e360cb80ad049d4e2e01f80b0a71317940de538786de4e161848390a7071ec441c925084471b4c1115381811e05526b1c3a707564c446b1526d8c2e1a32111c37306060a440ac856b19d6354c3d6883f0176088c3d4926d04dd4dfe34986eaa6fb0df49bdc31f07394de618f8a5c91ff0e1c47f537786f60c4c1ce53758bee16ba9b9c00b019932ce1c28cb2a6e31a4c95c86eaa2430e0c0e0831326e21e2c4218ceb0e621b243289120a6e30c4c1bc856b182a059405d811326db4db4655536f84e20c5c9b6c33d19cd4dae14c8ce68467099c1195369817632aa413c3730db2209c67153678e9633629b2c1cb04dd4d8e126936180924d7e2e681aea6b324048175355a02220e47a5833d20ed)) (q (ReplayFast.packedGroup 6 0x348c68082d519690bee17d8bf1080a34a217dc3f708222fd2107c7130e224d3a0dcc205041e06e41f9814705f63f7c1a0833b05e614b43888533240b13e437651358806343217dc2fb041e38ea72dc40f082a34b270ecd250dfa36a2656c403081e34a217dc14705f51be62eb86bc85f7084c1028cf5041e345465481d905f635242f8814d239a323217dc213040a33d40dc83f3041e07640a382fb04b609646bc8d9118d10bee67a8d1519520fcc37c8d911af217ac0a68c8d226a138427382fb1afd1be667a8d1519520b541a0833b05e60fcc1a2826f194e35e437c814d191a32b42f5913509c20bea656c52d0a6636042c18b2f09f6141c5964ca78e2a1c4490246f99ac231a46bc8485165506e61098205041e06e40ec86f901a2345467a8ca7028e32a2653c7150e22019490882d51e9217740db904b1af106e637c80d1041e08140ec871506761c441a08e1d1012414c0a382f31cb6179468b93d90e2614b438885331942313403581b9196a329c65284f900d21bcc7a485fb195d329e38a8537068e14b42928181075218045c68e5f0ba6175c6518cad1962390c653842505a106e629685330d920b5c86d84fb0372329412d91e1195d4f66032921122a206ec7a48d1d1a46095c85a4e5b840a051c37c90d5193a396c72c876f19d9396e0a38205193a083c672834106760bcc29685331cb6180468084fb09ce0b640478b869cb70ea438a8713030216bc2eb8e5aa40b17f433646f9900e1ef410782050426076470e8d1519ea1be46a490db042608140ec820f100e387467a87bd0df235242f880691afe48140dd87a10fa243e427094750bf64f62a3accf50be201a40dd87a10fa243e41a2833b04e235e45e68c69019e05a42728ca8a7b31c4c38886e8a40b084c6bf820519ea1c54388825704b635e485ac5fb0cd9397e38a871303020e9c2ec85ae9c8716ec261844f07691be6109820519ea083c38a83450a6e0d1c296833b0a4a14cc0c083a91c8634c437c8d7f171a16c42e985d7033213546ba8d7b098645841da80370892113c61a8d61228210941378c6904b22d0237cc213040a083c1d48d150e2a1c4c19d834103021b2417a8e5f0b5e175c37c8d7aa097095c3364e5f99ea0b5c1a2833b0bfa09c46bc825b011e2ca2721c3a919ea345438a83450a6e1c4c1a3852d067614941a081810bb210845c685af1afe0bd42fe82d704e235e412d8b289c3b1c5429b83470a5a14940c08e1d07521e4c2ec8b8d1c751e4e7218ce50f263422721c3a90e2a14dc38983470a5a14940c08e43171a16bc2fe8e5f1ce71bf469e4e5f99961bf46cd4e5d9b0a332c69a4e438ba6175c72185e51cb71c0c67f4e439e8238f63818d889c3b387471e8e591c86460c6844e598bc617946764e439e82460c69a86711a8138f638a871303020e9c2ec85af0bf638ee3838e2f8df6348a70ece1d0e0e343270ece1d0e0e347270ec5e31996182c2d98e1d19d234d47488d410cfe34b270ece1d1d221c1c68c86311a2138763838ce49c2b352469883fb17f938462db85b51a7538366c584a7245505de25586790cee02d40bb8e6e966701bc104809082ef05dc25580b5166619e46dd4c4183ce01a407d4b33895602d433b86730cf212b47a88e15166601ac6208e0d1c3a39747208e590bc6079c2db8e109c3b02d470685b31cbe390c2f181e71c23182c40380d127b2095ca3a4e0d80d63844620d08918824812599ce15095a3d4425580b50ce619e45998e0c9c23100c2078e5296673d445994e0d895602d42568e0d0b7238bc0308e111c3938be7208e1184762612706c4ab095a38347208e1d1c6a018484485b71cb138362d98e0d1c7a385c030c0611c5d38362d985e31c7638440f3860b100e43540a3876f1c1938ee2d980631c8638be0f3825901f538562568f51095602d4339867916062ccc71c80b5130a08ec7394b338806397a581c06f008608140484177966612ac3398679095a05dc2028b03016a07fc02e8bf3130a09fc70a8e411c7608ec8448e2e9c2b03ec2d98e72960712ac33c8677016a39ba0bbc4ab016a19dc2568177160617f47a783e9002a002c2b690b5083630d461984111cae0f441e984cd1c1f175480b4b038836396a0bbcb33095602d433b86730cf212b406d81771cba364470e417781b605dc6c88e2082ef036c71e8e5b1c2e079c02d85b301f6095c13f8285019e05dc5814b33895602d433c84ad20e6397c25684ab0cf219cc33b80b5291239bc20380db2916412c4c2828b047609fc5998e0f17e6422470a4b33895a09ac06781771665412e0408e1d1d0a2fcc8258220a91739cc06d8407130a0a2ca45820302f22a9aa45c28b047609fc7078e8704d63a141898b32a91307fc73740fb8bca03eaa2cc55f28b14f7605f849d27b9521e1829336a64700c42de83ba832717140c94791847607c43c8476b85764c8a100c03104021daa469c1dd11a551ee26d84b50286135428f9230a8f351e4a3d8dfca90b0cfc19c82f2920b0b544825483a906101420b8fd8a90738141fe8dfca8df51bc7ec84091f7d520615182a51de951fe152947d898e2a52a3dc4111f7d51e61fb84051bed51be1ec83fd28dd51de73480d71d6d51d60ba80cea8e70b4c0689162a8e3076404250f98be243e2347c457006e1a3c8cd546f9f8e0fdc7ec546d8476) (q (ReplayFast.packedGroup 6 0xb4203805d040101ce389870f16f100b632d8d3b080e178c02e81d9005a01cc681402d8fa61f443b8880d010a03847a0802d185234d464382c5186d01ce270802b080e01cc6518e73174f1c4c388860305e21bca039c4e10e261c443fe80731a79196e01582030cb61c0c684465b83b22fca2dac7130e2201ce30186e8805706e40ec802b00e62fa42da8ce9082620a472c91831012414c03981b917d216d4674865b08e6346c67f482987521c5429b83470a5a14940c086fb1a022e342eb86068b6b06e40398be90b6a039c67846078e0233fa2dac0730cb606e45f4805104221c4c292870f0a66038406d8c2118aa11a488c91532456461c5bc84d8837b1c4c3888ba681df10545fc4073837201cc01580ef03771c0460440ef88e6196a039c65b08e600ac03980d1100e03bc20381d903761794708860a8377196c015807301a2201c077840708e6038465e8701187e06f461b8d8881df01cc06888070f42450c01585e50cb60764389870f01de20a40dd85d9074e1c5429b83470a5a14940c086070b6a35545c686fb1b4103be077882988e6016ca45879b8e0234ea077c7130e1e06ec0778c0f0e023552077c0ef07e6107465e8d4c81df17641a283330a4a14cc6c5883109b2094407746078c0e106430546078e2a14dc1a3852d0a4a35146b58b8d0bdf1bd46b640738056106c03941459a2e3d240a244899aaa1bd46ac41459ad235146c88c6480e7196c389870f0376076402d802b028a122440691432916016c0ec802b028a03844038f491a2e2f6c12b8d3918ba30a404b85ef22a2328c0398ca71d1e34a22f7cd390e2a1c4485a8d3c891338440ec848888e71c4c38781ba836f01dc066414580b607647a481b7028a039c6b442c18ed2435487c84e10dd905160db802b1cbe196c389870f0bf603843038145197a1bd40de82c1186e2de461f42c18e261c3c5bc8d88837b176438a870f057606546c48c3f08e6193a0a2c02b03b2196c2f2805b037a397c2fd82c10bde201c86a81448c0f039c6b645ef8bca1c4c38787692286435440690f90c161b542da81bb1b410b0672f85fb0bfa1c4c3878d590dea35540ddc2bb16f106de0ec805b1e9200ac68b8e5f17b6095c2f281b7100e03840dd85fd0bf60b046308d59185a454404b922d19490b0672f81d90056179468b805b1e9206dc403880d228603840dd85fb21aa196c0a2c5e50ede11fc8ab8cb5028a325a0ddd0d50bb231bc61e924d012e3544747876f00e632ba0dbc1d900b63d2472f85d90056196c10881b90e2a1c4c3878cbd036e17ec6c284670c9e1c048c38b791b2d06de65e805b1e92397c0dd85fd036d06ee72f8607181e36120dbce5f0c0e19e43398cbd1b2500ae32d8211037207640c08bfd19ea46dc3cd82c1074e014472f85dd0bfa17ec6a48d7f100a32a40dd87a1105231a401581b683771f448ab41b780b61c5438881b71afe17bc0dd82570cda17f46a4917322ad06de38a87130e2217ec81c866d05a606da160c65b042234c48db81b917fa076418e803119ea016c389870f16f20b046bd41b784ae06da3cdd495236e196c10881b917fa33d402d81d91af23d243d0914323321e6c698519999ea016c6bc8f490f42038461a87d10bd617649268d490ede466465454958cb608440dc892392462ff2077c2b919e500ae039802b005a30d40778c8ca29333d438a834506761c441378c690cda4524a47c5fd1a9146de32d821103722ff48db84111a6146de32d821103722ff48db917d1a914c1618e8cf2a36f08440dc840517f9466667a8345067609c46bc8bcd18d201cc07091b7186945f62ec80e1186a4934491c0e71ac1196e0dc865b043d244638987110dd21bac27082d322d9196e307865a92171b446d4465b830217349ba865b291e248c0dc87150e26397c2d7890b1a5200c4488840d881a3514493c6811ab924460ec87130e2245f46768d5923321e848a188a49217244401883fb260a52541a0833b05ea1c4430b89270da6242aa4acd010be240dc6d4825b0cea366a982c7130e2245f637481310dd545b68be90f892230764389871119d217c44888d3d0dd21bac27082d305f6458c8b68d02922333a42f881d906760d04364919905ae0bd43d087d10e22244402e86d11a820f8c20086811a59196e982948f037206045fe85cd0c1e397c5f883af26ea2fd45f487150e2616bca4a8c0d05f617c403481d90e261c44374865b0dd552565f4833b06821b2416b82f5292a185c485549597ea0fd45fc94938d0230429bac7150e260ea49ba54918e2a14dc1a3852d0a4a34f469483a91719523ea478d091cbe4c143078d14a91f06e410f81b917da523c68683fb030217343078ce50e2a0d14389833b0b5e524c1388d1d04b65242a49c6751a49524630b88f6a91f1c54389818107524c1468a85cd26e94c160dc9304a91b115c86b548b88261e6aa44d0531a3551d620384131a51248e0dc821f0c1e248a598c345067609c43888ced1aa20b5c12d8b2d0da22cc29eccd5d242335041fd8c10924706041a0833b05e606e410f85cd041e1c543898e5f0b5e087c2968533075214041a0833b05e6185c491921127b230346ac83fb1a794f66388890f05ae0b6c650521197d233b41fd8ce8921f2444368890e924714b429983a90a020d0419d82f30e22242c49189270db2) (ReplayFast.packedGroup 6 0x1c4c38786bd089a322c015833306820b2c0d7804300922f740718c168edf00ac19985250e1e0d0429985d30bae480c6488c9509ba113c55e8ac10d5a2a4a329c6ff192d11363518acb0f3614cc29284d51596194c22683d9081a00ac5f98b6b178a2acc21b81510e02178c64a87bb0f7a43543b7814b19612f1626184c51812054464a4b6b997a2b2e329844d07b21034015852d0a4a14cc69886a309aa35ec2618ab3086e2f145b5814309f232a42728aca96d734546bd83330682323416582a71529194e22691b71a620f645e48437081a149438785330d4613546bd929d0e0a130c37b8b6b1a2a35fc15c8653191946de5e483d90e2614b438885330e021bec3518c091b4207b48538cfea2fb07fc6004bc98d461134292853309aa2f246988d7b178a1c1468a4c93829a32325e2c4c30b820f64206852d0e1e14cc0a88c8d076e1f0c3bc814b09f232a427291b50d522f125e4c40d0bc638443808d3b19261dbc658814b0e022f22649c40d0f96414c1db8c9502a22f260fe8d1e822f435406887150e261c4445d8ab90b5e180c2fd8ce91a7243f432b81168d47175c64946539a6217048c38cf500d217c40bf83a10a4a1c3c388853301f213248ea84dd0f7a034486a917d21f243f42fd84e11af21bb416981bf0cae194c3518bc8a30f1c4c388860305ca1baa8bec7130e221ba437584e105ca43e467a5173956e2acc3568a90a2cf046c54b51519a2a1b241ec852d06760d042998ca90a020bdc27482d9154144d655c84ad15ad446617a81e9153523f60269240889b23f437b844d11fa1b242e68c930dfe455c3e59053081a34ec68f911924be131464a5119a64619f465648fd889a103447e83d90e2614b438885331a7a17d4853913519d123f629985250b9a324c26a844d07b210340158715068a1c4c296833b0e22060488c85f5214e16bc33b827111fa33fc89ac1e5122123f626188c3050623f288cc6811b5134de35187bc995b362437b8024992700ac389870f24aa1adc35e4c6b9b2e49546494bd383ca341223ec25b15011136a4985cd07b200ac38a83450e2614b419d8533008610bc33b93ef012201b45818279090e17d4226440d87e62f4c656847d211210343b8868124211dc63b8840107f634b23b8cbf907ea2fc2206cbd307e611f48448771195a2fd42068d2888fb32b45e9877107e611f46c58c6b08ef00ac29b852508ee23e423a447d88fa32b4015804d021a4d7a598d0e317ea105c6a2447d995a00ac292853308fa4d8469b924909b232b41f9802b0b9a18642f985f50bf22f4c3b8852d06760d0429982bb05ea13dc8718d5916623432871c40507fa2fe269bccad005611f447c8bd30ee214dc292847518d71a049ec447d805614dc2928c6b1a1611dc33e847c98d70d141998c6a995b32b45e98771195f2ff42028d48995b2f4c3b8841b08062fd264ed47517ea0fe45f84c0fa1c62fe42038d4497a71dc40158043181e4d7c3c38bd3195a3522607c33b181e01ac296806d02e201bc00d87710e2a0d14389834103022f4c6308ced194a32746a485cd0b5e09bc2fa825905fa356416d8b2b017e28c264ecc0f00da1dc4652806f19da01ac630802b0a5a0cec1a08c9d02e20bfc0f582d505e6285c05f8a9c97a7100c5e94c9d8ee20fcc2928533195a44d46c590bb1a6d2f4e607833b00d614b4036806f0ee200ac1a2853304de44645e985f50be61136280815306760d0417e852d02e2113464e8caf1942313412c848b03c62a0a226c44d18aa31648a88c74889b11346728d0119fa13a416c825f165911362268d1d1b3645460f184e923e92f4e19d834504de31a467a825902a632a467a833b06822f4c68a5119981e006c38a87130302397c2d785cd07ee34c2607c3f300564fd25bccb7908120fdc6a24b799a520ff4696477187e61dc45bc8c0e8ee31dc4103841b1a62081c8be50b58dfa1bd468484731a753a3e37a8d96981f1dc45f883f3040e2ff420a8c0f17f139ce37a8c08981f00ac68585d9068a0ccc6078e2f906209423b8c40f0ee1329e6028be9068a0cec13881e703712de601593f68ee300ac103841117fa0fcc9fb4207830217349ba41b984b629f20cfc6791ab900b60a08c888057067c016802b040e35241018d0d03721dc46de87130e1e1c0c5bc8d548ee3067c016877101c230b402480db225231820cfc7710056080c10381810ffa175c0cc819f194e038406d8c35225231a2653c0e101b638bc3818ca69c5f30fc8948c729a2f0164a454d03987e470c6394cbd8e0e329e3808d1e986f43d434347fd8e2a1c4c1d494448ee300b40158203040e06e438a871303022ff45f68bf5075218142d785d70e06302232dc679182100b60158203040e06e40168bfd0e0e2fb2039c5ff0e2a1c44241866d04d62f62016c4050056081c01682031a2a01cc72f82c58c061bfc6bf40738056081c016805d1a6200c4a38805d0ed243540398d7f0bda1ff41f08ca900f20b146bc9167090231a46b08d810cfe35d42de868f02d2441461a42c58e2a1c442ff866d04d631a42418d61040319e46c040738e2a1c4c38886030b6a1bac27081c11a0617a43368d78805b1c1c015802d1cbe180c1018e2e805b101c2f1802b0406076432d802d1a12347c039819b032a460c018880920a631f422480e101b6309488c8c58805b)))) (q (q (ReplayFast.packedGroup 6 0x1704688925f0ed6322c26e8d6b0992475449e88471a6d1706015801b068a0cec0fd81e317f233c41ee827525bd162608b844d0cea35c208bc0830056045c2c4867501be31dc7428bd31a0a30440f181531a49162608b8083089a0f64015858901be31a47428cf503ca2ff421893ee8b13045c07280830b12037c21a81ff03fa2f6462c8f45217631d437a8c728b13020c22683d900563a142c480490d4a07fc2e08be88d4b079c04145c180d6203a2c4c1e7184110d663481e718a9045e0158117086a361447c80e5187910d608b843501ce301221ac063089e18a408b844d08ee1a1c2068715068a1c4c19981810b9a341c1ef848318de09441eec0432211045e226847700c60f6408b84810106103401587150e261494387853303020f7447c85d30c9e0f842c4927f123e24a421a845103fa309447e90bb09ba2a4c61f84c912591626031802b11f20f84041858908a207f40ff81e7184a2f5461090bb0c0630fc37a8c428b131204226847707b210342188ba887c3039461a43dd889a11dc0318687022f12042f4840d00561c543898711030217341f085af090e24d4494844f08a2045c2e081d304ae16241ee84e10da216d40124589889e00ac00981af081a1c4c38787cb0f9a414c40d865d0b121a946c492550d7a47a454946a58e1e24c420691d50d4e2a4c086892c8b830d1419d8cf904e2096c47d43e1890217e42e6840d0e2a0d14389833b030218341ef844f08a2045c67c827104b62cfa08bc02b17e5018e2e08d3100c634d433d8d4080c7113469681171a72120408b8d390bd2113403185c11a6217346968477081a00ac38a871303020f7c3528453103e30a43e8809721fa0f84674805500ce17e48d38ca30252032a08bc06300563a14674808303ca078c08b46a58b8234c42e6844d08ee103401587150e2606041ef86a50bba17cc2fc8d3919d2186c8cb46a58e2a1c4c38785af090e24c43158d410cea34e42f4865d04ae096c96f8ce887bf2ea449486a480c71704698844d1a5a103462e848300c61adc3e6406380c61c4c38883e107be17742f684e10dd234f235bc81b0efe34e433a8d408b83020c01581fd03fe079c6848bf119d201bc40c8812822f34240a98bf08107113423b840d0056020c6968117190e49542e08d310bc6384435b8c290c16201c86a86d722a6317236bc0630906464235bc0a50b8200ac0418117190e0134226840d0d6e08d411e928d1a691ade1a283331a821b5c35b8a730ce2094236bc3d90861045e22680831a5a00ac08b8d3511f2039461446b78d6e34b208bc0f9089a020c23b840d00561c54389870f0e22060431485c11a62178c2d9860b100e1f0445d8ab7155e18bc5398687116e045c87a8d3d0dae33a245bc40d0056149438785330bae068c26e91731a75204e85a8d3c8daf435406883a102fe458c87c86d70db21d6456c862b15851f061ec844d08621706041844d081a00ac0c085cd0b8234b438a8713117616bc2f986b79a72120455845c19a5a1c54389860d1a8216bc33a8d3909022302041c44d08ee103401587150e26060454480830b9a22dc04185cd0b8203e4226840d005606043e086b70e261c3c35e47c181f21c5438985250a6613746b58c970992230c35240839512170401d80f9089a11dc206802b0a4a14cc04185d709ba1f042f1881325b635aa409d0d1208a369a3e0cd611af6113c2648abc81072a242de85c10076113420687130e1e020c2f1860b2326202426084c920a6434455f4083951216f431485c10076113423b83d9081a00ac38a83450e260ccc6b0844f155e22f486b84350f7a1f040218813035a08d40418d7921ea09448a4921b19e92a262e0844d081a1c4c3878a891aca174c5b58d610bc6464c26084c9157f1af46b54a898d46170407c86b7089a0f64206802b1512182421884c515652a262e080f90d6e113423b83d9081a00ac55f8a8909922acc4618431179200ac38a8713030223e42e986a518692afe0158451157a13246c48acb0cde35ea37cc7130e1e1be23b7c7111aea38a401245c180561494299876f24aa13542e04a898056362447c8c3e916f113c55788bd0d4b18342d745c180561dbc92a844d08ee0f64206870f157e35ac64a85c118621a9421a88b68d4b00ac92a8d6b0e1e2dac6b2845715821a9c55e45c1805649542268d6b0b8211dc2068715068a1c4c19d870f030223e46b286a50b9a325c71e88c90b5e17e42f98cf104e235a412d8a889c7b1c54389860d0b5e1a9c4614c978e1e22de55986a7156d1a961ec83a10e1e358421a85e3156622dc55b8aaf0c161a94315900a992b2afc3b78151089a00ac92a8d6b0e0a3442648c03729192dae33d8d70957f00ac3b79255157e113c2288b6b17922fce47c867b188d2f262e6840d00561c5438981811b122f242d785f90be633e47488d849793130c4614bc581ce2f525b5c451089e00ac92a8b6b178a309461f870318692f16015925511f2346471e8d7496d700ac92a844d07b2103438788fd0572174c6c4843122e52afe226847700562afc55e4acb9b2e120455d4abf8056113423b88bd081a2abc1ec87150e2614b42998181086217342d785f509ee141455f476f889a11dc0158c8b15261adc3b78abd00561c3c560847321b92a4e015844f08a2324447c8c168edf113423b8c8b0ede) (ReplayFast.packedGroup 6 0x4760318d29005a103401588f9185a45e4829880901ae318408b8e851aa2332c0fe84891a19045e6768e59023d03ee07d81170239047e0f38d72822f0ea4016849508ee1c4c0c086a30e021bec6c48da1022e180493f411d81f600b40158d7511f20f8207dc3a9005a103438a87130302047408f80fb1a6235e42fe85af0bae35ec72187c30ef2051c0a681531952323468a82a7236903ee07d81530e0e342207dc18101f61ff42eb802d00561c046cb8e8501be31ca07dc02d0c520ea424a840d0e2a1c4c0c086870bfa16bc2eb860703ce17942fe85b30e2a1c44305880920a64344000904b01f5047e08e83a90e2a1c4c0c08bfd180a17f42d785d7037504763148651005a00c624a8686805b018c211802d006204746a482b917f904761038bf5085e19dc02ac2611aa100c6016842300c600c46a48063124d00de686833b068217d42fc8d59223233b2018c207005a01546bc8d310062108c01b85bd075210340158345067606043478c350092067c1008c2f0c0a428c03e87fd04ea321483282d30bae441407584e1026a35ec0b08ca900b2047c08e8d1a840334546bc8cf50bd6096c81b419f805a067c10380551af234c423982e51af633d402d8f4929121e720cfc20701024d740f282e519e9015601682070402108a016c423005a015469c86791a810156016842300aa018c0cf82b90cb6301202ac02d08460154031819f833e354202ac02d084600dc2d9805508e60fc43808d9687e31c5438885fd0cda095c17281ff081a20a402d80fa80ab0ea421187150e26060402a85dd0b5e175c65e40558c1202049ae80370b66103490e860901024d7401b85b3081a182c4069143081a00dc2d98c910062346c3dd83f11a2e229406d948b089601546818cb0889700ac0c085d724aa17021f8c02b1a12347c3dd9255190509860218651081a00ac1a2852d06762c0c983809119da318413c806d04c22cfc0b880bf14690ae6015844c805b108c015802d089a108c01685df006e16cc206818105722fc40ff860b100e03441f88ce90ffa175c3cd43f184b62f6a172c02b0a5a14cc30290a300fa0fc417284fb20c90ae6211802d006e16cc206802b0d1e112c15c8bd50ed6302422a90531012332c26486f5230e303222ac40d0056458437a8001181a3c9c8c68be8857310342d9868f075218a401583410a66060401881ff199620248298c7d08920ae4024876b01b61c046398077012e454c68191e2857310340158345066609440d58c3f23aa305c15c8f5a8897112c206860926ba332c40587a51012414c211802d0bbe00dc32885b30056149438787110a660ed4991919308aa2f7492a84d50c522b3c559862f0d0a12b4147838f0ea9112e206860926ba332c40490530056112c3dd84c317ba4954604445584ae096c6178be8889710346658807102e2024829839f084600b42ef80370c3616cc031802b0e121c440188c7d0896115406d84dd1196460432c8759226a095c12d855b091e12cc6178bcf0fd51376015840d084600dc665880920a600c463e802d01b611542258807073e177c30d85b300c613742c445c18ffa31fa2c4c34506762ac4328865720e609c454044dd8e1e12b42c48567091e13743b18ad50ff215e22c4c8170e1222fc32e8ac70eb2095c12d855d0af212cc61787f7179e1d7a26ec567091e1f743b1882f0ff2349c2bc9166805b00dc031840d1a5213746658809101a414c8a1858917ea4c8c260840d1a2e329437c8d5523aa00b22c4c0631a52103401585890f76495464445899a5235548ea814d1911137603181fd03ce07fc6868ced17ea12267a290bb091100de03180371a9a19fc6ae40378056081c01b8d7511f230d4070844d17f900de1d487150e26060401b85fd0b5e174c33c8d92806f060401b84c90ffa174c839842522f9132601581e703fe2fa4226c42527ed00de264844d005600dc6c288f9281a30f40708c04806f10340158ccb1012414c26e8589006200dc6008bd71871162626e840d005616240d685d722c236222c4c043009230040708c3889bb1034015928d022e00a464044c980c6060469a85d3216a5242226c3a9081a1c5429b83470a5a14940c0844d1cba332c2e987fd171a1e4c6cd84731d1d11364049053081a00ac2268d8511f230f401b87bb22c231aa226c3a90e2a14dc38983470a5a14940c0844d0c022e3493f85d70e023622226c80701a211341d4802b068a1c4c199852d067614cc0c08c2f0c0a428c03e87fd24fe06948328251190a04d427d444d80560d14199833b04e2113433f825119f22f5c12d8bdb18011136206802b1a0a096c5ed8a81084a3042211c0631a8a081c6b0808300c635141038d6107521c5429b83470a5a14940c085d7171a11cc6b686fd1a21045e38a870f1e7d020e3808d6a80c7045c226808300c635842118d6b03fe07f40f38bf91a2233c47a285ee884707fc0fe8bf921763442031c44d022e2dac2e6811700c6020c2268477081a1c541a287130676149429981811aca16246b485e90c3613242d785f50bf235b467885c1186209c412d81e503c62fe468883dd2176497c6328d6b1916137424584228b8305fc2de83a119221ef486a87590d9a43e2264c02b00263a2c08b844d1aca16246b4861b0bd2018c2de808308ee0e84206834506661494387853304a2)) (q (ReplayFast.packedGroup 6 0x9d235bc7510fe11a9680c88e68cbb0dbc32e46a3835a0b3232ec34d27064e1a16fc29106061b5416f41b58da60c1c0da8f688cb73cb40f28dd68cb3154c26b46078d4e1aa4483456785260c341bd82f289bb065416644b3894215e21a7c34f02f221ba1a7c57b07520e9c2568433069e1d242b785850a9605342c484b2869f0d3c44f44b38b56166435e83a7289e22147e984c51de90d3e1b7857b0966185c428887f0616159c26e88450eca0e441a8834f1132498442b44dd86de0ea41d6927d24a21b2426e888c8bdf0eac1d392a68b83084c0d7448b8b82122c2408e948b833ddc2418e988b13153c2b787450b0912ce259857b85ca21d226ec56d09ed12ce1d483a7095a10c21eec56d09f10b961ee851305ca142c49f42e589c20b940a3814d096513261be90e08967144c28883a9074e24ec15c893e8913153c226c56d0b090b961d383a9089a11fc172868128f111fe202841b08223eea226c2e508fe1a04226447f874e0ea4a3c44778ae214ea226c3a9074e1134239c3f7080637ca0c9c03d0325115649e86ab121111366f78435881e37ea1f8c55f06e24fca1eec3dd07520e9c21a83f1188a160c1fb8d5a886b0f741d483a716f2160c1fb8d5c87e30ea41d583a7075a0fc4a37857f0af614ea1eec3a907560e9c1d683dd092a51bc2c0857d16f2311429d42e585ca0ea41d384348897104c4544435886a37bc1fe8df0886b10241fb8df885cb1044172442386225082206c0bf18290f7620685830afe0f72206c3a71f8e34b469583f18afa160481043e1893a128449443df8ae64f921eec3a71a7e35042bd902085cb0ea41d38417080a3ee2162c03f23a10b062df879081eb03d430c42b9896a1c9c918426189ae49ac26c40558b7e015208ec1ef1f39045e2dc81f31aed018e01e83ba80ab08ec0f790d280631804411402d80a200ac68792d6805700c402a802d1cbe00ac3c381171a220aec6b587010dee018a08bc6ff0e0e018e6b685f51ac10156015802d0bb2342c1a28333023a00b402a802b0f0e0aec92a8e5f081a10ac214841d022e00b4214842b00561e1c02a82bb1cbe103403186ff0e0e19e46bf8bfd26ba180c8cc420789ca32da08ecae31c5d045e3888c831a2a2fb46868e3b0c06339423f81ed022d03ee69280638e0e360202ac02b005a342c02a85d911fa149429984d9245611a423380fa80ab00b40158d0b068a0ccc02a922b08d220ea02ac02b005a1e1c1998341246d00c6018802d1cbe018c3018601023a01520cfc7071a31018e0188e3b033d00c60188055005a176401585250a6642ec03141bb9aa2138c6cd4031805a1764915819f006200ac68587130e1e1af40dd420183ce07f467241bb8e02191c6c4419f80aa00c4016802b0bb2342c2928533033e10b46ba81bb217623f426c8647245506ee02a802d033e10b40dd8d491cbe1034100419f80aa06ec018802d1cbe00ac3c38d0b081a42246c5819f040e191c6a64207821a0ccc29683410a660b2c10085f509ee191c3b786ff1a31080668a8201058a33d2100c1e321b63a446bf85fb1af1067e0168d8b2112015401585d90a6642ec47e91bc80ab039c015802d0f0e067c15d805517ea3024103870117f9067e02a802d1cbe17641d3802b0e2a14dc1a3852d067614941a0818101ce2fd45f682070ffa2e342fe8bfd17d20bd460682d7194d01560738054823f038c61a405587b2125401680551cbe17e4018802b1a163004323843921110156206802d1cbe0154073834506762fa45fe85f304e23014240825b0c1a2cfa02ac40d00aa039c5f48c0503ce3a4208bc76928e60b0202ac0e7005a397c2fd802b0f0e303437e8bed057639ca018c495005a397c31480e700aa00c408b8bf5005600b46858629068a0ccc128840d074e176472f80e700aa00c45fe85b3033e025c2ee83d904022fa408f81e7188217ec12b8c0d100a48b45f0420180aa00b431484950bb20e9c38a8713186d067e5fe84950e2a1c4c5ec8061186e2fa2018c055005600b46858629068a0ccc1288e5f081a06ec01885ff033e08046308d4919da16cc0304201806200ac0168d0b0c520d141998251033e397c2fd85ff00aa177420682010906315463a8c69086a01a42d9860b100e43548bb4201805a397c01885fb0bfe00ac6858629068a0ccc128819f028e0cec1a2826f06820bf410080df18aa313416d8c7484032cac1418a9c806318a402a8030833f00ac016878700a20e9c1a085330302067a0ddc02b005a10849fb419f80d6025c882909b024e491c07b4055805600b40738e5f0bba0144206852d06761c441a082070be617d42fc811f085a362c04893ef00da45740b882fd033e0154241848118dd067e5d88bb3170a4d34529411f97ea30145f4861b0902096c8ce90fc823b14b419d8711068214cc0a382f32409045e2fe868681f70d14199825080c723f426c402d80c6039c0164063805a125423b8063081a1c541a287130666060407d85cd040e34a45fa8d07022e3534128844f023a35441ef83dd033d047633a8d5c822f018c103867b1ab903ee03180fb17ea00b40318d291a9204746a68043092a11dc206802b022e30b408f8ced1ade4424630411f80c600b46a4811d092a047c343419f890a318208fc063005600b474280df18c1045e2db868f01ae045c6a88e8518c1) (q (ReplayFast.packedGroup 6 0xac67087d1101a05ba042c0851b5214b419d83410a6603ec6a082f1196e13ec27383ef1a0a0bf416d8b87081e10446c0858b18210bc60428da90df648fc6c040fb810a03ec2fb82f11b5103ee0428da901f60bc637d8d8081f71c5438985cb090e41ea042c06d0e261c44300882b196e02146c09187041e1ba468284e100ca03ec178831723410bc6169806d005633846a085c50b1a053c64c40fb810a360430090510e2a1c4c03884871822172c2088d40810b1804042901d182102164158cb700da00ac670802f03f2016420d80850ed203448c381bd1a0a0b4c9c4406d80da349407d820f102d01b60368c11100a3604274818305e235743fe802b19c2349401787031b4a17546a084130b9e364c1f78131196e0164160480589d2060c1788d5d0ffa34940158ce100da30440fa802f0b92172c6d28d4124761e5c3e28d1a85e3004c274818300da34940158ce10e2a0d14389833306820bc46c085f90b5e17242e585c7282e36949088d93049a0a9411d8aec85e30f6427487130a5a0cec38883410a660bc485382f685e313a41788e1c89d30b4c692802b19c201b460881f506760d0468282f505e620ac6ae91630f42450c47244e5817e2caa036cd25005633841a2852d06760d0429981ef09ca01ac037807100da31dc1378d051aba32dc179825905aa20146d4850109d22cb2318ca8d060a2a3a272c6311a0a41cc389852d0e2214cc27290a709ed13966ae880b09ca34945d388178dfe36a2272cd5d1a4a00ac67083330a5a0d042998cb709f213940a68c99058e0a8c5b6480b8026060c38a871308060fdc6c08d410bf2172c2d746318056338469281ef028e32dc3188d5d03aa234c3ce9087031d18c619d834103660bcc0de8cb7036600ac6708d2503de14b42998da909f6139c854821923e9063e0158ce107fa100c1fb8d711b0235049248631188e063c6c9480580561c4c3888a7d269e4ca23e1c33b06821b2417a8a9a8f8300ac67087c103de34923e0c02b19c207c40a88c108f231274803468f896a135232ac01304a2093404b906c8b57004c1c1822705263d3497c815f28b64c6c01393e326c9169e19e832f058d168600993448753470480790c4869f0c448fc4013869e0ea4009817a875b051c27e43a990360ea41d6850907be22321c2c38502520c44919445589d236a2172c1f1180903d61bd845480430e043e1401b86fa40fa009c01302f2224c07a8173109a227c42e82550f16210c8e0887e8027004c172801b0042211483445998aba12ca2bdc747217d1156186923287c3485c0ef81f91efd0e9e1cd8220802705e444980130a861e44a2f88988027202c0bc8893102e004c24a81791126157c2bc87f520220e9c12a885d06fa404460a80bb05ca168400d907704e60cf48d183151e950eae5d681ef03e6076c7b243a7874e217413f8856874f004c1d3868100360c7c1be82e500424cc419781730ca90e9e1d3808f0af50e9e1d483a7086e15ea05bc3810e75004e0bc889300264c441d5857b2192143c44240138af6214422a875100260f842cc8617035a3b1c0098021016e4bac73444558026008405b8179112603d41f083f310d2214430b8d071d8e11542d385990c9e1f0434744558b4216641d485ab074e052c18a831b02a21bac35f84db09fa11544028fea8d1f0b941d38f9f1c8e3e847c385bf0d1d1f062d385990c9e0e9c43781ef0f8121be7e18e630a1e07bc11c8d4290d30ea41d3843290c738140ef8f7887c305e41f0889290a30b942d385990d161a1c3a8864e8fbf0ddc32b80c10fbd211e0158cc30986336a422c173019520ee01594228fd70d143f54829a8723b1a40fc1f103b607cc6f042e585ca206e1a788928f8322f4464862f115d0b9632882e5102e206c3c8943710de206c40b82e50ca21f0240dc2e507c1205e07a889e8f8305cc3e04813847638e2407cf5903ce3cba3c9c55d0e5917be2bb84ae85cb1e4c2f7867905c91e4e07a889f0f26194444c85431b1a0dbc1bc886f101705cc42646078b6e00f40f9921e88ab181c22a4805921e1b4c36a89408fd700ac12647dd993a38523e6c02b068a0ccc12647c386ba2a1a3e0c7911b1a0de4426479b880e37c2366c38b0d9903d607a850911190b9662f8d6281eb03d417288690f8222643a1879a8f830e9c1a88543290e1ecc41787c085cb15c41d483ad05c91f0663687ed16aa221443186a11d051e6e2b8929f050a21723bfc4970af10b960988c2283a70d6418d8a5c823b07cc08e41b1a2e21fda07ac01b004206c417280cb0efe03d445081d30506229a07ac0210036032c0e980f511f60a0c46040f58036008406580bf0036074c07a885083a71d2c1c0866718b61b341398819065e297207ac5a10b320ea400d83a703a61f0452e8153062a1e6c07a84628f830d6c1448283119d1dfe17280210036032c0d888b5050623cc33388b524f20a2446c42e582e621ba0d8c1b10efe0b94489477f8c2e023c57b41b18b32004c9bc835b06b206c43bf83130af6185c92c47a5a19e0bca3bfd37906b60d6400985990362168400d879b0cce41bc18f82190c2e0b943bf479b8e960e04664873b0ae24f4a3c9c49d10fd1e462a0887a8eff237c13f88f68edf00ac905474586c61914391472786c6483a2f7c5550bdd1c262a986f98ea2191494a46cd8cce) (ReplayFast.packedGroup 6 0x4504674806118b906ee292853708ea021401581bb0416176c15e82e50106004c172802b0e2a1c4c227840b040e246c3438cdb0b5e17ec37a8cdc85cb004c01583450666093438a8713199e358411d844f161e23841fa8687291e16ba15ec0130a4a14dc23a802b068a0ccc12687150e2617742d782bd199e358411d844f11c10af60c185e51cb633c4227891a841702140dd85250a6e11d401583450666093415e820b0bc2179472d82e5089e2c3c11d8cdd230e32ea172cd6d230e33c215ec02b068a0ccc1268085199e358411d844f08122c3a105c5250a6e11d401583450666093472d85bd0056081c763844f161e0a24015870f0c16487c404803b20a631ec1da82bd09821b02103c5bd007a08ec97741bb80561c3c6b28cd31aea00f42e281f3081606ec10391831012414c84380630322130415086c0840f17842f28025230e33e20ddc0131aea00ac38a87130bb636240dd85dd0bca16bc0c18cf8837700ac66985c5007a460c4049053210e018c3558190810b004c036802b0e2a0d1429b87130666149404281830bf2082c8c385af0cf644fc2e586750d02093423a81bb040e0b94656802b05ce336c37b8cdc85cf08ec5398b0f03e2113c22b8bf9228230c2172cd3d0dee34ea103c5250a6e11d41728d2d1a6a0b9c8a0820708a630a2173c77120e634a2172c0130a4a14dc23a87130e2a060c2d785b1230e10246b28d6b1ada1a446b4802b1d8e05f41cf861b0bce1d64408878f233651b461881f122822fe2103c02b2282261c11d81f9847a30720ddc013010a17e4105806d068a19d419d827525be01bc3409073227614b40b887130e2a060c2d785cb227e461c1a2833b04ea1c445bc81bb03f207c460486f7181907e65bc85330a4a135401585370a5a46bc763884722722eba0ddca1b15722a041d48ab0810b01b404286750d0217dc103867b227e46848ff80fb868a0cec138802b066609340dd81f901f610442048bf881f70b94173823b01f611f467c42e78a66149426a802b1976211c12d8b4085cb14cc29284d514e62c4c07d884683f300ac1a28333049a335c1728c051ad207e420b8a72840f00ac1a283330676085433d8271049a0b9c6028d6903f2105c46d820685cf0bc40158ec719e20b9c6b242f18056039c5f48be518020b9e12d823b119a081e3099374837734b40c7c0e717e103ee0ed81f117d10216036867500da021407d814b042a0d1419d8271002614cc29684f70e2a1c4c38886810c1e184c87185af1242249448e88f50cae06ea0a5c5330a5a13dc015834506660cec33a867b0d0209c4126814b19e2340467e83fd0902138c5d8414b8296063c0fc825b15022a0c1ed8a8483f300ac66b823b1b09063e01581db04f63b1c66e84e307fa2d0a0a5c02b0296076c66b8cdd09c6096c572414b94ee29cc1ed8a7881f700ac1a283330676331c67680fb0cea19ec1388d51049a353412d823b03b629aa07dc02b198e076410a8bf5005e016c33d8d4d0b7e08ec869878f01a23d2433a8d50810b14b429982e680db00ac67080851aba03ec6c0818f0f8232640a58d410b8a0fdc1db87bd21aa01b4682806921f245dc27082071b5101b603680851aba03ec6c0818f0f8232640158ce1029635042e283f7076e1ef486a81f918221314299852509ae44ec1f78f45196e11545da41f9805633840ef91571a0a461c6d4414b802602146ae80fb1b02063c0ec806d0b9643046d485ed0f8232640158ce10e2a1c4c296853309ee138c0fc841312421f3c2d7912f0bf234140ef80691822052c65b82db077107e60c780851aba00ac670880b03b634120c7c1f901f636040428d5d00da14b43888533031e0bc420283fd182235c410a8cf7239650bc25584f70a162f2a178c02b19c20d1419987111a8248441fa82151ae219f41268d93047629ea0c7c0fb1b020214036852d0a66063c173c20f040e0b9c27c418f810a14b429984f71b520bc40fc80fb1b0202146ae806d031e32dc6d4833b068210144058c111a0a0bf410a82db1541063e0fc80fb1b0202146ae806d2276341436991630f3a421c202818f18210bc607d8d81010a3574270820709c636a2103c7130e2217d437441f981f63604036871103f213841038d05041616d44858ab8840f004c07d8d8103f21c543898711040e367c2f982f10c2616bc49284e10e261c44374890a85e3004c07d8d81040e367c2f981f909c202146ae802b19c21c54389870f0e2222e455b8ab9227e16bc6d285b10b963504178879d22c60b4c36c86f31b51081e103865103660d1419d83eb84e211f2103c0130ca206cc07d8d810e2a0d14389833b04e2096c47a935683f303ec6c080851aba01b410381f91b3e17a420987d30f460fbc1f58d0487df14b429983ee882743e41f18d0500ce44ec65b41f98026081c07d8d81010a3574036802b19c21c54389852d0e1e14cc2f981f911722adc89f85af1b4a16c42e58d4105e21f2c87c8d0507df44ec8c3850085e300f4829908700c61ab40c841f9842a07e4608420781f636040428d5d00da2ad410582151a0a304403490f90fa61e8c7a48d9f03f3039c33b8d7081f70bc4036802b19c203ec0f081f91a0a3d1460840fb810a3574201806d0e22461c68280fb0dda0b4c173820722d903ee0428d5d0806178c27080fb21f10bc637d8da881f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c46aa405d8a66149426a802b195a020c65f8be519b6330c0fd805d0c49020e387823b15da29cc94e81ef1a3d00de00987150e2600da031c0130e2a1c4c1998341282e00de03193750b5e17e42fa86811662183c0a5803717e9018e2d1944880af00d4000802b0e260ccc296833b0e1e0d042998147029a0b1c031803f1c620bcc10784fb0b16015c999808480af14cc29684fb00560d0419982c7010603440158cbf194233946918d0d00ae400a068c33b06820bcc06886ff1969034601580d11a0233746ac80570be24732068c2d909ce2d72041c6531905018e015834100020ccc163806d068a14dc2928533049619ec0dd8063010633dc26b80d10b9202145768af1076234ec2638c86810b00ac04240d18a66149426b870f00560d0419982c70e261b1434080d1010b021465f8cdb054e31ea068caed11a24dd45bc4085a1be0a941548c828107149429b8345066600ac125806d0376261c031c68108f5015e0f781db19c900d6000806d00560ccc1a08d1500ae018c9c7821900de020c04282c7002600ac6678c8d007207bc1a28333068214cc0a3808b195203dc0768027006a30d41258239031a2bb43ca80e50ef2358407f85830a1a2bca01ac093191a00ac667817d012e31a402f90cd1a6200d423480df1ac102160a680568107015c0158ccf01a23452031c0570056333c68a81ef010634c4031808501a22a42042c08500ad020e0158ccf1a2a07bc199834101c6515c04140e38056333c15282a31af6473c646406380c60fdc6a4406380ae00ac6678d15010a018c068c2a319250216015833306824cd2031c02b199e34540f7871306761c441a0907301c633d468a833b068235fc17a879e80af00ac6678d1503de0ccc1a08bfd044200bc02b82c91af60a9491d8a910f1e0344031808320e61f72041c02b199e063c536823b0472020a031cbfd0056333c68a81ef19ea016c8808f491afe35e4077867900c5015e015822117fa333c68a81ef00ae045c6b0841720e633d407787c31afd015e0158ccf17fa088468a81ef1a9232bc02e88b9023e02146988057191a05146bf814122a10516009802b199e00bc38a87130c0616bc2e782c11ae9047e0158ccf1a2a07bc1a2833b19ea1f0c6bf89110bf60fac6bc411786760d0408b907301de0bd208bc02b0442345485180ef19ea35fc16b802b0442333c68a81ef068a0cec0d986791af209c40dc40ef8e260cec388834101c720ac30082f30dd50216015871306661c3c1a091cf0baa0b1c35f4083986a1bc46ba4001800201b41cd8583222d01ce20d80ee80c7303c6b08bfd08023522000c153000100d6292853323a50006031818f010a01b40158083028a00d40008ec7199e334c5f28cc7083216cc0ff8d7714e61a1c403821b21aa1b5c0fc8c50800300ac3888923181e07cc2dc8b1714e6086c0718809100e421c86a87fb000200bc5fc8bf51b0646440398c0481c707cc0718d450bc605ba071c1f3022e05bc36791871ab100d60a2818f0e2a1c3c2e886f10c9e19c401a8d61023e2ff201ac01301c600ac3898711181e07cc46d8b1714e62c44967821b0bba07140b78adf1012195c84380351879038e01580e2828b00ac0a286f10412038e7638be501c63072104c239178a30c20a2c14501ce08220fcc7150e2217fc0c8c26b0cd9020e031808500da064404181f9041300ac5f2823b180107e6036808500c6064404180e7028b20ec6b2408387b200ac49181f91d8e2fe40f9802f0ff61e3c068814519e2060c3fe85d5010507e60c881f91b221a1a0fcc9230056063c0fc8be503e641cc5ec802b068a0cec10d826f17be2fa20fcc02b083207fc5399073043506ee01581bb03f2334a0ddc23b047230e20a2c05b028906460c7802b0e2a1c4c38785d10de2193c33894270436248c0c88bf901c230c20c8c345067609c40dd81e7032106ee0158be9197633f46a58c20832300ac0c881bb17ca038460e41bb84722f120c8ca7314d6106412d8c04831f00ac1a2833304961bc43f54063810a018c6b08d31031e06440738bfc83230d14199802b049608d466785c5007a082467a81db21a61e5c3e28151191a10241db418f810a018c6988d610812021403181bb00da063c0158ccf03e22ff40ed8cf502a2323403781831a620d1419d85250a66135c2628b13047209ec61a8b410ce2082c13a418f810a018c698802b199e171401e81bb0e2a1c4c292870f0a66063c32784491a661f1c3b0819105421afc6bd84d509860a84389870f0d8a2edc3548d7a831f02140158ccf0b8a00f4292870f0a66173c9668d7b22c21f1c3b0929d0321018e0dd806d00561c54387818f1d8e34b401e85c503e619c46b485df057a396c66586071012112482990870c9e018c0c885cf09824a746b542bd80563b1c0f98d2d007a08d43fd90871012396c665418f82a6063a105c013007e0d04299809727f1063e03681bb031e102c073820b0ce23012105c02b17ca07cc01e85b70e2a1c3c2ef8ccb0c0e20242249053210e018c58d8191046a193c2e786ab1811063e0a9818e841300fc59941bb810a00ac1a28537066614943878711049a11d40dd8d2d198634c469a817d0b7e08ec0f982bd162a2c5c58788dd14e618ac2298c290412086c5f89187005e34f43fd85e10d961642104c20904150af672d8d308417) (ReplayFast.packedGroup 6 0x76c45688eb0e2223b400088d111d2150c2ae86170fda4e3c416831310723fc446a423d84720ccc387818703020c6c163810d26b508e60c2818704720d742d5423990a616bc1cc82390b66060411e88128b67004400f80ae8b5f06140c385ab8b5e0d22267c5ab0cb50e5e35488948473001c81882390b660e5c0b984ce8b67060c0c08c48872f22b413f88b102e6392211cc23902e6133c427423984720e5c9c742398b6e0d641a581810b660394763823902f205cc2dc45b38022007c05782150306061c0c0808f0f4a05e40a3814d0b66223c25188708b67060c0c08ec71c7e391c71585b31c4916de008801f015e0d641a58183030e060424a85b7072e051c0a687a502f205cc2df8e351c82392c71685b31c4d16fe0c181810b7208e47958f391dfa0b5443245b991d623a4a2c88a28b6f19f418f938e8b670a8c48245af8022006400f80af008116ae0f881db1bc5034e1ad8011030a060400f80d3144d16460ba88488b1b49cc83d458b894e161229bc28b10a50e1e2d181830b5a061c17982f9070e1ba2286c8d10d5223aa271c32b05e5133e144828d0506235c466837d1c91121e18093c488fb18cc23e873f0a3e14ac82a832f0c4d11f6195833720aa148c313433f839e133a158c6e1076d0a3e0458197042d06f63338740833f1ae48ad41578bee38ca083cdb31b5637140708e188037095c1c782350036516c083837d25f2089c1ac833f263606f41ce819f05960b1c0ca867502ae293c24381810b5644741478937080e29741588aa50daa2b4a203c52f0a6a13da158d11d02b60ac43698a16851f24dc0038c0b1afa355c69084070bc63d04875828e856319442978535128a1cc408988430a021e2c1588c4b081a2a72158c40d1589006e083837d25f2089c1ac903122fe006c158900d034601240b781bc85630df41ac839d033e006c12482cd044e45fc2e782070ce20ac40b99104840f09d40dc826e8037041c113835922de092c23e84e30342174c1be920d003618742f9820689c70df41ac82270496408c0d08107203611f42718179012240c4159916f0ba645fc1ce816f25ea19fc751811b09d3127425089ec89c7041c1be8359044e092c0d090231e9a406c159916f0ba6067c1ce84e3214619fc21c87530c8e0f4c26d811b17563a8a271c37d06b245bc1ce8671003511f61ac837d22de0e7433882b1a0d201d400d419f844e041c1ac837d033e4b2ca2d8348833f041c1be92f9044e0d641ce8047037a19d41be8227033e40341ac810705620d240ab8487008e4be40de839d0cf211f2243c07700fa09ba23ec227033e40341ac837d020e0ac41a481570a4e11f429c8475149e068c0238439021a0f5223ec37d044e067c8068359020e0ac41a4815f22b10d062398dee83df07bc1a081fd03f637521a0c1ef1e6e07fc6e741ef83de4c820cfc37d020e089c1ac804725f206f4338839c820f0d641a0870f0e2600ac164819f0fd6173c35e8359068200ac163837d068a067c125931b073a041c23e419f86b20d0401582c705921c541a285370e2614941be839d090e018c05a827504de03ec0cf85d50cf211d2252c27521de0822243c359068200ac16382c900021c4c387814d021a1af4a0b85cf24f64d74240c1bb12c511f601583450fd6092c33881bc88e3005400580b082cb30ec0b2445585264a0220cc2052671104e086901688030a4c18882ca87ff10fc24c87750fae1d8c0748459091e02041d783d9086d0fd62e4905887df10343c1879085cf0b9c39e43eb8dc21b6c04243db8abe4bea1dbc5710e710ed642090c4848f090c123834885f717d434d808485eb0234044802685e30ffc25287e323210b9e2fd90550c3a038a172c61d0bfa021216cc56d21d10b5e30f809b088d004e00991448583004c6ed42bd80264862154c013248d0a96009864c84a7004c9ca41278026049a105c0130cd10826009928a840f004c90a4201802647120fcc0132569073e0099060837b004c64241578026055a0dcc0131835067e0098c02831f004c93f416f8026363a099c0130265052e009906a828b004c95e411f80264b0a08cc013259d045e00992ba81ff004c88140fb802643d2077c0132185038e00990bc810b004c2d740278026009a02cd07b0b3a111a017c05901da0464017407380e24252036c0430b81018e023912880b72a9c1458a72806f01141e84035a3de0bdc0e7402f805e46ea000c037006a000402d87130a5a1c4429990a71c75016e8398037806a1824000806d00560d1419983410402018c10e805b00e60214071803708362f94604840f17e217548e7867f10620b1c5ee8c0117aa094c151823f14d9038e20d8bec810b106c5f4403780560d0419986a10592182410e82010676106c5f282a5080600dc5fa882b05e62f8416a8a8c80b700d4000802b00c61c3c0368333068238ec65e808500b5034681a8cea810b473c163912480b71c1c0158cbf17da339468485e500b6314c1038d1d0ce2067a041c301266d018e0008035028e0cec1a082f31c76017629687110a6606f490240578d82449426b4037981a00ac5f28bed06760d045f482f503ba1e7a01ac03500ae01b400080370c261c3c3898063266600dc2e585c70cea1a0402e907301f50176015834506660934389852d0e2214cc17d80fb214e01746868cc71a52)) (q (ReplayFast.packedGroup 6 0xc1f5461b80061952018c0030061182600193748583000c160460780061a62154c00305510a9600182a484a7000c12941278006049a105c003041508260018208839f000c0e7431380060c4a0c7c003031d05be001816e8267000c099414b8006052a0a2c0030289047e001811e8233000c08c41178006045a2f6c003104503be00180ee81c7000c071408580060212013c003004d179600f853124e517860f88de48bbf07946ec458d898e00e42c645dd8ada41922edc3610d850f8619c852f0e7d07b61f092171e5e07b47ac45c18f6e1e422dfc54b095a16122dcc5430f2116de0cc8d988b67342c02684da8b5f428ca2145ad8d16187434645ab843e010c10c42ed80de010c2eb876e85d30bb417483488b5303b402f87568b470a6494b459b80fa11f22c8c41d05a1163607685c28a6f17242e38720848b091412082ea823b047476344738ae214da180c34d0601007e2a8801e848f00ac123444b880a11ca205c40b089514de09893aa85031854140450d80561ee223ec02b241911362a5844c85f71d0c23e4187830e0bea232c35b266106f61c581bc8733152c34743978b92449a0fcc33703f10b5e23282d680db173403643878c7640aa1bfc4251ea10c4e387932485c30e0c17042538e1e094a152c2a518bd0c0618087b485cf1c4499342ab866a50ca143c5c727cd0a0618e927a84fb171c99e427b8056423212fc3630c71096e18e930e83f30d140fc42598ae20fac39e42558ae20d741c0825483e70a6c34f41818a8225bc0f980d30302096408f942484b314244ba42558e8e0b9c2bd4225a6aa1ec20f9c53f12e506ee3a1931681a7150c4bc40118532048c88f40038022034c0014185846e3afc12c8f82800700440c28a2706c6000c43541858022061443541b58e1e4eea0c2c6450005060e0ed81f31efd04de1b18136830300441b18645144d05960a784d682a34a4c2c241158cda1a0a07cc56f062500962b792a280470c0400cc35120261c6a001c27d10ca0da4182802300061b4c44d80190449008e0a8827d10ca0c1444a85a30b36060c0c285ad0dd6006444086bd0d4e3d9c7da8737221e3ec4138825b10b100660a8889504fa21941a88181003205842c89487111e1ecc2a1882f04aa1fb4350932d10c10066011827d10ca0c1444a83510b3616b442480190d7e21841cb8291070e223c80b80f905561e9c3d9948680332124011815104fa219444a8181021a0b34350837f111e12d42b88305112a0da41a885a300320e6428b854902ca21dc08982808007008c0a8827d10ca0c1444a8369030e060479e81b505420094260810d058e3b741af800310a642443f381150476361a08ac4c109c2168c00c888f0a2a453c16c4025912a166c2d688810d7a097a011c15104fa219418285a30032008c2d688890dde1b54012813f022a2122012c27d10ca0c140a885a30b5a1bbc44486d51f6e06d40c0818704f60434163835f004a0e3c0b0908b0b221d52012c85303023cf4338823b004906d62cd85ad0d7e21841cb8fb282a3225413e886506a2054444494870f621ecc8088839105e3af46718849113606ec1438861072e09540da4287863a0d7c143884e82a305240a84399860a22541b48351290e08943d99017105e4bc20a8c89504fa054444785430a1a21940c38181063a213c1bf86a10d4e220408682cf06be0a1e143885286ff0d441bf825482a322542d1859b003216b42b681510a8e15241cc888110ee1afc08684b50503163491841518ada09f444a85a30b3616b4286831d109e054435e915d050e0a04375885310b21d249124151863a213c0c181870302104c44086a7050e133c42981512359143613e8865112a0d4443087ed06ff20dc3b2948684fb0dfc13e43998a8e22040a7901684fb09f444481310306061c88f828510b10e1e2a1835106121a943f6437f862e0a34427427d84fa21240ba8509111d09f644a827d062221841cb8509111e0bfc1a8865d11ce226c3d9856f105e1c6c2a4887706271d2466f427d89c20e1c089856506da22541a8827d10c20c240b2427d84fa1414440427d830e060408682c706560d7c429816104fa392442c427b90ca222444088950b46166c2d686bd0dde0c1436a825f8d4e3eca12ac54316a906ee0ad81ba847b305495f8730847320bc94c42259102409444a41bb8e220e3481841b590ca2184447888905be1642008c537002221aa08ac1151e1d0046008837d070208940dd831b002216b41c0837b0b461bac11c837d030608f412a827f036a22b212ac183030222c436983071ed2076c79e423da80206ec0c080110656061c99a4239837600441bd832b030e060446a823911660c64163814d280108e61bd837d04f623c20ddc01106fe2124008837d070206ec112c8ed04fe240a0ddc0110ad605641bd8367037605e411c823d04aa0a4438687850f1608944218fe711d108f613f88d4847309fc46841bb80220df446688ef06f60df447883810b4616b40c086eb0da60c0c11c818b11620c7c0dd423987263cf211bc25f04b63a6a0ddc6d306a60c0c3d682371e79007e25490e6802308e411e83130b3616b438786bf0022007c00080af037616a42548861072e35ac0728c3e862708f42cd85ad04721c3c35f850d1b4a1d4c0c0823d0b3616b411c870f0d7e143466d818319fe) (q (ReplayFast.packedGroup 6 0x1a5e0e78c5a893316a424c9261104518b60e5903289331264503447d88fa09ca24cc49910451796971801f0bca511c36b44998b521264316864302f518b6316836303761c7a321d029026e175c1b18643205e0124113815b094a0e248fd81b519a21a5c0b78691870e0212316c9a30bce27ea24cc9d90fae27643e2836f0e5616a41b186450f861a4431694370fea19448088817026e089c8178049221209d41c484988f8b16a43f187c51416446c0bd47e38b520d8c3228817026e089c817804922121b345054009a25e00223e1c54113e11ee69b387b88b5328242d487c302f2208a3e2c7c510351f0e2d481790b52205c4ec828d0f860094505897512b64e9c2b587ad13911f0e0ba85a88e3f2e941428b528b53281c3e185a90e3e2024403471f931a09fc4d145a9940e1f0c2d4801b02e6202440145a98f8620ec0b9871f0a860d6c18f8a5d107a1f8c3c588430b52268a41eca5b147618e4533483b92ea0a0c4d147c38f8605ea415c4af0d0d1f0e40b87c3104727643ebc28b13191f0e4ec828d0f86281c2a189fb12ea282c2ad849d0b720dbc6c687f50ca220e49d287df0e5d1f0e1c48667207e06cc3eb835f065a15d40de86c90f862ddc568830127722e2a3e1c7d706be150c4fd87c3209e1e4240dcae5050a2c2240bc9d9050a268a259c3db20221fd42af85410965204e23891049023063c9ac480b8fb21e421d1c61307464b523dcc74b0f71201e12b8173100e200c1ac831b14ba256c4c688870b76282a404c49d13f5201e2ab944d100b1d2c94f48038a86256c83187c2836306c43c847838f221e0c4a147fd8a8615e482787f28fbf5044505471f8fbe1c7a3fdc9f1015226323b3c55f0ece0f6a253c4a724251fae389909c8933256c85989fa87f702fc24c83fa8b53282c8e089fa82af055c2d4400982ae00223adc1570eb51f8e60a8b53218a2f0a252c38902b6191c1af82271b4645bc8bf87cd015a05bc97c84a48fbf02f405f8b488fbb0394710462d8f2218b23ebc2270712056c3888575037a199c98f8349207e1a6c17586ee8d2312742508bba8c5b15e42ae8bc28bcf127432d45478a8e1c6a2ddc15706ae0de42a185791b1a1fd43fb9011107220bc2068ceb28aa1c7434885e70b7618b440147c585162ce23e1c7ed136d19a60c786688f6f150c3db47c182de09d23dec7590ffd1ee633383e1071640fc93c8c5b0e220d6c6478ebb24491ede3f9904f0efd06a60d48fcf0b651ed6149830f11891eb61a88ff12012521a3d5c22707063d3487d917f0f9a07340c747a786ba1e963a8831b2661006e18d801a8f3f1d0c39347318c021cc23cec57106560cc439f92c904b11e5e2b884b50aa61c3c39090550d6a0cac1988259258e1cfa3cac5d5079d1de62a980ef0e411cc683290af00ee313a386c35d0e8e1c92192c61f20a90bee32f82fa82af055c1928890874b0db481243a381164dac043802682e315cc0998170874308ac1148fae864b0c9429f88830a2621cc2a188970a8221e4284811f11150c9643e849d0ab60e941d185790fea1ffc3ed87650742194428785091106222c386889d08e615c44338cc910da0c94a43470d8ab615e43fa87db0e6202ec41c83a507461c348e087ab10b60564980884a8eeb173c3614771989e1b2c03b809f04120332158c663056112361c686e519990e861d083a30ab612323b7c38d21951cc61d083a3064f156c2474325864e0c943d546cf8cce4e920abc1570d9d12163988485182915f6220808482af055c4398175109615f443e47698ada45721e6c14b004e0f3426b457d893615f21f4c3e920fa164c00583d28ebf0f4c1cc47598eca4e5a2bec36d0af91d5e30082d08afb02fc2be47418b2a111a39bc74f0b091bd61e392c08de704ec37293c282af05d40ab46f185260c446b3415782ae212a2a3c6a10e3a18a49094157895a055c2a386f10b121bca378c1570de2162424a874106da21f42bec3a1074615a42be46f18a8e22722bed0752165151e0ab874f0a8e21e40ab8c5f0d9e0a2c42a45478e8215ac60a87890ec621f41d083a30932123a1cfc35111cd055e44b86cf0dea055c3a4856f06da1c2c0ac83a507460e7c3af8785216621f21cfc53d0a921614253887882af225c37a86cf02c20e7c1d0857d113a1bc429e85490a8e21e4441887d094e0efc05f85851f7e3abc29590c9263211340ab457d912e1bd436785810afa160c39b889d11161b446a98741817e21f239bc89d0de215242a3887911062b3425a83bf25da05040a6810d09f60e5c21d46f58ad215ac49985650ad2155c367836d0e921bd48128305125e431c48646f58b7e24aa2c5c54d0b151bce0bc89188de31c2c0ac83a507461eac3af882d107a2d5437b8cea8db31b9427e46d78886052a367c17910d91b2e2b992308d8b0d6487b46ad8c0201ca352c1990c26088234cccb3238d1a3e35980848d0708240b84669844e0cb414c824d205e0124013465b8c7214643ef465787064a821fdc43f02ce1e143c487d50eea1d8c22c80e907f6123a32ad43b128d119e23393fe8ca70dbc1a8854307221bfc3829041287919362bc855d0abe143c532463986ee127432b8d8c8c57191c8244625809a4d7a30ec03f221109562e7861f0109000e001825484b3000c12c433f80060cfa17ac00305e90b9600182e487d7) (ReplayFast.packedGroup 6 0x215a24bca050bce26820ddc1bb24ee1e443fb882f092e124e14289a6817315dc0bd83df28261e443fb882f0fea20e400f835f02b602e411383891b4645fc0b7827104ea4bcc314864510ca063c9df8a11039a50d205cc3df28261e443fb882f0fea20e400f835f092e02e42498645051a0a144b289a9032a3f9c886899726e632ca05cc76f10ca02e49b9910926560a344bc4497850a2d5435389a0817315cc1c687430e7a02e4399865f07d5124e14289a118da269a21ec96107b626a21efc50f13f10c96142899e84bf144c28789e4836f0e1c1f5411f8a2627a2011c55b087e125c247401f90ea007c19281b713aa156c24e8951017e22940118541023e274a0dbc3df0ab612742b9815b10ea0c9425a801f114a1c3c2a9853b087a097c4ef811f13a615043bf87f510721f6c7f381b7137d097e00f832504be22921efc01f13a9008e1f7879110f2503c4ef87f506e2044c2b887db004626fa192c01f054b143c4eb41b7996604ec05d87270d95007e43a801f093a12844d989ed036e1ecc287882f13f24a6408f89fe836f020c9cb9385051a2714500836b12e21b3c4cf41b586c606ea00fc577003e05ea011c6e511fe124c27e401f82b621d40118599036a007c15283630aa604ac3228897036e1ca2189c32506250a9625a855b07be2bd41ec86010d920a9465980bb0a8a14642a1848f14221d643f045458f221fd43fb8839105e50f43f68a10854b1b249bf8acd28121e443fa87ff10721d94a1e8083139d007e0da84b50b32008c2ad857302b61c443b786f30176007c2a9853b087a0f7c57a83d9054a123c3f087630eca1fe404187910a82270a00fc76f017621d40da86f3096a1664011855b0a8a21941ef83d9091e10f428c843f003e27d442e89c28a8b1f843b187650ff2020c2dc89cc836b16640118875036a151429f87910ffe1d949cb8083139e4e14146836b12f6417c4d445458ca6281432d8897134106d62b980230b32194c0ad88750ede0e3488d874326f64dcc2a28649218e42149e384f9036a0f9c07f48378dca0be2329d2770f221fdc417850f1129166601185991376194c01185991376143c4da825f8aa61d0c12f472787b20c9a329c9bd0cb6225c4ca459986a216e428787ff136a1d9425a94870ca62bd44d586e51379008e43a89b3004627fc28789f90b32150408f89ec8b3326cc01189ff0a1e27e443a8553023e1c9c4f687430b322802011c5430fda1aa441b80230eca27149cb850f14021bcc4fc44938ca20f6424948a5935a277445289d4915b290c524865b145d22a62898a52914f257c4a78957114b4a6482785b890e31e4443885789147150c4ee48758aee21d40bd489d817a2cd243ac89110ea12d42b9815b000215dc451812b0eae2bd4365876f196618047ef875520f64dfc00a800b113a15dc25780b1020d228e0ad86450aa60d8c39387290e8604ac44b81b6913b15441de853b21e6117406a487590ea224624e84a313c521d65c98875112e224244ccde901b63a7a44bc3630712190c09b88111126432a446c28512c921d65c9857710ea12bc44e888c90eb04ac2bb8897111a0e248658757018e031441d8531097a009c27e889910ea1d5244bc12b24ee22341c490cb0eae20ec29884fd0d9221d453f89ea90eb089c43288750cce4a6c313889707d521d637288749143362c127489d8256191c2b9838921961d5c85b889d015a1a0a44fcbc702a92276985824e91371654891464986c6148425d87250c9241523abc12b0ae62bd43ab84f89133520c022946e912f184c343488d8a26143c44648958fda280a449c049221122461429428911f12843b3488d850a2d02445c3c7086d22261959206910f0574972488594aa0fc45c44883a356055241ec83d0156009a440c31d1c1121fe1b6938490fb37a40f28f6290f71a045f548798abe4f6a43bc0bd017e2d1a43ac4fd211636446274873853a4a5a438c55f0a1e2962437c50f166d21b60ca900c90d72d3405f8a3e90d30944127822903460684042813301fe05c425d92a890cf2e845b486a716c921961c686370c820fac12c86712115218632f862690bb1aa4011485b8a4247ca42cc6270109215e18792328c970a4c17e463b8c9618ec042483d907a009a42ac66d0d09214e06f80d71cd121469578626909f3adc7f48fd9179a3de2426c07709f9212e015934a8f3719fc128440ba55a102c3cd8fb8909303fc0514847894612745d94845893a12845de468387121a0a0dbc70f0ae612d49e186cb0d5e14ec30086eb01de32cc22281b681ab381475b80d51cd121069648386907b03fc8dc483ba0e6364481f469f89761a7a411cfe716fd020e1a680828f8b04bc3e2481b9782179c5a848178bce2962361c50f1731192632486c29023191481747bd87b213f22ccc7bd0b31202622385a50b3a1baa403c335252d200e24e84a1172903d609880f48fc7089c2b8838b0cce06f436d86e110211f1609280268ed701dc01345e18bc23cba2bdc7c50b5212641ae86450e8a200c3eb857b205e4cc43b581368faf0dec9e5457b8fae1f8c2d484990df2147c3e28745070200842bd873d0cc60c5484148038fae16a424c87c506ba4ddc647838106fa1f8e505895b13461f7c92147d782e612623e2c5a90ea2126238fc16f039a09ca36bc0cf020d0c661c9831924b9)))) (q (q (ReplayFast.packedGroup 6 0x147c2cf81410d7e1362058c577095e1f8c352801307e20f4c00080f1096a0e541ad8107220e168c23880b10cf60074114886d06924f1c3cc925b28ce13da1f8c00b032e0e9ca0c821681e30fc430a80f10e5b04c4045872c81e318541f880f100260e543f181310c8e1a0433c86a5271a087c1c38773039221f230ac89307e203c400983950fc60d6c3a886811b7a087c323938d0c2a1e6c11487c5113e1a722f7c9a70fda26521f8c0f100261f8c2bb85ef21fe04c41ca835b095e1a04352872907e21e6c1f282f7867a08ac17b887d8dbe02120f9c4bb03e517be078857721fe004c07887e306b617bc34094310e5117be2f780f0887b33ac21e486983ae13e23b9c2f905ee0a640e3883c8edb20bc91145a388e2087c14e859f20dd0a761ca835b27220e9c6de91070162090400e93cc851f0f9c03f40f180260e543f1835b0e961d441478647271a168c05587c5053a03c4396c08710d103c60098647271a168c05587c50f9a0e541ad815504be220430b811101e20e9a14ec647271a02ac3e28615011e021c0a6883d0de64a5c19e829d049a01b43438f4f122d18569c680ab0f8a055430a8bc7032a36f43e48c7920ba18e61fa84fc8b47041c1278479011e362a147c0130ea21d2c1ca87e306b62efc44a80a502e60a3c09883f1010200fc047938b220e0004114809b0fd6476c32680e90fea157441c84dd09fa1b2437382eb0e5a063c1aa865110b113768398fdf05f10fc63b9867b04920e9a147c895002611c43a883950fc60d6c147803f011e051c0a6938b220e000434e801d04520d541a4913d23b621f427e84dd278d0a3e44a87e3051e168c1f8428f88e21a740aa828f0f921db21f8c01302e61d445df874b0226476c32685130fea22141f8901125a218e445445a38c2e50c42d14895820e224e047825e90fb023c7ef87991f4921d6290851f10b63f7c27c4615815a20f434e8217005603c612080f08b4710cc21c804b0c2a0f5a09ac1350b4521a60a685a3107907ce36f81f28ee70d6c0988155008e46ac886801d032a044231dc675043d130e02b84d888fb4124449824c86ef12742518ab105062cfa074c1fb01d21dcc808843c83f707ec05e847c83f729840608a4083eb0ddc6c68a8a83c721f40fd81e283d31c4c31d87cc83bf077c0f481f503ba37742618de283eb375c2618dd083d307d40f48f2d09863c8a0efd46b10d2077c6f648699ece130c7af4865808a512a42ecec710ba07dc0ee8f7290bb3e740f08f6290af48fc27b4841844e0d6c92590489047033c3ffc17300251fe61138a4f0122010c9a447e38736004a1f8ca3507e22ca2078c15d01e11a7682e911509f90dde3b38a23046f0ddc11b46498d1616b43364237846e36322dbc5b71b92038471045b781b6035c6dd41e383c6377a2a2c2510ba6092a252c7eb0c75125e299869d069111f605f8b4e85d304d407f82e886ab184c9da41b785f60fac0428663076d068e1aa89dc826f0f9c21c40d58c8216542c985b710a902e620d840f1be1007e21f80c318ad004e05c801f0aee125c2bb817b017212d4009801f06be056c2b980d5044e368c1c4917f02de11f4324903e81ab035405cc0b90549004e00f8577002604dc6d18ea50eaa15c40de81b7044e0d7c3f181a30d9904de009801f0aee04dc252817a826f004c2a282270172007c1af85772826445c3aa8137102219140ca84711ff64bcc7a6930d06ce0e2452888030af21fd4808883913be208c85989508e4f19fc959818e8d8715cc09586828a8b004c113801f06be15c46d181bd0fc61b340db81a390ca4bca009c01f00263a942bb8755003e004c2bb854502f5004e00980b90d8626642f3850f1745004e00f857700261fe40bd86470ede1c9c0d181b68ff302e45c9465b893a128c5c840138aee445c2bb801f02f6004c32d43ff8f220ffc3fc419f8aa6067a3f0c7e1113a29323f0c0bf018228ca3bfc431008a10e23b8c571253d11f6113835f22de0934979868508e2068423e47658a423a4a09ec13d026a20f23acc10d25051cce11580848e5310e421b867f2456093c025910c8e4f04ac42d92af0c8e12a407e847b0e4e137c1af90cb107a0cdc80f41a389520d7c0d183c10c22444c878843a8e4f02ac06646f386be3c7a32dc01f0aee137c0bd876f21164dcc88486630cb5004e4328c1f02f60d7c3b7838d0db61b849b992f3221a0cf40d180128d9f18042fa84388cb721941c6857306be422c32f88688b3311c412840b9803e15dc05c84970b31194e1f583b6836f1cd40db407b896a13dc03d915c892f154425a849702f516662bb817b003e02e425a835f02b615cc2cc82271b460e248bf816f04ea09c49798649831e180c30284f68b3302e406ac01f1d4a12d42bb810d02562bd43658369185e15143aa80d50b320a4c1888c9e8b3318041af86eb26fe169414b82cf09b619b40d09227083a1a2a06acaf50c0215dc25791db0eae41ec7ef847101a9151625a8af502561b2c30084df06be1dbc43286db26e601dc88980ff0ee2068c4308084892f056c2b98841096a04340958af520ce46f401886ca86d34b4c0478fde83770dbc1b48a4a82670a145a340b98aee05ec05c83df003e0d7c32384a50376125c29f87910fea20e4146828512ca26a40ca932b271a50f47f3900d01561b244cb83370266) (ReplayFast.packedGroup 6 0x1840a9839d028e0e0415e82e909f90186009835b01021f5c06a926902e61944030839d17d629741b38181048e12540fa4061802602041ad87d7030e018415e8393277a0c6c1ad87d7029213f42fe866d031e08ac8b2939b04a10186009831b0aee02041ad87d701aa49a40c3857107021cf4331865f029e052436d83eb031e1a34257806109f201fc21b84bd092e0f2407f40618aee004c1ad80810fae15c41c0873d0db6198c0c7868d095e0fcc24a865f07d616c438880d524d205cc0c384eb07ce03dc8fb93990b1e4f1c29e834904820694231881f01b637340308dd4834b25243b3896481ef151412781a501ed03561ad87d7063e0e7419b8381057a4ef406a81b9053a0ba41d641b98bfe06e42cc906e872b1f341ad90b107390dfe109824685ef0e0412c42e986fe17f432442bda07217ec8b4429f86f61faa123d3a101ce037c6e441d190a61f74a3b41c9a0aa1c8c2a992b88103004c040822706fa05cc0e4862b1202072400980810c5602ac05687c506b6089c323824d0f9a1d443a58247003605cc1be826b0cf219d484f9105149e01dc14e81af0f0e165c0e89319053e0c545f580d328a60e9c2bc840b0fee1db455b429f844e443c14f84fb0a6a0d2214ec31f043d091e00d837d044e0d6c83484c90bfe07a43158647015a02ac1268247035e165c14e80e9839603a42d08348853b4c348518017053e443c2038348848f089c81e81c302de4e7441e41c9802602041be822706b6061c0e4831502621fac15e8247031e0972123c0810392004c18a822706b6006c8348cab0cf219d4338932f05390726009835b0102061c00d822706fa05cc1cd81c904ba1d44320867b0cfe204c1258247275e0a762748ea28393004c1cd8081030e006c1be822706b641a426485ff0ea219e433a8671039241243e6824d08e2106498686a5053a4ebc34d84e9113205c437e87031fd50af60e6813c856715041f7425d844e0d6c23e41c986fa089c1ad83490ce21f320c3c007014e18a47fd40e98536073433440b18d56298a051c0c1143902060c38495039202c4009835b0aee0e541ed8173019e1d2c3a884a928120acc040842b084a05340a38089014613f415c80a50d9247bc32680e90fea1fdc2ae9011107220bc1748ceb0f261cbc2b3825d07e10ace254868107360d6c43d81ef185e4884394913102621e1c0868154855330bc91081310db109163888476845312d432c41879046061a0fec5c726a1077e1f285f509f9074628f916a830f0724058801306b60e6c3a5875107b6061c24e84e90c8e07440a3808d0112053441e84bd09be03dc12681af00da164c2ca866d1d11074608380ab015a1f140aa81d103be10cc1df83de83bf30bc1f3841f0552052c3608a0126c2077c267881b0d522dba0e8cbeb185e10e20c3c01302e60f6c3a8874b072a0e6c0e480b103a20234044814d030e20f494184df03c749dc43887f5087a1fda0c3c013016207241cd839507b607440a3814d06b6028c0c3867b049204720c3d38b013608a40e4808d220e004c3a580b106b61f348868349048a078c27e869b03fa19d43088627030d07f634384312072108c3c341e3811a0f9421386870cda16540d78c9b1d45028e044808d014e185407b824b04a200ac922824722fe0acc15e8727014650fc91540f7867a03dc07f41d183a220545fb41d186b6041c44c81e303fa05c4308860d0cf64ba40e887cd05ee1b149b143db81620f6c24e897087b7004c3a880b10e9605cc1ed46158112023429884bd10920bd22f7c57111fd168e25d846e8aaf165c81d41c98162004c3a8874b02e607242ab443da02220bc17441c983920a0c289843c870f034c1c34557874e0f6a21ecb3f168a0fbc51a43f1946e28c48728a4085d349dc17485ee848b30bc910824509f90f6e06983870ece25221d3c49d09462ac21c3ca8315160fbc50a419797ae4fdc12741719bfe036c75a40b180264d4c058413d8dce0be2078c4bb0dd502c609e80b101e212d43f180130ea2191c9c68087028e0534396883d0d3a46f4379929706aa4eba09ec0b101e21f8c09e808f028e12d4045814d02e2147c130417189ba48c209ec0b101e2004c3f1874b096a023c0458087028e053434e835507a6135c26d82b910b604de300937e816303c400983950fc60d6c05881370c8e1a949c6813d0ee61b7c37382f7010a09441c380ab0cea055496c814a826f03c40588551096a1f8c00987510d4a0fc409b8681043e36f482e817108d202ac3e284d5224e13f20b8c0b100261f8c09b86811b7a12a424a864707e21d441ca835b04a208a40b8819685d30f6c456929914be179c534413780261f8c07880b107e21d441ca8107015605c43e28155021a052c0eb8617026d075e4488197a852065c0e4c543023d065e3b388a6816303c400983950fc60d6c2bb80b10ea21a940eb8617074e087c01581970392071c2d082e9087a19fc33c82f70fd60bac4288084887b16840158107048a13a47d241d783ae12bc08341d78262000435281d7039241cc91884fd0a5e1b7c39982ea83af1a944a382f9043e085c31d82f3224e19ec8448241030e51a431340b181e2004c3f180b10e961d443528617043e36f482e8439092a075c91884fd0d96155c36494090af21fd48088839087a229a0ebd05d096a075c03c84f720de)) (q (ReplayFast.packedGroup 6 0x11b48e08ceb091a1b2407a430f822e138c23b8013061e074c289850f0afa1d6452a85e711510c3e13f8a28822f045c24c41a393da0ea44fb4117861e045c0d1857b09c6067c97e88030ecd068e27180130a1e068a2bdc4770af5045e08b8498861f0a14271411789c60a142cf84e3022e0c3c2d585c2861f0c3c2e1c50f17320ea45d141178b3e138c08b82a50b57228c3ac85ab0a262e422d5c3750186196c43c459f88ee15ec24c459b8a86257a2ccc50f145515ee2bd89508afb205c532457b80262892271c4e31329159e1f7899e89cb04240aa44e383ca11dc272897d09c625342af8717057a267428485a90eb250a228dc5090b51139627289a70d6e138a272c4770a36269c27285278a121262272c19f10de067c272850f033e4f745a3451b947e14242878a3b033e28e2272c53f134112e618881310dce0be430284fc88ef12e423b81731331138e28789a0899f167c9044219843216ac9e844c9833a502a25cc47702e612dc009850913b112de13f8982892f05a425c448d9fe2271223ec6d5171d0c3e1b0847c82770e3465985ef091a1b9409d864b061e3a1223ec6b9226d11de1c781e58a1207921c7c38f28550da625a812b0d960da457a446d942216e4500446b8e96199c66043cd8aa20f32234c5cf0d0911968088f5288c711e47f283cb0af90e6e196914a801f003c005813e8173118c05c839a88c7102420a84171be510f66ff84031bf1106602783d282cb053c9d88164806b00d41794393866e0cf418b82f2867f1bb49bf86010d950bf61c9907a857f0cb427142998532041493240ef8e860bec19f80ee85630c2420c4259a2be0bf2103c335067a0a5c1034225844a0e42102c027029608120dbc2fb0e860afc0db825907d61abc25b40ef85f61d0c3bc80ef0c7a10f40a241178e860ac408b41038206042401342bf896a0afa21ec1cf23d910661858a968817152c26c440786be1eaa1f8c4ad24d90e560c58e3886334ffc855868c85c3051482a41e9844e0df41ad870f0ea21be432281e90e8a4cc4293825d072a4e6499782e106310f6e5c19396875b160c7ce439b9f8210446ff434188fe0d021c9c5fd070f41cc13942438486169a19fc5930cc60cfa1bfc49d17710dde116802686cf0d74402851f06cd0dae187894686cf0bec3a186970c7a4152176cebd15f10ba6116829c85c70cf419782ca847308e43fb42bf8aa64b343cb42bd89421ff2154c6651c3d0a9e0e0821c853b0e0c87b40ad805602b2120c35112bd08de2b88804837315040dc422b8152252a087c6bb021e48d2106c86909ed08162a986f483df0e6c0f7401b803648820dbc743036d07fe15f884a83eb081417641bb86da06ea0f4c36310210796009857a83c7343c2cd41d78072170a0e8c36b06de0db452041178e860bec1b081d1022e1484391863d028a0fac91e41d186c2045c39241b98ffa1fcc317851b106506963698cb8834709fc5834199878e014a0cbcb0d16790616222944081d34fec0d186c681ab33cc21b40ad844e03a2040c08f0c2e0a72024c4df05e9006e617882105c613f200bc04507ad004e0098081009202b406a862b002e05cc8828077003503560568013010201240c387ff01aa06120c9c1ff03ca3dfa0c2c77108ca0df4113835b20d2132433292570fae428c27e805d23122cea07ec1ff03e23d6200dc46502920d6c3eb801b06fa089c27e805d213e03f200bc46506fa089c1ad9069099217fc92b81e900361f5c98690a309fa005c07ed3c711560d2206ad3cf1026006c42040ad8092004c040835b26f901b632f80848093004c0b980cf009201b40098081030a0d6c046808902a6051c0a6883d100e0e72036c18501aa01240408013015a191c0cb835b0fae317c0a98147029a0e7452e8bff09fa0cd419b82bd04a21a14234806d05724f5a056c0130102012406a81850c8e0d6c3eb90ed03a21a3434480ad015647fc2f983770f8a18643bb85c9050e054c0a6947b01f906163ff80cf0092191c06a8081002616dc123846b08d212a412f84b502ca135c1de925517fd03f67748fa70f5e3fb407bc2a7098e2d6a06ac0810092004c06a8173019e0d6c18f839d066e41e41c0808f02e6317c2db8247015611b424a87c517fe05540cc819503c62b340a5912701f90356009835b0102012462f8173063e0e7419b864710da075a024c4e901020124009928f02e60694067835b0fae03dc91080d502a606143228b9b085e1a220c2d40903723adc2178ea681ab004c1ad80810fae01249478173034a03dc91080cf01aa16dc23881850df21d145cd85210a3e4204306937f09ed0616a0481b9032606141c341b983f6157411b85790fea20e47f384e507e1064e6e481e51d3503de0678577095e03dc876819328490696067831f0372476c0d241b9811e185c9c985b7049208820d2c1d90aee12bc07b868b041a47fc67b946f109d064e34481d11ef209244714181a24a4b0207bc57723b612bc06a40f181e213f206ac247273e4dcc884407f88ae064a024c82300910186309808480930204009835b0fae01842f9866f00fe0af4336867704560944126804906fe091c8fe83ac80ff0184009835b010205cc1c0839d02a6053c0a4831f06360aa433b865f020e0bdc23893610b9618443cc82b923b6504c41481a480c3004c1ad80810fae) (q (ReplayFast.packedGroup 6 0x4cc428d8155025e016c03c8a5704e60cf433c9263020d01e62bb802f211e02cc08e837d2662146c0aa812f279e032c71b822d052e010c33c867502de01e4685941c80f310ec12f405b80b6468c19e86650085003e0078e37066a0a5403c40b3823a0a4c2bb802f211e4cc408b810d028202cc1a7911f0a6614b41a38713068a1c5400081cd0b6a13e414e80850062173c1fa843b26ba12a405a8480822f0a4c0968383005e10048f88155240638dc68585a102624f3c6dc81170d661c7c0e941178b524f848328127086e045a093c68108661862059c293025a02cc0814079801e04fc71b93df00f2457a090c577005e423c9a1811d8aee00bc0bd405b9c6e016c165410fa82e1862059c15f05d1016e9f0800b2345014e5118aa512862b22021d1d904ea164c9f093cf0d4500be017805302e615dc96e911b005e014c8788153018a040c02d813b0a02022c02182e680b700bc02990f1018a040c157815300b6231c0459147024e08241b48e7520b21bbc171931e80b700bc02990f1018a040c157815300b6451c6e982cd0b4e1a4c15c405b82e612642ac802f00a643c406281030aee0abc1c481530e22056c1498129223e09ec36e86e304c609ac1a5805b0242125c17a8043021e073c30c8915281212bc34386290166476c08e40b3874e2f8c4bc405b893249dc2ac805b059a1a8405983f50b9e1a1c24a857908d21fda02dd2770ab2341ca068687092a15e421487f680a700bc88d802f04164614105831d02e60314063810300a60484104805b0a4e17fc25a80b503321d5a02dc2bb0b65014e06380c50206082c18e802f055e139438882a90a021b6c37081a700a60fd42734053805e1c4410582a90a0205cc15786db0dc2069c06380c502060c74272805320f6179c02d83410dc2336494d84350baa4fa2029c2af0dc2336409c80b500a60f2421a41a78712056c15a82ad034e0802154c02f19b2031c062810304160c7415784e5228e416415490c10d024adc2bd929a855300bc15784e5228e416410580c7018a040c18e82a909cf4fa494d42a982e600bc157820b0e620c746858341086e016c14689d08467193c415420b805e0abc272823309ce313c0a0820b05521b3484182e2841700bc2738c4f028208cc15784e5228e0e247468a5705c61a4c105827289cf0314063810327d913961498129062204b462793ed018a040a234c82f08d21c6c4bc4429905e10a4234c28d054910a655683858516258a173c5a725350ae698f86ee855f15d40de427b85260b9a0f8c969060a25aa017c02f0bde05cc0f8829327720c4467d8333065e0534094911f039a0e142bb875504f60b340218dd30a021efa13dc14d05260c44094911f039a0e141c4815b0d2646a434c85010bf60b441358045057202cc1fa846883e300bc188827a822f141c214402f822e17bc0178173055e051c047808b0a0207c2214c50313c907c624c8577095e1d5437681f0855f045c18e827b82e6149c119c12b09ca140208bc173005e0abc0a48153029e045c29341f1a3b6139a08bc1730bde02d42bb87550712432c280811700a607c425a83c70ead07c628080b50aee17bc0b987550712432c08b805303e212bc18c41f18a0202d42bb85ef02e61d541c490cb022e014c06382330be617bc0b985770eaa07c42e142338aee1d54214841d0b8613f440c81ec822f031c2b9838902b609ec0d3822f0466193c3448685022e12ba157c173055e14a408482cd008605540958526855f0abc28082b6855f17bc0b983890212149c2b9812b219617ec3ab84b527c217f2017c02f02e60abc7b585298a4e140626f86c286d304840938027010e4b4a157c5ef005e0abc15bc1730a4d0abe18e83890ae604ac86584df06d21b0c97b93e10212022c0cd85fb05a2140425d86bd0ef60882017c02f055e048408687ef237a136c2948d0b0d06052499642af82e6179c2e1402f82e6185401785ef02e64bdc9f08527092a0e240ad85730256432c26f86c3021217f415782b710b613f427d92af05a214cc25d83c30402173c23a402f82e600bc30ac5270bff048407a86c2805f05cc29385ef27c24bdc0b985770eaa0e240b084e10ae604ac86584df018a031c8d386c3020617f40a982bb09fa0b441f984a9005d17f62fd82d101e117ee04681548bdf05cc2f78527063a0e242b9812b2196137c341810901164fb22f7c1730bde149a2f9c803094212741458b188bdf05cc2e1819f0bcf0a24146850f160d170e4b1828b12d5139e78c84e71fdd15c633385510ae242b436d86e102323c841f586bb0796416a2d5c3ef15f5167e3da89628af7342c9f441f19d8e07c4702447fa1464ce4225c60309f910d61c587350db615ea0c1c183101d0a76149829d00560b221a0c34108fe112c21a4497892e08222bec52124dd15ee0fc91d881fb03f433541938326319a264c33d065e12cea0b922e88ef147ca03437786ee4c3207dc35905520c3c08c846d04de09d433080fb0d7606749a3446d867a13240fc430f86b219d47ff8273067a08bc2fc94170109074e989810f0d1d00be7638ee91e32218c0178e04822f077c84080f181e213e207ac4b52605004e009811709c611dc2d4945f0f86256c44789f0802703d423b84e30966004c13f894a81eb138c187811703a6068ca2f855f25f640443c587f51086) (ReplayFast.packedGroup 6 0x16441e38ec7004e03ac0eb8dcb01c23892011d409001e03a401185790ab6275409387b3105e1c6c4ff4127a66e0a2c57d4023a812003c07487f50fee1f6c417871b13fe008c4fa412180c61dbc15b411fa236018a089c17300f2018c29381130edd04762a8853b08860f32031c17300f2142424c857302564574031811d024217cca0486c90aba003c2bc8a7f0fee20bc4c1811f253206b2090c0790a12126403181208227044c25a8573025613e42a8875700ee03341df84a923d5044e25a8573025613e41c490cb0eae01dc0628112823b05cc0318509093201e408e81218ae604ac8ae84b509f2056c38785530b1e048465982990eae01dc04f8204824315cc095915d02b612d427c85530e1e163c30080b5067e1bac26c84d50b2e169408583d30d5a111c20e809f020d018e0b980790a12154400784990ae604ac25a84f922ba048465982990eae01dc1df9273159a0f340318253224e110c9d6412180f2142424c85730256457425a84f90aa2056c19f805d159a0ef42c787571fbe43cc22e8106823f0a2c5b08b6308b62da208ec993140227dc22d8a108227052c939408389420dfa03cc0790226020c03cc173285605cc007811f135a01e429f89d5023a1e4208fc28b027504763fb882f1a4e446c4ee40d38f7a0c9a03cc07901a6044e0b989d681a701e4041c28b131501e6041807902e612dc4cc4083871e01e60b982a502e6140c24c80790a7e04ac14589931312127453f80d30d920c5c9524079801e14fc0b9807902c2020c4df904d13aa0dcc24e81a4810714fc14589811312170404140fb893a280203cc9ad051625fa021c27f134d00be6e982cc802707e4313400f8542003c2848012801f003c08e851a801f003c021810d005e12d40cf894b01f600bc021800f1296067c4af8955016601e207dc1212379003e01785771826047428d802f0aee05ec007813f008612d418e811d021a0d641be93310332044c29e85432812136450889cd0da61acc6a980bb01f5044e1ac8043096a04b4089800f063a157c0868579092a047c1ab8127105a515438e86a10c524cb416584db237a067414b908902de3f8a093c199001e0c74021810d024e21149418846823f003c09f8043023a047a096c113001e04742af87f50fee404441781630b523af409689bf001e0c7408e8043021a066409381a7037104b618e812c8373003c18e811d008604341ac8199024e2844a2a86a128c2273a0b1c7f50226003c18e811d00860434017857702f606640938163034f150c5084163808612d43fb882f0fea003c18e811d021a06640938a110fe6515435091bd13ed049e1be83591072404483b823d038a070a089c11d0a360474093855f02c615e4007831d0086043409f81130ae206644014113824e144c0d385ab0da644b40898155011e26120d3cb1709424a0c5904163801e0c7408e855f0fea404441c81b90b52069c096c293070607049b5812d05e64f240138113045a4da40b141a79d7a069c0cc945d160106e608e8127001e04fc0dc8199130506e60dc87f510723f9c4c941c388da1acc17141b98b562c02021c13b0516010c3d382a4827f0e0c09f41a785da2c220ccc35906364d0a021c043063a066493b825f0a12023c2d484df0372185c10f82210386066c013822d039e069c1ef41cf863a097c0478617043e070c11085a105020d641be81ff22fe05543e083df022602ec24e940e837314242d4819924ee08dc1ef93dd054906b614589dc834f4f741f789de833300bca28413f8382108a09dc50f1315003e007811d86c200bc3d290a482130a244a4400f80860434084813b0abe047418d800f25c21a8428485a9027e047e08f81990eb250220ccc9ff0f06273209fc543057a515441a87d90f2215e425189e30eb227b209dc1090086043401790a506364b84090c6a10b36257ca2a88351016255a084c109023a003c09081278a862642090c98900b60dc44c040438086047400792770a1e0f7c07ac05b06e2271a007c31b06b203d40074043805e16641448042821300bc4a540f5852633ea069c28d070902ce11593f1145101e625081b8801f003c18d811c80b7127405f887880a7428c8d185f90871003e0078577005e423c551817a8087143c50f400f823a0df40598577005e423c090933100a6003c08681410a3604fc5f5887b0cea04ec13992f7109a0df40819043045a07fc0f786752681003e847933106fa0554007812f09be010c97086bb0d6605bc02d8a5706ee09cc187822f01ea428c445823280b70df49e780cb1c6e06b411682ab267e07ba021c05b17d619d40218e6704e5014e08e8577005e423c998837d01660484069851b09be01e408681090282049c1bb9447027e014c083413fa14613f497b8b3b0b2e48e2093c141021a034c2bb802f211e018c093807500ee13f497b80530276199481c826701e214bc8bf413b84e20cf426492710d0d014ea2984950af21fd4808883900a608f44a44127805e040c821907f045a45fc08b82710cf219d481c867110b611ec7d2849d09422aea08bd0a30896468a03cc02f016604741be851b01a6055403c84b525c21aec359816f022e295c13985a708ee16ba08bc12f0176032c08b822d04e1045e09781132146468c2fc8117092a10e41d34117a81e252203cc02f0aee423c059811d06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x264c368934d1aa6260405e897d051a167a0f3c15b13060804012942c83a71ec48088ffd1311056e0bc820080eb080403a8179130501d6146896280d705e4035831f0636054c03a815b039d01d603583151d0e01d20add17b03ce002c2d040758686057c0ad837d04e201d4065406b80d6410a020c0410b420d0c19880070c523672035c343066214bc0ad837d00ea01ac99888050ea609c433a863b17d6029c0e9820521f6511a0f3d17b26be30645fd81e717cd0ade1ad931480070a940f780ef00060bfc0bd8129050a0c2401142a581de0a92094c383038204a49dc936d07260a6c0629287074605ba15ac04f07ad0ace1d481c4847f10b402283d480ff08fc03f42b1881e1eec82382948007000c15842ad80060bc2155c00316e90aa60018328854b000c5af429d800628f214cc00314190a5600185148503000c597427b8006272a13ac003140d09ae001895c84cf000c579425f80062d9a129c00316f508f60018afe8473000c516423380062c8a115c0031639082e0018b0a840b000c51042018006263a0f7c00313b507a60018a0e83cb000c4f941d7800626e20e9c00315ad073e0018976838b000c4fe41c3800626920dec003169506e60018b708363000c5ab41ad80062c920d5c1f703d63cb20d4cf7d1eae07747d441a780d646ca0d2c5830875068e360869e833f11c473841998e92431a0cbc7130e2a02120c5c963015225ba0c1c86d2612408a0b1c00313cd02c60588a450d4e291a058c6a9016104fe09f8d131f521bfc7fa413f8d421bdc68987051f5504ee16883868257000c9e0412780062b9a090c89901be039c6df411b82362b3c3548a9482371a9c3558a9882273be404240fda74a070418b835502dd03ee333838b03820c5c32b93a904e21b8c11683a303f103d60e0936e81e7000c1428b6681df000c08d40eb84fe2c12074d45f02f5000e0f28002818303044a640d5844e0d6c824945b09490306060895681a721ac06080bd14bd031e3ef86d10daa273a05dc0bb079902de2b483b481072ba40cb400f8a56003a02dc35d1545010ea2f81e88047138c593400f8a460c4a001c043004602dc02d894b0abe034c0018991001e25fc25080f280b7010c00180b701a6003c58f8aef0fda20d43ec87911631000e04185530226010c02d8003131a044c1ae80830aa6016c3a390550e1a1abc1c080c7016e010c00780d501de0514331860d0e76180c040928901d2125434540e98abe034c2bc87f52022060c75e8a6e81ab044c1ae80830aa6016c3a390550e1a1abc1c080b70aee12bc0a286630e7617d4345405b818e010c05b899306f2034c02d898881a715044c340c78046010c4a540b78086003c4bf80b713224a6441a87d90b72262205bd45f0225010e06a855f00861c5c2a180b709d203cc06340b780861c5c04180f50226179431f86350242020c07a84a900860d5c2a18547106a1f6441681130bca18fc38b80d50abe003c2bc85090b522b349d788390abe03ec0758ceb091a04c436483151039010e06a8113001e034c05b89bb281227d444789a7008628443a587710a3502de0898083016a03d4007835d0ea2154c39292950d5e1ad4319808501d20bdc33180b70c0602040d480fd0a121fec1ca897481fb14244db40e981ea044c04185530ea24a54319835d0e4a1ad435780850c1a0354007812706a604ac07e80e90a82223c2b340fd8ea20d741be8aa304464df43eb8153035603f44b4412b8abe27dc5008541015202fc1ff4127937a26c415989b281a7020c07a80d50226003ca2f85e50c7e18d40698a1102431d2c17b851a81a7517c4dd804386a627fc021840d0a120df411190110b5227343fa813101a503d6007812701ea26bc94c88350fb216e44f140f5824e150c38b80d50abe044c011800f02560c7c07a87f50fee404441784a30ece1fb409084e308d626cc0e08943135504ae093854301aa157c07a87f7105e1fb4007812a824f0354089851313d20d743a8945f13c21504093937d05125092095c28912cd0426a0f8ec681ab04ec0898023001e0354084831f0c2e023c1108cf3087612a44af895708b62552084c02302110356041813b0226003c1ae87510aa61c9494a86af028a1834095831f0102023c30280d5044104ae08980830046517c9f880b50ea204ac2a9835d001e4a1471c818b129104ee011851312a503d625185788107143c0898023001e25640419277136a280c0d889f88107517ca09813b01061d9c4fc89a106ce03d209dd45f28261d441ae8a0513de0de42508cb90da61f5c4e3412da33e13f2095c00f129d049e4cd91db0ecd04864dd89af10be253c4de84a3024103464da89bd01a2442a091c5cf0d7d04862af87670b75034e1bc80bf093a42cc3c88d530f121464364876301a5047e0918298823b0ea44c4411380464292079c2390af103ae8088839090903a60d1899c818f003c4bf89b113661edc4dd40bb82be047203cc6c903660c02031c11102ba03ca011c1732856044c2f980630aea04840638079018a052c05d8113023e003c15b812b08e612d427c875707b203a40a9808f233e108421281172402217426d86a103e2008a074c2b7024201e425a875700c615d409584f907b206f43708473018e03140a580bb023e044c05a84c1001e4fb417f832103b2008c35084db19e6) (ReplayFast.packedGroup 6 0x27605e80bf150501f6955853a80e715f4933847b09f6110443e406b89da13cc237402d8b1e04fa00ec02b00a2343c839841d005a080c2ec860500e601f40548107003a0f5c04e806b20ba047c013809f019a03144128168819b014400e85d907ae18140399073083a02a4066810682d314ec0b680ce80d7343c302807d019a03140aa810509a2052c104809f20ca133412281e300d605ea062c14102d203142a5801902f5031626c924f0189033625a8e32813b00742ec805107ae00ac687860500e641cc20e802d0152041c03e8cf325a603bc0b481e3013a031683f84ca813b104c719401d805617640288d0f0c0a01cc839841d0152041c03e801d19e603bc88881e3013a14ec8328441088641fc0428027019a05ac0b4887304c607fa04ec02b00a241cc20e85d90c0a01cc054801d19e603bc88881e3020e14c404e88871c65027600e8cf300a218140399073083a02a4083802d040601f4013809d02d605a4062906520ba13ac919409d80a2343c302807320e61074054810700fa009c04e801d19e600b4101817103fe09a40674171820e05542768e32803b00ac0288d0f20e60efc3028073083a00b410180a9038a041c0ca81c1003a027404f811102e2191c2be4171883a041c302807d02e207242798154839311bc29d861b0a9a0d6c9f6817a83831814039841d020e01f406580cd038207220b8c41d1c66041a054c0511a1e181403e85d9005605c404b8027221246fc05490f30eba4192054c4bd097e02a434841e38c0a01f42ee4171805a080c028860500e641cc20e812103c605c406d80e70e0e3ad20b8c02d04060144302807320e6107409081e304a21c1c0b84251805a080c028860500e641cc20e812103c6037c3838dc6837b3a040de86b11c2508f61458ae0847312d48c7853a8467077c95840b9817210ec061422b88a64282114c54f01dd089633d8cde844718fc08c819721b1082e30b808f036107362d18118839305d40b982a4838b37ac07380e11c8d06f606e80d91b5906e61b0874f262d06c621c8225018504a618b8128835b079c722844f1c8d068e1a080c282cf0ec40614163813e1daa0a8c56d096a11346778228825704ac7fb86fb200104ae38086f71ff1049e290946281fb15b40a840f5a3b229c2061c16302f2274406189e901d3498415740c3818627440bc816281ab362ca2b40c381aa030c4f540d581d203544a940e9850a266c146896d01d20a2c4e093a7130903a62b587ac81ab05d40b140c382c6030c0ba89528187278c012899b06ea15a406181670f121d8c07c89e1092219443a6828513a102de21f80b6815b0f4c70783d0810320042ea85ed099611041e9405b870603d200cc01900b6000a00cc0190e9607a4040822702e60dec1ad826b21f607340568187053e063c12e90690ca2393c05f81c4815b0734113837b06b60adc06a80ab015902060b9826b010203a414181b081d30acc0e1408180b6073c035c06b038607a40b982b304d501ae1ad8227010232ac035829f01f900860eb802104f5016e3a5801880430b7c1354019803207a41c087b9191e03a200cc72b06b61f5c040400384f603bc040800300b6008400c86a904a6097c38c81b880330204010800303d207bc3d68517003102060b980ef04d609ec0f481d701020aa41ed8291060633ac6a981ef107e02f43d481c305ba0df411181b306a643ec03a40f38e9e1222054c07723c1010e09886df053645740d140218532008401180a9008603a60e78283038502a601082f303dd016e0eb834d03dd008e03a8289039d008614c8021004603bc02d408184f61b4c0f4405ba8be016c88d864301520204145945f03dd02a609581ee8103000c105823d04661c640d6405ba8be155402d879f03de03bc00180f3050a0d3414081bd0e3206c202dd45f024d008e14c80e900430a6411580ef02f61d441ae831f00b600841ce833700461c2432282510e8a11c40e4913320de19b404092fe804705ec18f80b50152033c011823905ee384a11cc23904fe0a72011c02304fe08f4181826680470a041818022845708ac14c42af851601d2115c173045607bc00182af04f60d340e2871903d10abe88d8285038508ae07781d680f30e3411382af0cce01e413840a181420d22054c2bd015208aa17bc0bd017e06f2179c28d039d0966368847c83b71aac501419383263bcc2f081db0bbd07961c18258815302a40f242f1a156506a176c2cb0ebd0ba64df86d313bd0b9e15e89d285970e64027901683434c6c0d08e7e80c3183c03040f381e6008a15ec0a900e90ac626282b085774e2c44142b9808a45d215ad0b907a201140aa4225844a105c20a83fd1bf5089621e841b080a3f52102cf6703c206a2100d22b059e174415a41e79f163e7c2288e4a83a70c446ca416186860e82080c6d106de04020adc4ef101214ea08ed3ff114101d603a894b02ea080203ac20102b601d43a4899280eb01d42b5820102f2260c0ad874f13221eb44c093fb023a25f41bc83170f6a0894184897e82b705844bf815b1306074c43f416182b6260c1b681610402079c2b68cdf130e08142a585bf0fe2043425a8413130a264426b86bb131215241e98569017e0fec07093cf008a3722102c2010ada337c05a8205095a01d404793a2840b262c288898483cf26340ad898303ce)) (q (ReplayFast.packedGroup 6 0x3c0018583026205548e780b9014a18e2007c003026215b4011800f0a9611348ae92310dbe1b9c839907b002a002c0518155021a0afc03a86bf0b2a5214000858f0956111a051c4b50ada04c48ae854b062205940a7815104c1003e0118131001e0c4418b9133257244fc05184fd0bda068a051c6c10a9e4ae4899856d20e6028c27d839b09761dd482a40a3a0f600542a7870f0ada038c19881c90b1d003e011856d026205548e780a3034602e4839857f05f21b9c83d8015178e0b0c4a383390676163c00790590b2a072666f84468147028c052867d0551029683987990bee0be45e386df04620fd2051c56d014641cc3cc82f9178e415c1fa40a38b9213f427c86df07ea148405140238ada04c414c858502a6137427e94650dbe072401185370cfa028a011c56d19be0724098815309ba13f437386df28ca05d486382b50462051403a926122660cb405a885519ce409c0528022839304c42b6815309ba13e429a85330a6213f437386df28ca05e414c8585029a431c82c83f504ea1b042ca85cf05264b9c255835f10aa339c0e440a58166029475341c9816a0724011818b06160b9a011c0231cdd08c61b0807481d70c440a68401059a0cac581842281ab15b41888131021a48c426e81d2814305d437386df06220a4c09880a106d60ce419d80eb01de035408680cc81ab01d49eb80d5038e50ec1fa814d0455071e0ce8195010a053411585830cf6401405a86d681d70c4466a40a18dbe1b9c03a8311052604c405082832702185c047810d034a06c400e93eb0591028626f829304b6071c013815f05de1b7c37380750ada0c4400080ef05d6028411884b509d601849eb80d5029a068a03ac74f00e900c623d857d08f24abc220803107b902de00f81750165029601080bf055e275200fc01f004b0094001401f8506008407d8021003e0c944ea401f800612ac00f80a5050a2672052c003003e3ff480887b1033202941a88285290e265a052c0030e9215bc05f8495087e315c37086db1ffa1e243b185690922194439f832b092601d62a782e0803f008403a89990042000c255801f172e4984075401f8042000c2b78749092a02dc00f86510dc21cfc19589dd0a9e0c0a03ac0bf0ad2000c010856f09561d2414184951332274c862843f0a9209fc05b87850f1201d432887d50ec61cfc247830d014a071422c430d8ade1d2419583371112151431b867307d61ce2181c2fb01c507267d68f9303923e6a137c227107609ba180c3d7017108f667b9405002d08161028f3a841b30bc10640eb847a03aa17bc54d1e690bce7c380c31bd10b7616e8fc484d7382c0618fd281a7034c3f0902510ee2562104c26b0412030c7df42df85be37c41048fb885bf030c0e28df885bb030c70042c1883213342c982b7002a41ea115c5830171079e0af802683b7076c4dd40a1814214ea0d6c1e7045606b215bc5950796111a145c28b0a42152c114817a851742ac144c2891f8e08fc6fb4289818a030c70242298eae32ca077c5210262147c27c907301de152c29081310a3e13ec114857f0a9a0c4415a828901720fd42c084b90526108c195810f1a9e05ca144c0ef02620a620ebc29303ae18641ac830d282d070e0d88583038608246fe81c11fb9044e0c78112850712b400140db81b6037c701427589964faa0c0c54b0302405a11bc02104ea08dc1468283133109d603c8003004a09d41468949051a0a2c4bd896900ea15ac93087ad12f109d603c802112a2000c0108025137e277c8eb89d484d737dc0e28dfc81c3381c12f8df681af035c06d80e0846f22344b540e181ae08240708e16842f12ac00140d7842e035c6e181c51b81085e6d781c51b6107a62e1828900e9073e0e78eb503fe3aca0e7c1b904063ac20e1ce07040637f207dc2170931008e101825f1ca500860bc800383ae07a401181c300f203bc0108275046e000a011c1e903ae01e40e1802303b203ec0e7402383ae006401141e983ae006413f8074839f073c135912103d1058e03c816284f7012c0f7d3cf020d058e067824681d3058c0f7827b01d21aac554427b951e0a2c9308a6c83df058c146828903de1aac9308aea83df0a241469261160d075e03c817a82e702d49d1416382360a3443340ff81fe093203cc17500f104a62a584b52462058c29d407980f2070c0b9828503dd01e60ba8173056e01e415781ee80f305cc09481ef01de075c001807904f50ade0e78173051a07ba159c56d21310aa609383dc854b12b4079429f8d42405c08d429d82be057417a429b808a02b214cc52110b63f7c1ee429593f240944ff4291852207fc0e28fc485233ef40628fd684c3152c13040cd8ada033491841018ac60402140c3f30c1509a61f9829484cf0fcc1dd426387e60f8a061c4110185097e20780c284bb127c06142538936030a128c511018509161d980c2847f105c06142178a16030a104c4050185080e20180c283ff0ff406141c987f2030a0e2c3f70185070620d80c28373105406141a186be06820b0c34502c10476929811c801f14e4007417184520b020b6c1b901dd05ae2e5823e82d3065c303411f8b961062066c54b0ada1da425a90170c02135c83d800b0101031620480c28177457425a8856815341cc10b40a3a0aa176c390409f896a01ec8ae81250175027604e80a31429) (q (ReplayFast.packedGroup 6 0x415c00141998332000a13bd465000509ae154800284c30a94001425b87ba000a11ec261000508ce8ef800281d303a400141818302000a112c2250005078e0f18002819b03340014231a3ba000a117c40b000508ae2c58002824f049c00142298596000a056c0ad000503ce0798002841b0bb400140fd81fa000a102c3ad000507e61f8800283db1da400141e58b7e000a07cc0f90005076e226800283af0b6400141d38732000a0e7c589000505de0bb80028393405c00141c799be000a0e1d261000506ae8888002835315b400141a78a96000a0d2c7490005068e2b7800283271d4c001417b8b0a000a0bcc583000505d62c08002828b15fc001413d8a9a000a09dc0c51f09011e0018583008d04a62fb813a821f069c88240ff886e068a077c1c300050386001856d0251035e3c386250171018e2a78736809b12f41ee40358ada003c09886110c2e077c33d8675006a13f495782f909f630bc25d81f910b100d633a867b001e04c40ef86170c221d3c0ba86df07ea02140c2804d07ba14c425e86271df20bd419e8337065e08bc0aa84b3178e00d2026c67b0cea061414183e7083e467c0658581200a0aec08340238262003c141874f009a20dc0bc80230d0e04c400780d705f21b9c36f8119031e02d403140d7811a0ae4115406382620be41f686df0dce063c08c8179251a19548f280d6809b04c417c86e70dbe0afca428199001e0a0c031804d0526108c973833b0cda188c2c0814d0b1e06c2031c56d096a152c964866c809b04c417c948500c60664007817905061dfc02640638dce06642b684eb0cda1604964404d8262003c3aa802301c20be437382bf290a01342b6946507ba14842988533097a018c0aa808905ea03ac0778671075625ac07f93d481df003c14187550ada04c401180e105f2521437383dd0a4214c425e94650a66018c0aa82f501d610c40218687023208f2075c6110cf619d40c2816881c315b4617820d28ca13f429085310a664cec0318154809b008c007813101c201342fd40e18f0e04c40078283046649149af889b035d035e0ba800f05060694067839909c20534074808101463a8c06c8e6a81473ae475682b11cf902067c78fa905623b6a011c00f0c2e023c10f800f0eaa0a0c30b808f045606c400ec01d0441006610281ab0351003e001800f0b060062007c0230006006400781310ed2519416583990dce41cc051907b290a005402d845d00020aca02dc399202e0b2c2b680010101008e863800f03e604c400181750ada05e4011815301d6053426e84fd0d921b9c66f805a81a33f841018ff680b70a6c02d80a11fc207147e940a18162219c0ed83510d520342011c1310046035c05081c304120ae4a0a40d7804600640078131062e035c0e1907b0dce04aa06bd08109fa08242e590c0814341cc09e907a804700640ba800f0262002c011814f178e12e422a857f0142011c0e18e0d20e61952050c001019e0a4ca0a820920e60be4a4282bf0caa163c087819508be16da011c00b0032003c09881d302aa0c5c01180a126be12ac33e8471049e479c104826b20e6064c14f40a18016008c023405b828a479a023c0e10382030c7e640239c1a119ca0a91e7038641cc0f6811b1c1607047fb40198262006401080030ada113407e82a90b0a1b9c7ef854d01de41ec145800b178e02b405c40198262006427e86e7004606c402d804705be50542e582b9062e186202dc131003213f401181b10cf619d4373800f03e612d4918851f0a56135426c804f0b96047c042811308c6061405740478262006427e8023036219ec33a8001001e07cc0bd814f038e018402d800302ea15b41ee85810a62033c313832f0142018c15c804701ad071e098801909fa008c0d886e7001e18642e58291038e05e43a881d70555071e09884fd0dce186400180e9050e07a20bdc131003213f401181b102aa0c5c86085cb02cb08fc0ff80c51bdd054608d80d58e9e000a011c1310032003c0f981530046022c043800328ca0f7425e802701aa3a8c0dc81ff018a01dc071c7051fb5035633a867b030a018203bcf9702d63e12011c00302a604c400c800f02ea51941ee80eb02f2008c0378091057201da011c2bf004601de07482908047409c0b58037008a1e1c0e7809124ea15f4a2383ab013a0e0c3fc4019826200640a984dc8033000c0988019004602e40ba87690e9201dc2c9827b07a901de3b4907305a241ec00583d524ea165434381e50cd9008e098907300320be418b8315255e216c33a87990bee18648d0867b00ee18b423a847103fa29c200cc6e709e213ac168907b0032008a040d0b907a60adc266402380ea02e4000810721e611c200cc4eb04521b9c83d82d109e241cc011810702f60064a2340238b0219d41148001001e19ec13980230102002ca0a81790c2629c414380e9014b0b7411f80c51be9020600594150b02003c0f981310c320c5c13b8155038e2f1a011c13109b20e640a7811f0b9652148798072801f04c40078001000615b42c180230ed2035491886df0dce3f7c83d800b01021d3c99940818172020403ac0751abe07045fb4075847e06e45fd4023801e000c3a7800f0006160c0ba81310d824f8414983110de2008c80e84fd20b20fb41fa859500ea409c0e7825112b202fc4fc407599ce448a011c6c10622) (ReplayFast.packedGroup 6 0x84c10a809d02ce003c05a8109035a2bf40108305160d02762248f87013a395412782bc813b3f0c763823b02fa4e649c5861d0536024c75481111dc200e40c681470f1e055c7884089811e021c03e8449006e09740448f4f00d502260478449006e097403e80871f8207147a78fd480fb001c3434075838a3f52035c20304be3ee2030c061202a0c02030c19d0c260872016c02d0bee00ac030818928290186035802d0bee018430c800f000e01d443687c9044e417203ac06b005a17dc03086190c12001c0d48075033601f405a80af0eca010a03ec02d0bee01ac168810680eb0c74054406ba33e00b2030c06102a605343bd40618c2617342e4802d0bee003c030855700d6053c0a493e927fa03f433a828701e901ae0078613214617242e6943b25221dec309814101fa19d413e827114e101862e581a5051100b60d4802d00d601842c9877b0292016c135406180d600ac00381a901e601840d2817b024e09ac29184f702920fd41f582e310c10186079806b005a137c01581a900fa01842fa820f07ea03c40a48147025e01d40c7818080c303cc035802d0056001c0d484fd09ee463c0a48127097619d435e82e30c4e018411b407d81e6137c00381a90c1a03c40cb8149028e04bc219807509ee463c29a8127097609d433a808505c6189a03ac1a909de0fd4166922b0086426a035c02d0352050413584fd0bea016e0d280f0805b00ac0988311006a09aa015c1db01e60694015802d00b6072403581d704ee17d4098937e80d706a42fb841f001e4dfc05d405b805603cc01685cb03b619d40d28079096a06a40a7814d0282043408584d322ba09dc3648601244e107c30482d10252041c09090f300b601ac060870518e101ae6a980bd132a0c243f0405b80d607ec1298c62805b06a40e681d3028204341cb915c805700ac0e6814d017100ae02d84b5005a076c0d280f300ea00ac0a3807c80eb06a40a4915d0c024dfc18891248057016c2ea84d3096a00b40d381a902aa04bc09284f500ea00ac84d8051013e057c11e853b07ca111404286b3003a06ba03ac05b0442134c0aa8131046d016e25a802d000e074c0e4814f029a016c145800f003a08da02dc1c9029a12d4016808902960f9c03a805a811307240a084b5005a06a48ae8601020a053411481d3034e00540af907b078a065c070858f0136041a035cb9d06122dca021c13d02be40b2017c1a91fbe2f42016c25b028e06c2003c06b028e001c33d919f04d5001e09d806b02e603cc05380210356023c218811b000e19040f440078ce206940ba808f011a18a4003814d039a065c01786c1248a010c042861f0059010e0a681cd0d8202240478079004206a427084bb00862f4429d93390d9241fc1d580a104e60274051402f834a023c046814d039a06a401784bb17a21b7c0f6402f839a1c9c35e802e83db0fb437582cd0d3624e49eb411b80d606ac047813b0b5a046c0428119046d046e03581ab011e0084320811b004a29c208dc64101e60084035814d02e60734053814701fa07b42e982cd06ca06a40bd85250356023c09d8629000e13842ab8649026a0bd411682eb0756046c4b3808129023d720f6c5cf20b1073625a8232835701ac0a381a9035621d40bd41ab827601ac0a381a9001e069480e80f0827701ac0a380f3014e06a409d915d01fa13f433d8292827705cc959806b028e03cc053860104ee04ec9f0818f8e0a0a420b9c06b028e18a40d480450ba206ac003807d07ae49d427f8461011e13f411186e7046d01f613b86ad03d901ae05381a902e6063c0e681b100ea01ac0d384b5000211bc03e914c80d74ffc93a82b9000201aa0e6c1a90cf6076c0e38318831f05cc2e880790352063c33d822503b60aa20c7c1730ba2029c03c8629035206c455583e7032e063c0ba8007039a01f41eb84b50a7641fc16b8106803b007410f407d8352003415c84ed00f9063e0b980a70352076c0bd81c7053e48ac0aa8131044208da0c0c2f3018a08fc6f34173835202e433d81c700f24e8c409824682471b0443380a4823304c436f80fc814f00840d48153029e0524079825503be029c33d85c70c2e079411580fd20b204640c78172823303f40d4822b03e6301c34d832106be0b3c12493a2814f054c0a4825503be06a405c81b10ba20f9c0cb80a70272046453a81cc814f054c0a4825503be02e42e88197036203cc0a78079004206a4091831d0622428c0c080b5180e193c68580a705ca187c310827503924ff41eb93cf04f229c20c0c1a9031e0d7c25d82a5052e13ec9bf81c90401048e0a980b90ba209540a481df01e6053c03c81a90246063c25d84fb03020aa689581ef07ad048e05c85d101e6301c09181c907ae4f3c05a810684ab05240a7815300f2008400782a900ea06c405c80f303520aac0d381ed096a072402e84c30c021acc12a84ca855702e403a81b1035249d46c593ff212e002c32384610446181410d93cf05fa29c2154c153035219ec33781db038e0bc414442a58352500a0efc1df15550a7e0279092853702d404c900c853306a4265413b853207fc09d42999f0e07147ca42938c024f8409f406395522e7c183800f1701000e0318002809b01340014035806a000a011c0230005016e02d8002806300c4001428b894e000a05bc0b7000509fe17b800284f7)))) (q (q (ReplayFast.packedGroup 6 0x3eb200bc03f007617c4034817f028e00bc002803304b6148413b816b009a13f40a9814d09c210ac17a8263000e1f2c3e787e904d2005c0248f0a802f13842f8806904c61f44406842b036605ac380803d10ca005c91580190b620a0201ec06908920f0413f8097007a3a8c750848305590126049816b1db203b4263875b1f5200e4432803100923cda01fc03b0be201a40a3802f000a138402a82630fa61e8c382870703aa00cc13b816b09fa00fc78e4055807600140a3802f006609dc0b5804502a6053403c84e1001e080c9838d8b10020b3402a8ec31df63c7415181dd28f9015616681b305aa01540ee801901ee3b2202ac2d5184e285c54e80bf1cf500ee0028147005e00cc13b816b008a054c0a6807909c200ec02a800f260e362c40082cd00ae016c7728f471fb607742c6405b85aa07ac8388a17153a02fc73c40579d823c5477b8f1703d651fa02ac03b000a051c017803304ee05ac026814d08560bd400380550e0e3c5202ac093085605fc12d852104ee05ac270806505aa1c1c77280ed07721df4382875b1fb600e443280311e8e01260558d0a8077051c0178005006613f413b8045075e054c0a68ed51e0e01dc01d87011f3200fe2ea803d84c2416201dcd8b10023ccc7cc81e10b1900ce022807108420242014c0ed22aa098a002c02f028e054c0a6807909c20014019800f214600ec01e8ed31e0a3d7c01482db1fbe3e42014c06527ee3cc40be80ed00e2024401f8e4500520ee43be87810eb61e8404a8e9d0192364412b8f8d0bd606fa01ec021029a00bc0e68033001e1384128805480770014038802f0066024401f800f21464fdc0a6825f0076012401e81791de200cc0a6802f001e00ec0e6802109c2131402ac06306160c1454f403d84be03140e680071d8e00f47734049a33e001201ec0c5098a0a8c01e8e3f00fe3dd201ec1dd12e500ee002919f0066097c062814d02a61384102808680670014017814702a6053403c84e1084e02342128007006600f401d8ed70092037c73b40499dae043c0728e22807b00cc0028425084e054c03c8f87007a3a7408780e51c8900f60198153000a109c7c48425029a3e1c684829d07ca138438086fb1f2602047c881750b1e00f409a82f501360364722403d834a4dfa019c005084a0a74046842707ca01c40178147029a01e4270803d00b61c1c6988f1301da017c7b6817f05aa01941dc877d0e0a1bfc7e68fc91f9605d4275858f20fe3aac02a875b006600e472b8f43013601248fd405582ea001c046814d0126025417a8e57026a137c9cc805526fe06d402b405f89c205340a38005084e1094003803d00b600bc14e87071e2603b41f28071022e0b4c09a82f5012601d47558adb00be1df43828fc903ea3d0c0be80390eb501d621284271d0a1a1a02dc7071dc500f6002814d039a1c1c01e4055815e02d404d8230807b13840a3802f084e02342128007007605347738eeb089e016c76492c5007a1f1c3b0805480b705342708147005e109c0468425000e00ec3828eed053a175c8fd8049191a0f9438286ff1de23bb4777817520b2163c222817080771314158803b04d21f9c829909104ce16c42e285bd1e36027c7aa4005805e051c0a684e100b6023403a843102f202240458099098a0ac401d82690fce414c84882670b6217140028f151e8e027e04f91b4800b00ec26282690fce414c13385c50b62161c3f290d521220ac4131800500ce46c477d809f854206ba04cc7071de1022e02d8075086205e47e687070113016c03a843102f2054c0a684e1010f3eb476f82b11f2501d60a3804d00b60bd412d85350a62148427e81a90bea10bc075817a80d718c4184896a80b7051c0178079004206a4007806b00b6071c0cf825b0a4206a427e805b02f617d40788619003e07f4509405b89fa17d40d4805a80d7021c0bc8075037201aa03ac07503fe03147dd407580ea3f02043c0bd038a097c7ee402f8112023c00780870116051c0d480f9042e026401783d50b2641ec078402f800e0224047814703521d9401784f8813b256405f8b6e811302240bc808f001e021c045814703520274309860f0cfa19dc83d804d01e2009c0c28652813b0274044814502f20534047808b015a07340078087028e054c050870f038602d405380b70146027c83d92b9027d028e0e181a909fa03c49b8860304321c82050c14d011e022c05681cd013a1b040448179001e051c0a98079004204fc364805d013e0344058801f0141027e0a2808f010e022c04f80a303ce163a051c531005d027e25e802e813b02240bc814d011e022c05681cd028e054c04e80a304f6027c0548f930e0e3f32054c1790152115c05386f3016902f67df82031f9902a67f9825f1fa1028e04e808902f20534047808b001e021c0a381530cfa028c05a82bd014f39443838e6e813b022c0a6808f0139028e3208243032a0d7c0c18add058e081c34e409d815a073404e409f84260b341fa812c81130534047808b015a0734044809d84a227ba04cc021005502260478449006e022c0ec800704ba02241098215030e3b1c0be809d048a027c11a87cd049e2c6c9cc938b0c3a026404d829b0f1e024c126811106c6028c74f8ed7028e055c78440a38dfe1c143608fed1fd60a440ba858e813f023c00381d90116112401b825d0112) (q (ReplayFast.packedGroup 6 0xcc4125400d835212d40d3816103b642248e785d5047a20c4006824b06620ccc3ce80390472056c0664017a39e08f4006937f0b3a18042fa8447099630ac1018c32802b12d40d38011001208bc7c0811f0d0900460048015000a011c0084015800a004400486810412004410b908108e248a434085b680230044004800f000e03cc00a8005002e1e6491f85f705a2008403c802d02461b045e380a502aa02c417f83210422041c1289447004633140144015800a02e2008c1cd021a069c25a84d50012003c0d4801101760e5c34985f5036e1baa008c1a7096a13540e68009001e06a400a8011000a1c3c0db803d0a76050409b92ae802b073413b814301fd00460e6810d034e12d426a84cf0012003c0d4901d20f600f405c8015025e01ec10b805d224e1d042c74009801205241418021005600140ef800704c200d400d8011004d00d6010807900362542013c9d713ba275405f89df1aa610341748785062220bc69389ac8037006c012800900420a0c01582ff00f203cc013836d006a280c1cf87b1202242cc4fc4035850603cc03c8009004200ac00d8025004e0bfc1d280351ffa404414687b1142225e49cb831d137500d61b68294804f0bfc4ac895f12c20dbc812401b80120084141802b05fe01e407980070036256401381a512be0744812402783f2286200dc079000a00240a480cf00420a0c01582ff01e6001c1b6802301a6006c75b80e71b91006e1b682ff050603cc0d481a5050a006c27d86c91aa640945ac401b8506041c0d281df097a006c0d880b907ce1a1c328866d058a393c2ca8027010602ac1eb401b897612f4298828303be184430b8675010a006c0838113030a0a3c05a802707861d92011ca0306da0e7c3d89011216604ca008c2a5034a0a0c34686890c2201b2004c0110c2e08dc0088283000a18340038021005600d408c86110076148c00481628023001414180f3000e06a40d880b90022055409884ed09ea008c0228043078e014411085af263a0144025800d027e1b0489e86bd03420b1c2d2818b0662111c34a8175014d011614181b109ea02e42ea813e80870a0c010802b07ad008e1418005036213b455580b9035204e41e087c5032e010a008c283000a06c405c80f30352004429885330a6a12ec2758275027d004600282830172013c0a081b107ce2aac03c800703520084008813d0782065c02180270196040c0ae90f300e6007406b8053263a01ac0de4011828206a427d8005050602e4010802b0092013c0d883e71556001c91583d70b2a09b402681990022008c336826503220a9c02a8045016a4e648068110808b001414180b92456001c127818b0089015614180070d1a05d400281b126ba163c8fb810680470a0c03e40118332001c00880230229013614180070aae069434640498baa0a0c36785ed0d26416417d80f30dd101161418e4d02a6011473280e71b6d011638082831c9a054c0d88021186a30cc6da8e610dee39bc73681a500f205d4022858f07ce41fc06e8e1a808b1bb4188831701d100fe10b80b302ed00f601e81c1018634ba01ecbfb04be2fba01dc1a902f500c61f481a9006202b4006800b20f601642c983cf0996083201cc5d50f2a0f4c006800b07d2016414c40338c024724018907b001602b2018c2c1217100be839901d043500a6839826e803342ac1e7803707a2164c0c481b0802f059416f401380421262008c3830022108c0884009810a05bc0094005805e00140a3803304ee00a402682f50012006400b825b097614d4299816b09fa00c423f933b05de08b49d9870701c500c63838f6e8053002400c8017000a051c017803304ee05ac022814d001e362c400847f1e4a3dc47808f6f1d9a07dc2c640098032005c0028147005e00cc13b816b008a054c0a68079006200e400493071b16200416682031d2e3ca47be82a3098e0272004c4e1029a051c002802f006609dc0b58017003200c401c800904b612ec27e8021085609ac3838f03005217a48878f7a805300a418381f080731c1c76740098062006400b8147005e0014019825b0976148413b816b009a13f40a9814d09c2003c15f86e708560bd4003826b012600e48f893b700123b3c7628ed103ee054201cc5d91a1648ac055807280130afc16991f1276e1c1c00440318032051c01780050066096c25d85350a6613f413b816b009a01140a6850d00de11fc99d82ef004e0b4c116809327661c1c27080090e0a3bb2004c0090e0a3d5a004c0090e0a3c72004c06701da0022014c067005100660a3802f000a00cc026801905ea024c00b825b0a6a09dc0b584fd075e054c0a684e1006201dc7b28ed91e16143423f80ed00ce3cdc1698009877205f401c80088063051c01780050066013400c82f5002e096c25d85350a6613f413b815300623d8423f933b05de08b49d987011f3100c60a3802f000a00cc00c842b04d6001c02682f5002e096c29a85310a4213f413b8153029a13842f1803108fe0b4c01d88650e023e8c7868edb1a8e019c8ca403ba676180c0d483c102d219840c240318bc610ac2708eff1d963d8c0338d470e021f3c7b3912f10ca00c41dc8449012e0b4c156911d0915006600b8005028e00bc019827702d6054c007847f1ec2080c7b24017828e00bc002803304ee05ac0a9803b007e005c0ff8203040a) (ReplayFast.packedGroup 4 0x1e4002800b05060004006808f0c2e002405c801d05fe0c5c18e800f00220404191834d104e26aa008c00f0dda004c1a88010802709645c7848716f900460dd80c70722036c23287b0801f09040808960801b0a3403c8949051a25ec002802100160a3411b81e9050a0a0c4b2865d070643ec4b381cb0082101a005c0010025002600282830415001e9828d0a800b008407d80018352002400780110002085c0e38193000a00ac6c58007009650541ea80ef0b2600bc11b4007801600440048001042e06a40e381930056362c003824e80170024000813d042e01e40038011035200140e381930056002c07c8f350afa07bc00781a907aa1f142ab84fa8017012ca23941507aa4694077400180220024000800d004a0474005802114e1002e008800900021e54855800d034a00dc1e880250016003c09591152112086a006c011001200043ca90ab001e0f3c2ab801902f204aa000c0090036003401080150002005c15782e6802b006c00681db00f20044004908903521c440db801f007e0f8439f8015076e00c419a832b224a09dc0a49456802f002400d800d016a076c25a8011001e06a40bb8015002e457405d8149014d006e0c98179005500360d384b500220024844800f03520584006822f041a05042c984f922ba017483d803308e2))) (q (ReplayFast.packedGroup 2 0xa1428289a0800700040128079000e0a144a640018002000a003c07900422542001c0790042254401089df0042002c368918b13a900060108001038607a400282830002000c0e180d5011e185c00480b903c6001c10e8cf302da1fc40304007800a0a0c00080030012078c30b808f0172070c00385608003) (q (ReplayFast.packedGroup 1 0x280a001c0010006001c005856502b21c2c00281a3034a079401280f90042274c4cc89d725f612c43c6851d13a9001e00580050002068c0d281e5004a) (ReplayFast.packedGroup 0 0xb0006001400081a3034a079414181cf0a0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35322 : (runProg 6 (evenMask 217) (s35322,get4 s35322 0) p35322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h60 h64 h76 h78 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s35322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7852 u64 64),(R u1 Z3 1)⟩,⟨Z1009,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1009,Z1009⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6860,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,(R (R Z4162 u14 14) u78 78),Z141,Z141⟩,⟨(R u24 Z1206 24),Z5330,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1983,Z6190,Z1983,Z1983⟩,⟨(R u120 Z2883 120),Z7059,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4416,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1414,Z5453,Z1414,Z1414⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7323,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5090 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5656,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2477 80),(R Z6672 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3428,Z7625,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),Z5203,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1848,Z6052,Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R Z6900 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4192,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z5357,Z1307,Z1307⟩,⟨(R u8 Z2045 8),Z6252,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2946,Z7122,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z539 76),Z4566,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1461 u124 124),Z5480,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2314 109),Z6526,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z7490,Z3205,Z3205⟩⟩,⟨⟨Z926,(R (R Z5108 u14 14) u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5736,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6704,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,Z5234,Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z6094,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),Z6966,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4284 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1351,Z5388,Z1351,Z1351⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨(R Z2995 u124 124),Z7179,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4692,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1495 93),Z5544,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R Z6568 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7523,Z3263,Z3263⟩⟩,⟨⟨Z967,(R (R Z5128 u14 14) u78 78),Z967,Z967⟩,⟨Z1750,(R Z5821 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6738,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,Z7742,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4138 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5291 u103 103),Z1167,Z1167⟩,⟨Z1956,Z6136,Z1956,Z1956⟩,⟨(R u120 Z2817 120),Z7010,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4334,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1388,Z5422,Z1388,Z1388⟩,⟨Z2189,(R Z6400 u64 64),Z2189,Z2189⟩,⟨Z3042,Z7249,Z3042,Z3042⟩⟩,⟨⟨Z724,(R (R Z5072 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1533 93),Z5599,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z6608,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3328,Z7579,Z3328,Z3328⟩⟩,⟨⟨Z993,(R (R Z5148 u14 14) u78 78),Z993,Z993⟩,⟨Z1788,Z5968,Z1788,Z1788⟩,⟨(R u49 Z2577 49),Z6812,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3688,(R Z7795 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5181 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u44 Z1829 44),Z6020,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2628,Z6876,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4166 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5338,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1994,Z6200,Z1994,Z1994⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7085,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4464,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u60 Z1426 60),Z5458,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6496,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3105,Z7345,Z3105,Z3105⟩⟩,⟨⟨Z883,(R (R (R Z5094 u14 14) u78 78) u103 103),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5671,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6680,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3464,Z7691,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u93 Z1076 93),Z5213,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z6064,Z1856,Z1856⟩,⟨Z2734,Z6918,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z263 8),Z4234,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1327,Z5366,Z1327,Z1327⟩,⟨(R u120 Z2068 120),Z6272,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z2959 60),Z7129,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4592 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1483 29),Z5522,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6536,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7495,Z3209,Z3209⟩⟩,⟨⟨Z930,(R (R Z5114 u14 14) u78 78),Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5753 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6712 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,Z7720,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4122 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z5246,Z1140,Z1140⟩,⟨Z1924,Z6102,Z1924,Z1924⟩,⟨Z2778,Z6986,Z2778,Z2778⟩⟩,⟨⟨(R Z347 u72 72),Z4308,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1355,(R Z5396 u103 103),Z1355,Z1355⟩,⟨Z2156,Z6370,Z2156,Z2156⟩,⟨Z2999,Z7209,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5057 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5560 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6580,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3298 120),Z7540,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z971,(R (R Z5132 u14 14) u78 78),Z971,Z971⟩,⟨Z1754,Z5852,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6747 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z7756,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4144 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,Z5312,Z1191,Z1191⟩,⟨Z1963,Z6148,Z1963,Z1963⟩,⟨Z2828,(R Z7015 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4350,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1400,Z5430,Z1400,Z1400⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨(R Z3046 u124 124),(R Z7271 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5076 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),Z5606,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6616,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3351,Z7586,Z3351,Z3351⟩⟩,⟨⟨Z997,(R (R Z5155 u14 14) u78 78),Z997,Z997⟩,⟨(R Z1812 u103 103),Z5980,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6831,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3729,(R Z7814 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,(R (R Z5192 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u44 Z1833 44),(R Z6028 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2666 120),Z6888,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4171 u14 14) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1255 29),Z5342,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,Z6216,Z2001,Z2001⟩,⟨(R u49 Z2895 49),Z7091,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4512,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u76 Z1442 76),(R Z5465 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6504,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7354,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z907,(R (R Z5100 u14 14) u78 78),Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5709 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,Z7695,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1088 93),Z5223,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u108 108),Z6072,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2757 u56 56),Z6950,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4258,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1341,(R Z5374 u103 103),Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6284,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z7137,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z548 76),(R Z4644 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),Z5531,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6548,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),Z7512,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z934,(R (R Z5118 u14 14) u78 78),Z934,Z934⟩,⟨Z1723,(R Z5762 u103 103),Z1723,Z1723⟩,⟨Z2522,Z6722,Z2522,Z2522⟩,⟨Z3614,Z7727,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4128 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),Z5267,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1937,Z6116,Z1937,Z1937⟩,⟨Z2787,(R Z6991 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4318,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,Z5403,Z1359,Z1359⟩,⟨Z2180,Z6382,Z2180,Z2180⟩,⟨(R u60 Z3005 60),Z7224,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5062 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1504 29),Z5570,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6588,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3305 120),Z7544,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z984,(R (R Z5138 u14 14) u78 78),Z984,Z984⟩,⟨Z1760,Z5935,Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z6796,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3649,(R Z7762 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4150 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),Z5316,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,Z6158,Z1968,Z1968⟩,⟨(R u120 Z2868 120),Z7029,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5436,Z1406,Z1406⟩,⟨Z2232,Z6420,Z2232,Z2232⟩,⟨(R Z3050 u124 124),(R Z7282 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z776,(R (R (R Z5080 u14 14) u78 78) u103 103),Z776,Z776⟩,⟨(R u29 Z1565 29),(R Z5627 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),(R Z6628 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3359,Z7602,Z3359,Z3359⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5159 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1817 u103 103),Z5992,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z6840,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3741,Z7835,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),Z5197,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,Z6038,Z1837,Z1837⟩,⟨(R Z2678 u124 124),Z6893,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4184 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2034 8),(R Z6232 u64 64),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2933 113),Z7103,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4551,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1450,(R Z5473 u103 103),Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z6516,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),(R Z7376 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z922,(R (R Z5104 u14 14) u78 78),Z922,Z922⟩,⟨(R u80 Z1648 80),(R Z5725 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2509 113),Z6694,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7702,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1107 24),Z5228,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1869 u108 108),Z6084,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2769,(R Z6958 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4274,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1347,Z5381,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z7160,Z2991,Z2991⟩⟩,⟨⟨Z556,Z4652,Z556,Z556⟩,⟨(R u93 Z1491 93),Z5536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6556,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z7517,Z3258,Z3258⟩⟩,⟨⟨Z958,(R (R Z5122 u14 14) u78 78),Z958,Z958⟩,⟨Z1735,(R Z5789 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6729,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7733,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4134 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1154 24),(R Z5285 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1946,Z6128,Z1946,Z1946⟩,⟨(R Z2808 u56 56),Z6996,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u8 Z357 8),Z4328,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1370,Z5417,Z1370,Z1370⟩,⟨(R Z2185 u108 108),Z6390,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z7242,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5066 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5586,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6596,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,(R Z7556 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z989,(R (R Z5142 u14 14) u78 78),Z989,Z989⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3677,(R Z7775 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4155 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨Z1973,Z6178,Z1973,Z1973⟩,⟨(R u120 Z2874 120),Z7044,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z459,Z4388,Z459,Z459⟩,⟨Z1410,Z5443,Z1410,Z1410⟩,⟨(R Z2237 u108 108),Z6432,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3056 60),Z7312,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5086 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1569 29),Z5645,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6660,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3417,(R Z7611 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1005,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1005,Z1005⟩,⟨Z1821,Z6000,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3761,(R Z7842 u64 64),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1017,(R (R Z5176 u14 14) u78 78),Z1017,Z1017⟩,⟨(R u44 Z1826 44),Z6014,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2616 113),Z6861,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z147 8),(R (R Z4163 u14 14) u78 78),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5332 u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1984,Z6192,Z1984,Z1984⟩,⟨(R u120 Z2887 120),Z7066,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4418,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1417 60),Z5454,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2243 44),(R Z6446 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 Z3067 60),Z7326,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5091 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2481 80),Z6674,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3460,(R Z7629 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z5207,Z1042,Z1042⟩,⟨Z1850,Z6058,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6906,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z4194,Z244,Z244⟩,⟨Z1321,Z5358,Z1321,Z1321⟩,⟨(R u8 Z2048 8),Z6256,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2947 60),Z7125,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4568,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1469 29),(R Z5483 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6528,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7491,Z3206,Z3206⟩⟩,⟨⟨Z927,(R (R Z5109 u14 14) u78 78),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5737,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6706 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z7709,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z5239 u103 103),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z6096,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2774 120),(R Z6970 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z320,Z4288,Z320,Z320⟩,⟨Z1352,Z5389,Z1352,Z1352⟩,⟨(R u44 Z2150 44),Z6364,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2996 u124 124),Z7182,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4704,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1496 93),Z5545,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6570,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3292 120),Z7525,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z968,(R (R Z5129 u14 14) u78 78),Z968,Z968⟩,⟨Z1751,(R Z5827 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6739,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,Z7743,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4140 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1186,Z5296,Z1186,Z1186⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨(R u120 Z2818 120),Z7011,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4336,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1394,(R Z5423 u103 103),Z1394,Z1394⟩,⟨(R u44 Z2197 44),Z6406,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3043,Z7251,Z3043,Z3043⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5073 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5600 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6610,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7580,Z3335,Z3335⟩⟩,⟨⟨(R u24 Z994 24),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6815,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,Z7805,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,(R (R Z5182 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1830,Z6022,Z1830,Z1830⟩,⟨(R Z2651 u56 56),(R Z6882 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4167 u14 14) u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5339,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1996,Z6204,Z1996,Z1996⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7086,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4476,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u60 Z1431 60),Z5459,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6498,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7347,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z894,(R (R Z5095 u14 14) u78 78),Z894,Z894⟩,⟨(R u93 Z1594 93),Z5693,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),Z6681,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3465,Z7692,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5215,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z6066,Z1857,Z1857⟩,⟨Z2742,Z6924,Z2742,Z2742⟩⟩,⟨⟨Z283,Z4236,Z283,Z283⟩,⟨Z1330,Z5368,Z1330,Z1330⟩,⟨(R u120 Z2070 120),Z6274,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z2962 60),Z7131,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4623 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1484 93),(R Z5524 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6538,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7496,Z3211,Z3211⟩⟩,⟨⟨Z931,(R (R Z5115 u14 14) u78 78),Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5754,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6713,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,Z7721,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4123 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),Z5257,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1930,Z6106,Z1930,Z1930⟩,⟨Z2779,Z6987,Z2779,Z2779⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4309,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,Z5397,Z1356,Z1356⟩,⟨Z2170,Z6372,Z2170,Z2170⟩,⟨(R u60 Z3000 60),Z7216,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5058 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1500,(R Z5561 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6582,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3299 120),Z7541,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z979,(R (R Z5133 u14 14) u78 78),Z979,Z979⟩,⟨Z1755,Z5856,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6756,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,Z7757,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4146 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z5313,Z1193,Z1193⟩,⟨Z1965,Z6150,Z1965,Z1965⟩,⟨Z2831,Z7024,Z2831,Z2831⟩⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨Z2229,Z6414,Z2229,Z2229⟩,⟨(R Z3047 u124 124),Z7278,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5077 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1555 29),Z5610,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6620,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,(R Z7587 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z998,(R (R Z5156 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1813 u103 103),Z5986,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3733,Z7815,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,Z5193,Z1031,Z1031⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨(R u120 Z2667 120),Z6890,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z194,(R (R Z4172 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1281 93),Z5343,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2002,Z6220,Z2002,Z2002⟩,⟨(R u113 Z2921 113),Z7093,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨Z1444,Z5466,Z1444,Z1444⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6510,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7356,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z908,(R (R Z5101 u14 14) u78 78),Z908,Z908⟩,⟨(R u80 Z1638 80),Z5710,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),(R Z6688 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R Z7696 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,Z5224,Z1091,Z1091⟩,⟨(R Z1866 u108 108),Z6078,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2762 120),Z6951,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4266,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1342,Z5375,Z1342,Z1342⟩,⟨(R u45 Z2089 45),Z6286,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2982,Z7139,Z2982,Z2982⟩⟩,⟨⟨Z551,(R Z4647 u103 103),Z551,Z551⟩,⟨(R u93 Z1488 93),Z5532,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6550,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z7513,Z3237,Z3237⟩⟩,⟨⟨Z936,(R (R (R Z5119 u14 14) u78 78) u103 103),Z936,Z936⟩,⟨Z1725,(R Z5767 u103 103),Z1725,Z1725⟩,⟨(R u49 Z2523 49),Z6723,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,Z7730,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4130 u14 14) u78 78),Z87,Z87⟩,⟨Z1146,(R Z5269 u103 103),Z1146,Z1146⟩,⟨Z1940,Z6118,Z1940,Z1940⟩,⟨Z2803,Z6992,Z2803,Z2803⟩⟩,⟨⟨(R Z352 u103 103),Z4319,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1360,Z5407,Z1360,Z1360⟩,⟨Z2182,Z6384,Z2182,Z2182⟩,⟨(R u60 Z3006 60),Z7238,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5063 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1505 29),Z5576,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6590,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3310 120),(R Z7545 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z985,(R (R Z5139 u14 14) u78 78),Z985,Z985⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6798,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,(R Z7767 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4151 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),Z5317,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨(R u120 Z2869 120),(R Z7030 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4380,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨Z2233,Z6426,Z2233,Z2233⟩,⟨Z3051,Z7285,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5081 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5631 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6654,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3392,Z7606,Z3392,Z3392⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5160 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6842,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3756,(R Z7836 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z5198,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z1838 44),Z6046,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z6895,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4186 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z5353,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2037 8),Z6242,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2934 113),(R Z7106 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4554,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1451 76),Z5474,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2303 45),Z6518,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3181 u64 64),Z7383,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z923,(R (R Z5105 u14 14) u78 78),Z923,Z923⟩,⟨(R u80 Z1651 80),(R Z5727 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R Z7704 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1108 24),Z5229,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1870 u108 108),Z6086,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2770,Z6961,Z2770,Z2770⟩⟩,⟨⟨Z300,Z4276,Z300,Z300⟩,⟨Z1348,(R Z5382 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6352,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z7162 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z557,Z4656,Z557,Z557⟩,⟨(R u93 Z1492 93),Z5537,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6560,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3259,Z7519,Z3259,Z3259⟩⟩,⟨⟨Z959,(R (R Z5125 u14 14) u78 78),Z959,Z959⟩,⟨Z1736,(R Z5790 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2527 49),(R Z6730 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,Z7735,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4135 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),(R Z5286 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1948,Z6130,Z1948,Z1948⟩,⟨(R Z2809 u56 56),Z7003,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4330,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1380,Z5418,Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6392,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3037,Z7245,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5067 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5591,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z6598 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,Z7559,Z3319,Z3319⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5143 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨Z2574,Z6807,Z2574,Z2574⟩,⟨Z3680,Z7784,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4156 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1202 24),Z5326,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1974,Z6180,Z1974,Z1974⟩,⟨(R u120 Z2877 120),Z7047,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4392 u103 103),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1411,(R Z5446 u103 103),Z1411,Z1411⟩,⟨(R Z2238 u108 108),Z6434,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7314,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z5087 u14 14) u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1580 93),Z5646,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),Z6664,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3422,Z7619,Z3422,Z3422⟩⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6850,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3762,Z7844,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R (R Z5177 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u44 Z1827 44),Z6016,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2617 113),(R Z6862 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4164 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5334,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1987,Z6194,Z1987,Z1987⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7082,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4422,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u60 Z1420 60),Z5455,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6448 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7343,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5092 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5664 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u108 108),Z6676,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3462,Z7688,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z5208,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z6060,Z1851,Z1851⟩,⟨(R u113 Z2720 113),Z6909,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z4196,Z247,Z247⟩,⟨Z1322,Z5362,Z1322,Z1322⟩,⟨(R Z2051 u56 56),Z6260,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2952,Z7126,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z542 76),Z4586,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1471 29),Z5502,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),(R Z6532 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7492,Z3207,Z3207⟩⟩,⟨⟨Z928,(R (R Z5110 u14 14) u78 78),Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,Z7710,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z5240,Z1138,Z1138⟩,⟨(R u109 Z1917 109),(R Z6098 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2775 120),Z6982,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z340,Z4294,Z340,Z340⟩,⟨Z1353,(R Z5391 u103 103),Z1353,Z1353⟩,⟨(R u44 Z2151 44),Z6366,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,Z7202,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z594 76),Z4706,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1497 93),Z5550,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z6572,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z7531,Z3293,Z3293⟩⟩,⟨⟨Z969,(R (R (R Z5130 u14 14) u78 78) u103 103),Z969,Z969⟩,⟨Z1752,Z5841,Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6740,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,Z7745,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4142 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1187,Z5297,Z1187,Z1187⟩,⟨Z1960,Z6140,Z1960,Z1960⟩,⟨(R u120 Z2820 120),Z7013,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4338 u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1395,Z5425,Z1395,Z1395⟩,⟨(R u44 Z2198 44),Z6408,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3044,Z7259,Z3044,Z3044⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5074 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1552 u78 78),Z5601,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),Z6612,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z7582,Z3339,Z3339⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z5150 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1799,Z5976,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3725,Z7806,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5185 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1831,Z6024,Z1831,Z1831⟩,⟨(R u120 Z2660 120),Z6885,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4168 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5340,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1998,Z6212,Z1998,Z1998⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7087,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4483 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1440,Z5463,Z1440,Z1440⟩,⟨(R u44 Z2253 44),Z6500,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7350,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z904,(R (R Z5096 u14 14) u78 78),Z904,Z904⟩,⟨(R u93 Z1595 93),Z5701,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2494 49),Z6682,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3467,Z7693,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z5217,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z6068,Z1860,Z1860⟩,⟨Z2743,Z6927,Z2743,Z2743⟩⟩,⟨⟨Z292,Z4254,Z292,Z292⟩,⟨Z1335,Z5371,Z1335,Z1335⟩,⟨(R u120 Z2073 120),Z6276,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2965,Z7134,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z546 76),(R Z4624 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),Z5526,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6540,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),Z7498,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z932,(R (R Z5116 u14 14) u78 78),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5755,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6720,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3596,(R Z7722 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4124 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R Z5260 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,Z6108,Z1931,Z1931⟩,⟨Z2780,Z6989,Z2780,Z2780⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4314,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z5398,Z1357,Z1357⟩,⟨Z2171,Z6378,Z2171,Z2171⟩,⟨(R u60 Z3002 60),Z7218,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5059 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1501 29),(R Z5564 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3300,Z7542,Z3300,Z3300⟩⟩,⟨⟨Z980,(R (R Z5136 u14 14) u78 78),Z980,Z980⟩,⟨Z1756,Z5883,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6793,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,(R Z7758 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4147 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,Z5314,Z1194,Z1194⟩,⟨Z1966,Z6154,Z1966,Z1966⟩,⟨(R Z2839 u103 103),Z7025,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4366,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z5433,Z1403,Z1403⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨(R Z3048 u124 124),Z7280,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5078 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1556 29),Z5611,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6624,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3355,Z7591,Z3355,Z3355⟩⟩,⟨⟨Z999,(R (R (R Z5157 u14 14) u78 78) u103 103),Z999,Z999⟩,⟨(R Z1814 u103 103),Z5988,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6836,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3735,(R Z7816 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1035,Z5194,Z1035,Z1035⟩,⟨(R u44 Z1835 44),Z6034,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2670,Z6891,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4182 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5345,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z6224,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7099,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4534,Z531,Z531⟩,⟨(R u76 Z1445 76),Z5471,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6512,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7364,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z920,(R (R Z5102 u14 14) u78 78),Z920,Z920⟩,⟨(R u80 Z1642 80),(R Z5717 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2507 113),Z6690,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,Z7697,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5225,Z1095,Z1095⟩,⟨Z1867,Z6080,Z1867,Z1867⟩,⟨(R u120 Z2763 120),Z6954,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4272,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1344,Z5376,Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z6288,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z7146,Z2989,Z2989⟩⟩,⟨⟨Z554,(R Z4648 u103 103),Z554,Z554⟩,⟨(R u93 Z1489 93),(R Z5534 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6552,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z7514,Z3242,Z3242⟩⟩,⟨⟨Z941,(R (R Z5120 u14 14) u78 78),Z941,Z941⟩,⟨Z1733,Z5768,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6725,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,(R Z7731 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4131 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1147 u88 88),Z5276,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1941,Z6120,Z1941,Z1941⟩,⟨Z2805,Z6993,Z2805,Z2805⟩⟩,⟨⟨(R u8 Z354 8),Z4322,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1368,Z5410,Z1368,Z1368⟩,⟨(R Z2183 u108 108),Z6386,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3009 60),Z7239,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5064 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1507 29),Z5579,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6592,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3313 u124 124),Z7552,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z986,(R (R (R Z5140 u14 14) u78 78) u103 103),Z986,Z986⟩,⟨Z1762,Z5956,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,Z7770,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4152 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),Z5318,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,Z6164,Z1971,Z1971⟩,⟨(R u120 Z2871 120),Z7039,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z5441,Z1408,Z1408⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R Z7291 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5082 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),Z5633,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6656,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3395,Z7607,Z3395,Z3395⟩⟩,⟨⟨Z1003,(R (R Z5163 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6845,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3758,Z7840,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,(R Z5200 u103 103),Z1039,Z1039⟩,⟨Z1845,Z6048,Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z6896,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4187 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z5355 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2039 8),Z6244,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2939 113),Z7118,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4558 u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u76 Z1453 76),Z5476,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2312 45),Z6520,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z7385,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z924,(R (R Z5106 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1654 u88 88),(R Z5731 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),(R Z6698 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z7706,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),Z5230,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨(R u120 Z2771 120),Z6962,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u8 Z308 8),Z4280,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1349,Z5383,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),Z7165,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,Z4668,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5541,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨Z3260,Z7520,Z3260,Z3260⟩⟩,⟨⟨Z960,(R (R Z5126 u14 14) u78 78),Z960,Z960⟩,⟨Z1737,(R Z5795 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6735,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7738,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4136 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1157 24),(R Z5287 u103 103),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1951,Z6132,Z1951,Z1951⟩,⟨(R Z2810 u56 56),Z7004,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 Z360 8),Z4331,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1382,Z5420,Z1382,Z1382⟩,⟨Z2187,Z6396,Z2187,Z2187⟩,⟨Z3038,Z7246,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5068 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5592,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R Z6600 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,(R Z7565 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z991,(R (R Z5146 u14 14) u78 78),Z991,Z991⟩,⟨Z1786,Z5964,Z1786,Z1786⟩,⟨Z2575,Z6808,Z2575,Z2575⟩,⟨Z3682,(R Z7786 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),Z5328,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨(R u120 Z2878 120),Z7050,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4396,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1412,Z5447,Z1412,Z1412⟩,⟨(R Z2239 u108 108),Z6436,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3061 60),Z7315,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5088 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5652,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2471 80),Z6666,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3424,Z7620,Z3424,Z3424⟩⟩,⟨⟨(R u24 Z1007 24),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1823 44),Z6008,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),(R Z6855 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3763,Z7846,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1019,(R (R Z5178 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1828,Z6018,Z1828,Z1828⟩,⟨Z2626,(R Z6873 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4165 u14 14) u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1212 24),Z5335,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1989,Z6196,Z1989,Z1989⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7084,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z495,Z4444,Z495,Z495⟩,⟨(R u60 Z1422 60),Z5457,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u44 Z2247 44),Z6494,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7344,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5093 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5666,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6678,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z7689,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),Z5211,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨Z2731,Z6912,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z250 8),Z4200,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1323,Z5363,Z1323,Z1323⟩,⟨Z2067,Z6264,Z2067,Z2067⟩,⟨(R u60 Z2958 60),(R Z7127 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z543 76),Z4588,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1472 29),Z5516,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),Z6534,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7493,Z3208,Z3208⟩⟩,⟨⟨Z929,(R (R Z5113 u14 14) u78 78),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6710 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7711 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5245,Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R Z6100 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2776 120),Z6984,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z343,Z4296,Z343,Z343⟩,⟨Z1354,(R Z5392 u103 103),Z1354,Z1354⟩,⟨(R u44 Z2152 44),Z6368,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2998 u124 124),Z7207,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4708,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1498 93),(R Z5559 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6578,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3294,Z7533,Z3294,Z3294⟩⟩,⟨⟨Z970,(R (R Z5131 u14 14) u78 78),Z970,Z970⟩,⟨Z1753,Z5845,Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R Z7747 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4143 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1190,Z5302,Z1190,Z1190⟩,⟨Z1962,Z6146,Z1962,Z1962⟩,⟨(R u120 Z2822 120),Z7014,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4340 u103 103),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1396,Z5426,Z1396,Z1396⟩,⟨(R u44 Z2199 44),Z6410,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3045,Z7266,Z3045,Z3045⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5075 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u45 Z2396 45),Z6614,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3341,Z7585,Z3341,Z3341⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5152 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1800,Z5978,Z1800,Z1800⟩,⟨(R u49 Z2586 49),Z6829,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3726,Z7810,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,(R (R Z5186 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u44 Z1832 44),(R Z6026 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2661 120),Z6887,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4170 u14 14) u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5341,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1999,Z6214,Z1999,Z1999⟩,⟨Z2893,Z7089,Z2893,Z2893⟩⟩,⟨⟨Z505,Z4492,Z505,Z505⟩,⟨Z1441,Z5464,Z1441,Z1441⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6502,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7351,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z906,(R (R Z5097 u14 14) u78 78),Z906,Z906⟩,⟨Z1606,Z5707,Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6683,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3488,Z7694,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z5222,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z6070,Z1863,Z1863⟩,⟨Z2754,Z6946,Z2754,Z2754⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4256,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1337,Z5373,Z1337,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),Z6280,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2978,(R Z7136 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z547 76),(R Z4627 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),Z5527,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6546,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),(R Z7500 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z933,(R (R Z5117 u14 14) u78 78),Z933,Z933⟩,⟨Z1712,(R Z5761 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6721,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,Z7725,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4126 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),Z5263,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1936,Z6114,Z1936,Z1936⟩,⟨Z2785,Z6990,Z2785,Z2785⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4316,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨Z2179,Z6380,Z2179,Z2179⟩,⟨(R u60 Z3004 60),Z7221,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5060 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5565 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6586,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3304 120),Z7543,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z983,(R (R Z5137 u14 14) u78 78),Z983,Z983⟩,⟨Z1759,Z5902,Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z6795,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3647,Z7761,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4148 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),Z5315,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨(R u120 Z2867 120),(R Z7026 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5434,Z1404,Z1404⟩,⟨Z2231,Z6418,Z2231,Z2231⟩,⟨(R Z3049 u124 124),Z7281,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z767,(R (R Z5079 u14 14) u78 78),Z767,Z767⟩,⟨(R u29 Z1557 29),(R Z5625 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R Z6626 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z5158 u14 14) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1815,Z5990,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6839,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3738,(R Z7817 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),Z5196,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z1836 44),Z6036,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2673 120),Z6892,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4183 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5347,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2032,Z6228,Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z7101,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4536,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1447 76),Z5472,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2297 45),Z6514,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z7367,Z3158,Z3158⟩⟩,⟨⟨Z921,(R (R Z5103 u14 14) u78 78),Z921,Z921⟩,⟨(R u80 Z1644 80),Z5723,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,Z7699,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),(R Z5227 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1868 u108 108),Z6082,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2764 120),Z6957,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4273,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1346,Z5380,Z1346,Z1346⟩,⟨(R u109 Z2115 109),(R Z6292 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,(R Z7151 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z555,Z4650,Z555,Z555⟩,⟨(R u93 Z1490 93),Z5535,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6554,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,Z7516,Z3244,Z3244⟩⟩,⟨⟨Z957,(R (R Z5121 u14 14) u78 78),Z957,Z957⟩,⟨Z1734,Z5772,Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6728,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R Z7732 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4132 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z5280,Z1148,Z1148⟩,⟨Z1943,Z6126,Z1943,Z1943⟩,⟨Z2807,Z6995,Z2807,Z2807⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4326,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1369,Z5411,Z1369,Z1369⟩,⟨(R Z2184 u108 108),Z6388,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3015,Z7240,Z3015,Z3015⟩⟩,⟨⟨Z618,(R (R (R Z5065 u14 14) u78 78) u103 103),Z618,Z618⟩,⟨(R u29 Z1509 29),Z5580,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6594,Z2382,Z2382⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩,⟨⟨Z988,(R (R Z5141 u14 14) u78 78),Z988,Z988⟩,⟨Z1763,Z5958,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,Z7773,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4154 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R Z5319 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,(R Z6168 u64 64),Z1972,Z1972⟩,⟨(R u120 Z2872 120),Z7042,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z455,Z4384,Z455,Z455⟩,⟨Z1409,Z5442,Z1409,Z1409⟩,⟨(R Z2236 u108 108),Z6430,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7311,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5083 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),Z5638,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6658,Z2435,Z2435⟩,⟨Z3413,Z7608,Z3413,Z3413⟩⟩,⟨⟨Z1004,(R (R Z5164 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u44 Z1820 44),Z5998,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),(R Z6847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3759,(R Z7841 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),Z5201,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1847,Z6050,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z6899,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4188 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z5356,Z1304,Z1304⟩,⟨(R u8 Z2043 8),Z6250,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2942,Z7120,Z2942,Z2942⟩⟩,⟨⟨Z538,(R Z4560 u103 103),Z538,Z538⟩,⟨(R u76 Z1456 76),Z5479,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2313 109),Z6524,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7390,Z3195,Z3195⟩⟩,⟨⟨Z925,(R (R (R Z5107 u14 14) u78 78) u103 103),Z925,Z925⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5732,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z7707,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨(R u45 Z1873 45),Z6092,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2772 120),Z6963,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4281 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1350,Z5384,Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z6360,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),(R Z7169 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z564,Z4676,Z564,Z564⟩,⟨(R u93 Z1494 93),(R Z5543 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z6566 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,Z7522,Z3261,Z3261⟩⟩,⟨⟨Z962,(R (R Z5127 u14 14) u78 78),Z962,Z962⟩,⟨Z1749,Z5800,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6737,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R Z7740 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4137 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1158 24),(R Z5290 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1954,Z6134,Z1954,Z1954⟩,⟨(R u120 Z2815 120),(R Z7008 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4332,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1383,Z5421,Z1383,Z1383⟩,⟨(R Z2188 u108 108),(R Z6398 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3041,(R Z7247 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5071 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6606,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3323,Z7578,Z3323,Z3323⟩⟩,⟨⟨Z992,(R (R Z5147 u14 14) u78 78),Z992,Z992⟩,⟨Z1787,Z5966,Z1787,Z1787⟩,⟨(R u49 Z2576 49),Z6810,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,Z7789,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4160 u14 14) u78 78) u103 103),Z139,Z139⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5329,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1976,Z6184,Z1976,Z1976⟩,⟨(R u120 Z2880 120),Z7054,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4404,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,Z5449,Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6440,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7321,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5089 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5655 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2476 80),Z6668,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3427,(R Z7622 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,Z6010,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3764,(R Z7848 u64 64),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35322 ok35322)
