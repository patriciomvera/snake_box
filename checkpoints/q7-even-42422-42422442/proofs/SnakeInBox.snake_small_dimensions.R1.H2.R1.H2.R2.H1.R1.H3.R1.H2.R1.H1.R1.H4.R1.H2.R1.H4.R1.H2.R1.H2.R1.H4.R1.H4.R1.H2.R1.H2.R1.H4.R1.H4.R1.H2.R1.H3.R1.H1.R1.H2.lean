import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s21280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 524318) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 137999850012710) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 9002893910262034235440) (lf 65426915254343) (lf 65426915254343)) (lf 136905775456441)) (node (node (lf 1155085) (lf 7527172400960118521908) (lf 1155085) (lf 1155085)) (node (lf 11511308769138242404404) (lf 1130533262130511942) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 53332690018385) (lf 3260711)) (node (node (lf 12416376969) (lf 117661971955796) (lf 12416376969) (lf 12416376969)) (node (lf 97926681115941660810297348) (lf 828737103596027912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3244397)) (node (node (lf 7046832137) (lf 1130538755796418572) (lf 7046832137) (lf 7046832137)) (node (lf 1663115) (lf 747687704002871332) (lf 1663115) (lf 1663115)) (lf 16577880275) (lf 1597504))) (node (node (node (lf 7158066364012550996100) (lf 98967589650476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 1130512369932877872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 891813887195267128) (lf 48934106603593) (lf 48934106603593)) (lf 1139548161054572732)) (node (node (lf 1171595) (lf 12214599734) (lf 1171595) (lf 1171595)) (node (lf 1564843) (lf 138004547862616) (lf 1564843) (lf 1564843)) (lf 1876163) (lf 3375425)) (node (node (lf 303139) (lf 698140414741495816) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 6051207673089068548108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040960235) (lf 3277175)) (node (node (lf 90671650296583557193433100) (lf 1130537656418992142) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990904631520952460) (lf 828752497295687716) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104933028053) (lf 13691805772))) (node (node (node (lf 13221666949) (lf 116559775957036) (lf 13221666949) (lf 13221666949)) (node (lf 31339772698647) (lf 1130512370469748792) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 127550328864848) (lf 1827037) (lf 1827037)) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 14227767360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 1130538762775740532) (lf 4094074909) (lf 4094074909)) (lf 7852564517) (lf 3539273)) (node (node (lf 1026919682161262724) (lf 1044920334828765192) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874311) (lf 6789140487533087719438) (lf 57729796874311) (lf 57729796874311)) (lf 16980484301) (lf 109962102112286)) (node (node (lf 8707709974640019669132) (lf 747682760361295894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791060552) (lf 1107975676206120996) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 13798705064517816729654) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 109962840309806) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 1044942876092203076) (lf 135801968320663) (lf 135801968320663)) (lf 6510321741) (lf 3277077)) (node (node (lf 47830836371475) (lf 116561655005256) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819284142) (lf 747672310303211528) (lf 12819284142) (lf 12819284142)) (lf 7047274567) (lf 3359067)) (node (node (lf 2617548809) (lf 1130500272888872972) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485877768) (lf 738671708655091732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1958063) (lf 12080144436)) (node (node (lf 131404458746023) (lf 828752501791981604) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135043605) (lf 891803991590617126) (lf 64327135043605) (lf 64327135043605)) (lf 8121147497) (lf 524316)))) (node (node (node (node (lf 155655) (lf 786462) (lf 155655) (lf 155655)) (node (lf 16308936883) (lf 1130531060959739942) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 9076689893756261417008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905708437688)) (node (node (lf 9887797121270128132100) (lf 112162266251316) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16711622837) (lf 10402594896) (lf 16711622837) (lf 16711622837)) (lf 6510288977) (lf 3457325)) (node (node (lf 1515657) (lf 14362083414) (lf 1515657) (lf 1515657)) (node (lf 112713432342661) (lf 7305793433487435923464) (lf 112713432342661) (lf 112713432342661)) (lf 13282196222757368004680) (lf 3260783)) (node (node (lf 7181033515) (lf 1130494775464869902) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 7231916400593078714404) (lf 59928820162629) (lf 59928820162629)) (lf 68727597867123) (lf 954873083104755784))) (node (node (node (lf 2483101701) (lf 963864884029161516) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 96765278355504) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 8707908139066776682552) (lf 66526426882121) (lf 66526426882121)) (lf 8389402689)) (node (node (lf 1171597) (lf 954873077803057216) (lf 1171597) (lf 1171597)) (node (lf 1466523) (lf 1062977065811017832) (lf 1466523) (lf 1466523)) (lf 1892547) (lf 3178821)) (node (node (lf 1351843) (lf 792718755695558664) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 7305649320498383061004) (lf 15503794375) (lf 15503794375)) (lf 1941613) (lf 3187075)) (node (node (lf 97318390292645) (lf 1130504671472320532) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097415308) (lf 7305793448880598712356) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 136905641074869) (lf 1135023667417153620))) (node (node (node (lf 1006706695) (lf 138550008840236) (lf 1006706695) (lf 1006706695)) (node (lf 93694038668630720082395158) (lf 1130531062167699512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 9076861061328427384936) (lf 1810587) (lf 1810587)) (lf 3227913)) (node (node (lf 46732801187861) (lf 14362001472) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 6493920521460625080328) (lf 8389107741) (lf 8389107741)) (lf 15638241477) (lf 3211601)) (node (node (lf 3154436103) (lf 1071941932593037320) (lf 3154436103) (lf 3154436103)) (node (lf 57729259986953) (lf 738668410120208398) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590573) (lf 918828892922937388)) (node (node (lf 26941189316623) (lf 1130512368188047382) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 6789194543922755797030) (lf 5839167571) (lf 5839167571)) (lf 136905775440087) (lf 963864884028997660))) (node (node (node (lf 13355901063) (lf 11677728814) (lf 13355901063) (lf 13355901063)) (node (lf 9076626847213796245654) (lf 1130534361507938372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 3326231)) (node (node (lf 10256777044238822162438) (lf 1135017065582428232) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 581699) (lf 6789194527430081380360) (lf 581699) (lf 581699)) (lf 7449927719) (lf 3375457)) (node (node (lf 7046832167) (lf 1130512367516958732) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 6493992586751244533782) (lf 128106595131529) (lf 128106595131529)) (lf 16040927409) (lf 109962102112320)) (node (node (lf 8781442908838841073806) (lf 90170356072484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726246480931749908) (lf 9076861025044543668262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 66528440164409) (lf 112156629106716)))) (node (node (node (node (lf 1106053) (lf 7527055302971760164908) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 1130534359494672422) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1044931877553242160) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 13758472325) (lf 12080382004) (lf 13758472325) (lf 13758472325)) (node (lf 1007659) (lf 129752774836304) (lf 1007659) (lf 1007659)) (lf 942181) (lf 3309875)) (node (node (lf 1269907) (lf 16643981408) (lf 1269907) (lf 1269907)) (node (lf 8412670172896167502018) (lf 891787498379329544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712016101) (lf 3482023)) (node (node (lf 11745452171) (lf 1130511268139532302) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 8560081973902582349860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 112434676557187077582389332) (lf 1117002666804314179))) (node (node (node (lf 4630683653) (lf 7527172396562072010796) (lf 4630683653) (lf 4630683653)) (node (lf 6936804533563976614036) (lf 1130533260654116912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438565960) (lf 8560181070686570725444) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3187075)) (node (node (lf 1450127) (lf 13422362688) (lf 1450127) (lf 1450127)) (node (lf 2056347) (lf 1099005862830047336) (lf 2056347) (lf 2056347)) (lf 1876069) (lf 3293509)) (node (node (lf 1351717) (lf 882790748243132424) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 6494001588452941152268) (lf 14430036103) (lf 14430036103)) (lf 13429788191944845590604) (lf 3383707)) (node (node (lf 130304007577765) (lf 137998642118676) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 891802891542118436) (lf 16040648847) (lf 16040648847)) (lf 9298276040563618513108) (lf 14362001475))) (node (node (node (lf 1543626759) (lf 900815587818078254) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669491) (lf 1130537659237564472) (lf 135802102669491) (lf 135802102669491)) (lf 1826971) (lf 3178765)) (node (node (lf 14295408787) (lf 16912449600) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 6789140484234552836104) (lf 1564735) (lf 1564735)) (lf 15906676901) (lf 3539285)) (node (node (lf 127005875298439) (lf 1107970729612066824) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745221) (lf 78071231807502) (lf 57730333745221) (lf 57730333745221)) (lf 201218077835366) (lf 11543273516)) (node (node (lf 91276186993368266130636814) (lf 1130531059885998102) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 792724799788285990) (lf 16309215443) (lf 16309215443)) (lf 1117028513516142806) (lf 11677319196))) (node (node (node (lf 1122439) (lf 819754094670823476) (lf 1122439) (lf 1122439)) (node (lf 3825655861) (lf 1130538759554515012) (lf 3825655861) (lf 3825655861)) (lf 14832804045) (lf 3473693)) (node (node (lf 14429905047) (lf 138551887888456) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 792708307113869320) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 3195235)) (node (node (lf 3825606693) (lf 137998105247756) (lf 3825606693) (lf 3825606693)) (node (lf 1044945627757707400) (lf 738672808166719510) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15973843120) (lf 116561319460928)) (node (node (lf 3288719405) (lf 792724804284579878) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364932) (lf 828759094365454384) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528306077785) (lf 14362001436)))) (node (node (node (node (lf 1138823) (lf 7527082324569524437036) (lf 1138823) (lf 1138823)) (node (lf 64325255864341) (lf 1130504673351368752) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108003719927611542) (lf 882806687940509752) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566573)) (node (node (lf 25840603750411) (lf 12214337590) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548459) (lf 138005219033168) (lf 1548459) (lf 1548459)) (lf 106994141370981130044981282) (lf 3277113)) (node (node (lf 10478164998020038606860) (lf 1130480481410842632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172895966150788) (lf 1044909887320686600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117020816129425608) (lf 3309941)) (node (node (lf 26941055082509) (lf 1130531059349127182) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 9076590807967389319204) (lf 130306960629957) (lf 130306960629957)) (lf 136905641320629) (lf 112161125564492))) (node (node (node (lf 10000375941) (lf 918828888426643500) (lf 10000375941) (lf 10000375941)) (node (lf 9002857884217955877012) (lf 1130537658700693552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 9076861041537218084932) (lf 761931) (lf 761931)) (lf 3260675)) (node (node (lf 1450121) (lf 13690830912) (lf 1450121) (lf 1450121)) (node (lf 4362575917) (lf 1130534364192292972) (lf 4362575917) (lf 4362575917)) (lf 7047258149) (lf 3227975)) (node (node (lf 125905692565637) (lf 85221278613512) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 6051198666989325418510) (lf 48933166964805) (lf 48933166964805)) (lf 15906726061) (lf 10939531292)) (node (node (lf 6936768500368374268044) (lf 1098963531162615828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130856783528078) (lf 1044925280483409956) (lf 130856783528078) (lf 130856783528078)) (lf 2023543) (lf 1597536))) (node (node (node (lf 4765048839) (lf 1135002771931004974) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 107762542051396) (lf 135802102669479) (lf 135802102669479)) (lf 2056395) (lf 3244303)) (node (node (lf 14295670933) (lf 9298077857433082495048) (lf 14295670933) (lf 14295670933)) (node (lf 4228309039) (lf 8707601867903835865096) (lf 4228309039) (lf 4228309039)) (lf 9003074085041038983332) (lf 3211609)) (node (node (lf 1035927981061849222) (lf 738675560435449868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 6493992585651732906004) (lf 48933703852041) (lf 48933703852041)) (lf 1958123) (lf 11678277678)) (node (node (lf 105015240155303) (lf 747687708499165220) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972369429) (lf 828753596807315494) (lf 48933972369429) (lf 48933972369429)) (lf 2039929) (lf 116553870213148))) (node (node (node (lf 1646729) (lf 954862082686713908) (lf 1646729) (lf 1646729)) (node (lf 4362543157) (lf 138001997561926) (lf 4362543157) (lf 4362543157)) (lf 6510338135) (lf 3440927)) (node (node (lf 10134659209) (lf 13690994764) (lf 10134659209) (lf 10134659209)) (node (lf 46734143692805) (lf 9002803816279254106120) (lf 46734143692805) (lf 46734143692805)) (lf 16577847527) (lf 3228009)) (node (node (lf 7046897701) (lf 1130533258238197772) (lf 7046897701) (lf 7046897701)) (node (lf 1679563) (lf 6789149506826970382372) (lf 1679563) (lf 1679563)) (lf 7986913395) (lf 13087014976)) (node (node (lf 11879702701) (lf 882796796832153638) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 7305793455477668479024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121032761) (lf 11543085086))))) (node (node (node (node (node (lf 90117) (lf 1117002666804314142) (lf 90117) (lf 90117)) (node (lf 92487031301390908245950482) (lf 91269867700262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 891809488611885104) (lf 48934106488855) (lf 48934106488855)) (lf 136905641238713)) (node (node (lf 24740957888523) (lf 9150485879449511854132) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416639157) (lf 1130534361642156102) (lf 12416639157) (lf 12416639157)) (lf 6510338137) (lf 3326247)) (node (node (lf 1220745) (lf 14227865684) (lf 1220745) (lf 1220745)) (node (lf 97926681115943859833552900) (lf 828737104132898824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959) (lf 3309933)) (node (node (lf 7046897673) (lf 698139315632504846) (lf 7046897673) (lf 7046897673)) (node (lf 1679437) (lf 8560036937906308562980) (lf 1679437) (lf 1679437)) (lf 16577880243) (lf 918844280247222307))) (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593222676) (lf 96767425773616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426882133) (lf 8560181064089500958776) (lf 66526426882133) (lf 66526426882133)) (lf 1139548160517701820)) (node (node (lf 1171591) (lf 136351656640566) (lf 1171591) (lf 1171591)) (node (lf 1564827) (lf 134150821412952) (lf 1564827) (lf 1564827)) (lf 1876131) (lf 3408193)) (node (node (lf 319523) (lf 738675560167014408) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 6125057699778824273932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943819) (lf 3309943)) (node (node (lf 90673421238059478307651620) (lf 698140415546802196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 8560118002699601379364) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104933028021) (lf 963886874261880867))) (node (node (node (lf 13221798021) (lf 117659287601196) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508519) (lf 138001057972280) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 130849266401360) (lf 1810643) (lf 1810643)) (lf 3449251)) (node (node (lf 1220629) (lf 117654187327552) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 6051162634893771505672) (lf 8389107765) (lf 8389107765)) (lf 6778560549) (lf 3162443)) (node (node (lf 8412526040113556504708) (lf 1130531058946473992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 7231862345302922264590) (lf 44535120453641) (lf 44535120453641)) (lf 16980484269) (lf 112161125400606)) (node (node (lf 8707709976289488437388) (lf 792718756635082774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 184723389907016) (lf 1044925280483475492) (lf 184723389907016) (lf 184723389907016)) (lf 13798700558169410289718) (lf 16912449603))) (node (node (node (lf 11208351879) (lf 7822338317239982850094) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 1130531062973005892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389402717) (lf 3162391)) (node (node (lf 47830836371463) (lf 963880277863219272) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543153) (lf 747672310840082440) (lf 4362543153) (lf 4362543153)) (lf 7047274535) (lf 3391835)) (node (node (lf 7046750245) (lf 828747552983023628) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147973) (lf 6789194534027151147028) (lf 128106595147973) (lf 128106595147973)) (lf 16040911023) (lf 100066497396790)) (node (node (lf 131403384938639) (lf 882795697320525860) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 91265371340838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147481) (lf 918844280247222300)))) (node (node (node (node (lf 286739) (lf 16643981342) (lf 286739) (lf 286739)) (node (lf 12282388627) (lf 1062940781927301158) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 96762929479728) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1121531563521933496)) (node (node (lf 11610988683) (lf 9150539922645040398388) (lf 11610988683) (lf 11610988683)) (node (lf 516139) (lf 16845045840) (lf 516139) (lf 516139)) (lf 12986944728738600517712) (lf 3359023)) (node (node (lf 101165137297544) (lf 9298276023513268551766) (lf 101165137297544) (lf 101165137297544)) (node (lf 117111478853765) (lf 882780299124572168) (lf 117111478853765) (lf 117111478853765)) (lf 16712016103) (lf 3285391)) (node (node (lf 11745468587) (lf 792718756098211854) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 7305703376888051138596) (lf 44535388872717) (lf 44535388872717)) (lf 68727329415253) (lf 963880277192015907))) (node (node (node (lf 4630585349) (lf 94564442964012) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025317) (lf 1044931880975925296) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 9076861034940148318264) (lf 53332287332425) (lf 53332287332425)) (lf 8120967233)) (node (node (lf 11879440525) (lf 963880277192015936) (lf 11879440525) (lf 11879440525)) (node (lf 2056371) (lf 1130533264412213352) (lf 2056371) (lf 2056371)) (lf 1990891) (lf 3195205)) (node (node (lf 1368227) (lf 1130500272620437512) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 738667310071709708) (lf 13490512007) (lf 13490512007)) (lf 68726792478797) (lf 3219847)) (node (node (lf 130303739125925) (lf 882790749048438804) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 882795692287361060) (lf 13624729743) (lf 13624729743)) (lf 139104664461525) (lf 14227767363))) (node (node (node (lf 1543577607) (lf 98967723868206) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855654) (lf 1062950677531951160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 9076870070726705397868) (lf 1827027) (lf 1827027)) (lf 3260681)) (node (node (lf 10182981046450943836164) (lf 138546787385408) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058221) (lf 6493929528659879837704) (lf 12685058221) (lf 12685058221)) (lf 15638241445) (lf 3244369)) (node (node (lf 88859811120685952352403462) (lf 1130534357481406472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 8560027918612425900046) (lf 48933703852101) (lf 48933703852101)) (lf 139104127393965) (lf 918841537910636588)) (node (node (lf 61026184060967) (lf 137998776270870) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 7231916401692590342182) (lf 14430150867) (lf 14430150867)) (lf 136905775440055) (lf 94564442800156))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 1098986071620747332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 3375389)) (node (node (lf 12282159251) (lf 13422559304) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 7231916385199915925512) (lf 614467) (lf 614467)) (lf 7986798663) (lf 3408225)) (node (node (lf 3825524745) (lf 85221547048972) (lf 3825524745) (lf 3825524745)) (node (lf 127556839325892) (lf 6789140491931134230550) (lf 127556839325892) (lf 127556839325892)) (lf 15906709681) (lf 109964249595968)) (node (node (lf 8781505959783715651726) (lf 1044925283906158628) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 7231952435987167510576) (lf 117112149942421) (lf 117112149942421)) (lf 8121131113) (lf 13690830876)))) (node (node (node (node (lf 1204357) (lf 783720899605282860) (lf 1204357) (lf 1204357)) (node (lf 29140480991253) (lf 1098969578946330662) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 9076861030542101807152) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072827)) (node (node (lf 13758734477) (lf 136351522422836) (lf 13758734477) (lf 13758734477)) (node (lf 94905178124558540946620442) (lf 138004547862608) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 942183) (lf 3424565)) (node (node (lf 1269899) (lf 16912449632) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 891787498916200456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241481) (lf 3178869)) (node (node (lf 15772016811) (lf 137998239399950) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 8707655926492527198244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 112434528969722038816768052) (lf 13422362691))) (node (node (node (lf 10000343173) (lf 900814489917128748) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759972) (lf 1071953478740197424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495457864) (lf 107758045757508) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3195139)) (node (node (lf 1155209) (lf 954875276826345536) (lf 1155209) (lf 1155209)) (node (lf 9224227824150015983770) (lf 1130537662458789992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7315726437) (lf 3342661)) (node (node (lf 3557138469) (lf 1130511267736879112) (lf 3557138469) (lf 3557138469)) (node (lf 8486466154191170060422) (lf 747674509326467084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13429720636300764741676) (lf 3244417)) (node (node (lf 103915460010125) (lf 1044920335634071572) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528134) (lf 891802892078989348) (lf 130856783528134) (lf 130856783528134)) (lf 9298276040563618513076) (lf 14362894422))) (node (node (node (lf 4764852231) (lf 954858784151830574) (lf 4764852231) (lf 4764852231)) (node (lf 105015777091751) (lf 1130538758749208632) (lf 105015777091751) (lf 105015777091751)) (lf 1728715) (lf 3195149)) (node (node (lf 117110136283283) (lf 7822338331533634011208) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592311) (lf 738665111048454152) (lf 4362592311) (lf 4362592311)) (lf 16443547845) (lf 3408215)) (node (node (lf 819750800901554310) (lf 1130481581190922252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 9076861011850404134926) (lf 48933166948361) (lf 48933166948361)) (lf 1648378493627318318) (lf 95668450885678)) (node (node (lf 91277957943850287122169894) (lf 1062934734277804054) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 8560081975002093977638) (lf 14430134419) (lf 14430134419)) (lf 1117028513516142774) (lf 98962489376796))) (node (node (node (lf 13490004103) (lf 100067638165556) (lf 13490004103) (lf 13490004103)) (node (lf 66524279136309) (lf 108862053679174) (lf 66524279136309) (lf 66524279136309)) (lf 16980353237) (lf 3522845)) (node (node (lf 118209782145171) (lf 9298113888429124780108) (lf 118209782145171) (lf 118209782145171)) (node (lf 1728707) (lf 8560081958509419560968) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 3309923)) (node (node (lf 3288637449) (lf 1044920335097200652) (lf 3288637449) (lf 3288637449)) (node (lf 127556839325832) (lf 8560027923010472411158) (lf 127556839325832) (lf 127556839325832)) (lf 15973810352) (lf 117660831105088)) (node (node (lf 35737416622125) (lf 1130500274633703462) (lf 35737416622125) (lf 35737416622125)) (node (lf 990909030104334484) (lf 8560118009296671146032) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528306077753) (lf 786460)))) (node (node (node (node (lf 1335431) (lf 7896017206044386557996) (lf 1335431) (lf 1335431)) (node (lf 64324987297813) (lf 882802294390292528) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 8560172056890246201400) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852565098911132447113276)) (node (node (lf 1215988393071165446) (lf 7896107283534492270646) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1548443) (lf 127553751547992) (lf 1548443) (lf 1548443)) (lf 1892581) (lf 3359035)) (node (node (lf 85837127663780156267462668) (lf 698136016694919176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 8707908112678497615880) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3162487)) (node (node (lf 59926672416805) (lf 1062934733740933134) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 7231952429390097743908) (lf 121509793800333) (lf 121509793800333)) (lf 139104664576213) (lf 112163273048140))) (node (node (node (lf 11074117765) (lf 112161729380396) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424645268) (lf 1107982275759226928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007709) (lf 108857557385286) (lf 1007709) (lf 1007709)) (lf 3285391)) (node (node (lf 96766553849992) (lf 963886874261880896) (lf 96766553849992) (lf 96766553849992)) (node (lf 4362575901) (lf 1130537662727225452) (lf 4362575901) (lf 4362575901)) (lf 7852630117) (lf 3260743)) (node (node (lf 810742502000967812) (lf 137997836746760) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259987013) (lf 6051207674188580175886) (lf 57729259987013) (lf 57729259987013)) (lf 16980484325) (lf 1335324)) (node (node (lf 8707709976289488486564) (lf 1130537656821645332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130856783495310) (lf 1062939679261327396) (lf 130856783495310) (lf 130856783495310)) (lf 13798705064518622167126) (lf 16644333688))) (node (node (node (lf 9597689991) (lf 11677466670) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669463) (lf 138001863278660) (lf 135802102669463) (lf 135802102669463)) (lf 1663131) (lf 3260687)) (node (node (lf 954862087049461892) (lf 112163608428616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309023) (lf 6494001586253917896712) (lf 4228309023) (lf 4228309023)) (lf 1892455) (lf 3227993)) (node (node (lf 8486322024707295297670) (lf 747682759690207244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 6789140490831622602772) (lf 57729796874249) (lf 57729796874249)) (lf 16040943791) (lf 819754099167117364)) (node (node (lf 97318524477583) (lf 747687706351681572) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610181) (lf 8560118003799113007142) (lf 64327403610181) (lf 64327403610181)) (lf 8121147509) (lf 117653516058652))) (node (node (node (lf 1006739467) (lf 963869282075672628) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023605) (lf 1044943975603830854) (lf 66524816023605) (lf 66524816023605)) (lf 6510338079) (lf 3473695)) (node (node (lf 12416376981) (lf 136353133035596) (lf 12416376981) (lf 12416376981)) (node (lf 97926681115943860034904130) (lf 9076590792574226530312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040911047) (lf 3260777)) (node (node (lf 7046733833) (lf 1098963530625744908) (lf 7046733833) (lf 7046733833)) (node (lf 15772262603) (lf 7231871364596804927524) (lf 15772262603) (lf 15772262603)) (lf 7852679219) (lf 136352529055808)) (node (node (lf 11879702701) (lf 1130511269750145062) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653250196) (lf 882802289357127728) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8120901689) (lf 11677319198))))) (node (node (node (node (node (lf 155653) (lf 13690830878) (lf 155653) (lf 155653)) (node (lf 12282405043) (lf 137999850078246) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 891809489148756016) (lf 65426915254295) (lf 65426915254295)) (lf 136905708437736)) (node (node (lf 24740957888517) (lf 109963242962996) (lf 24740957888517) (lf 24740957888517)) (node (lf 136901614297269) (lf 1130537660177088582) (lf 136901614297269) (lf 136901614297269)) (lf 6510338129) (lf 3522857)) (node (node (lf 1515669) (lf 136353669906516) (lf 1515669) (lf 1515669)) (node (lf 117111747322053) (lf 8560117987306438590472) (lf 117111747322053) (lf 117111747322053)) (lf 9076870068535266164902) (lf 3162479)) (node (node (lf 10920940896786177097736) (lf 738668406630473742) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535388921925) (lf 9076545771971115532324) (lf 44535388921925) (lf 44535388921925)) (lf 9224480056519836713138) (lf 918844286085726280))) (node (node (node (lf 872488965) (lf 900814488306450476) (lf 872488965) (lf 872488965)) (node (lf 101716973740197) (lf 138000521101360) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 101160975990840) (lf 53332287348809) (lf 53332287348809)) (lf 8389599329)) (node (node (lf 1433743) (lf 138550679928886) (lf 1433743) (lf 1433743)) (node (lf 2056383) (lf 138005084799064) (lf 2056383) (lf 2056383)) (lf 1925351) (lf 3473729)) (node (node (lf 352291) (lf 747682759421771784) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 6493992581253686394892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040943787) (lf 3342711)) (node (node (lf 90673421238059478307651596) (lf 747682760227078164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 8707691955289546227748) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 136905641205973) (lf 1117009263874179107))) (node (node (node (lf 7231862348606289805445) (lf 11543511084) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424767508503) (lf 138001058037816) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1108015258624950352) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 46731190509587) (lf 1117010363385823296) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 6493884492663606050824) (lf 4094009373) (lf 4094009373)) (lf 15906709733) (lf 3457357)) (node (node (lf 1368103) (lf 1062934733338279944) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 7305649321597894688782) (lf 57730333745223) (lf 57730333745223)) (lf 15906480301) (lf 1335326)) (node (node (lf 1433647) (lf 882790749182656534) (lf 1433647) (lf 1433647)) (node (lf 184724396580936) (lf 9076843009546522525732) (lf 184724396580936) (lf 184724396580936)) (lf 136905775538391) (lf 6442696732))) (node (node (node (lf 13355835527) (lf 112161863598126) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 1062957274601717828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321693) (lf 3211543)) (node (node (lf 47832447049751) (lf 9150548940839411433544) (lf 47832447049751) (lf 47832447049751)) (node (lf 11806208975238779568176) (lf 8560036922513145774088) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986864231) (lf 3539291)) (node (node (lf 3825606695) (lf 882790748511567884) (lf 3825606695) (lf 3825606695)) (node (lf 110514274869385) (lf 9076861015148939018260) (lf 110514274869385) (lf 110514274869385)) (lf 16040960233) (lf 900819991971561526)) (node (node (lf 7010555477762724118670) (lf 90170356006948) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762089264516544363790356) (lf 1044926379995103270) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528440295513) (lf 13422362652)))) (node (node (node (node (lf 548883) (lf 16912449566) (lf 548883) (lf 548883)) (node (lf 16308953267) (lf 1130533259983028262) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 1044931877553176624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905708339384)) (node (node (lf 13758472331) (lf 116560312827956) (lf 13758472331) (lf 13758472331)) (node (lf 1007679) (lf 127553751547984) (lf 1007679) (lf 1007679)) (lf 843877) (lf 3408175)) (node (node (lf 237595) (lf 136353804124246) (lf 237595) (lf 237595)) (node (lf 125908377247941) (lf 882780299661443080) (lf 125908377247941) (lf 125908377247941)) (lf 15638257865) (lf 3309935)) (node (node (lf 11611234443) (lf 1130504671069667342) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 792723699739787300) (lf 59928820162573) (lf 59928820162573)) (lf 66528305913909) (lf 963880284506996808))) (node (node (node (lf 1409392645) (lf 1135001672419377196) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025301) (lf 1130531061630828592) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 891820483728162884) (lf 66526963769429) (lf 66526963769429)) (lf 211114555015264)) (node (node (lf 1171593) (lf 109957605818432) (lf 1171593) (lf 1171593)) (node (lf 1400987) (lf 1071984265065775208) (lf 1400987) (lf 1400987)) (lf 1925283) (lf 3227973)) (node (node (lf 1400995) (lf 828747552714588168) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 738667310608580620) (lf 118210990497927) (lf 118210990497927)) (lf 68726792478765) (lf 3416479)) (node (node (lf 103915728511141) (lf 137998642053140) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845511) (lf 882795692824231972) (lf 16040845511) (lf 16040845511)) (lf 139104664461493) (lf 1117010368419266646))) (node (node (node (lf 2617319431) (lf 819750793988456494) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855638) (lf 1130533261190987832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 9076897092324469669996) (lf 1827019) (lf 1827019)) (lf 3293449)) (node (node (lf 10182981059645083369476) (lf 786496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091061) (lf 6125057697579801018376) (lf 16980091061) (lf 16980091061)) (lf 16443613413) (lf 3391829)) (node (node (lf 100617059360903) (lf 1098963530357309448) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 9002749776382260445198) (lf 57729796874309) (lf 57729796874309)) (lf 9298226494919463764140) (lf 94568939520044)) (node (node (lf 61026184060943) (lf 85222218203158) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 7305703377987562766374) (lf 16309199059) (lf 16309199059)) (lf 136905775308983) (lf 11543085084))) (node (node (node (lf 1122313) (lf 138550143057966) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 1130537660042870852) (lf 1515577) (lf 1515577)) (lf 6241755165) (lf 3391773)) (node (node (lf 14429642899) (lf 9298276015816687157320) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 7305703361494888349704) (lf 680003) (lf 680003)) (lf 7986798631) (lf 3473761)) (node (node (lf 7046897703) (lf 137998105182220) (lf 7046897703) (lf 7046897703)) (node (lf 110514207752328) (lf 7231862349700968775702) (lf 110514207752328) (lf 110514207752328)) (lf 15973843176) (lf 112161125400640)) (node (node (lf 8781505959783715618958) (lf 1062939682415673380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 7305739412282139934768) (lf 121510330671253) (lf 121510330671253)) (lf 8121131097) (lf 116554675683356)))) (node (node (node (node (lf 1335429) (lf 95669054717996) (lf 1335429) (lf 1335429)) (node (lf 64324987412517) (lf 1130537658029604902) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 7305793459875714990136) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056435)) (node (node (lf 918828891447050372) (lf 138550545711156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564861) (lf 138004682096720) (lf 1564861) (lf 1564861)) (lf 843811) (lf 3359031)) (node (node (lf 10478020865789331144716) (lf 138555109113976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412634141899923931268) (lf 74772696924168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835899593) (lf 3195253)) (node (node (lf 8633859947400709554314) (lf 85221681332238) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114897932) (lf 8781442902787499622436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104933028083) (lf 13423370312))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759956) (lf 1130534360165761072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449987498056) (lf 1044942872669454404) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3219847)) (node (node (lf 11879424137) (lf 963882476215304256) (lf 11879424137) (lf 11879424137)) (node (lf 1548349) (lf 1108013062084804712) (lf 1548349) (lf 1548349)) (lf 7852597349) (lf 3162439)) (node (node (lf 99517413499013) (lf 891797947497889800) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 792710506137124876) (lf 1646665) (lf 1646665)) (lf 16980484331) (lf 94568939094044)) (node (node (lf 130304812884133) (lf 1130531059751780372) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059348295822) (lf 8560181053094384680996) (lf 122059348295822) (lf 122059348295822)) (lf 9150688575524852891828) (lf 1335392))) (node (node (node (lf 2617434119) (lf 963865983540789294) (lf 2617434119) (lf 2617434119)) (node (lf 135802505339063) (lf 891820488761327684) (lf 135802505339063) (lf 135802505339063)) (lf 2056403) (lf 3162383)) (node (node (lf 12147925125) (lf 7896125307828606435400) (lf 12147925125) (lf 12147925125)) (node (lf 4362592303) (lf 738665111585325064) (lf 4362592303) (lf 4362592303)) (lf 16443547813) (lf 3424599)) (node (node (lf 1035927981531652258) (lf 698139315498287116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 6051207677487115059220) (lf 57729259970569) (lf 57729259970569)) (lf 1648378493627318318) (lf 954858784151855150)) (node (node (lf 91277957943849737030778894) (lf 1098963531296833558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 7231952430489609371686) (lf 16309182611) (lf 16309182611)) (lf 9150697582724241866934) (lf 12080021532))) (node (node (node (lf 1122437) (lf 900818886352961588) (lf 1122437) (lf 1122437)) (node (lf 4362543159) (lf 138001997496390) (lf 4362543159) (lf 4362543159)) (lf 16980353229) (lf 3359007)) (node (node (lf 963870385950048390) (lf 116561923440716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 8707655911099364409352) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3178857)) (node (node (lf 7046832165) (lf 1130531059214909452) (lf 7046832165) (lf 7046832165)) (node (lf 127556839309448) (lf 9076861016248450646038) (lf 127556839309448) (lf 127556839309448)) (lf 15839592624) (lf 6442975267)) (node (node (lf 4362477615) (lf 828753601303609382) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364884) (lf 8707691961886615994416) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528305946681) (lf 16643981340)))) (node (node (node (node (lf 1597575) (lf 810742497369554988) (lf 1597575) (lf 1597575)) (node (lf 93089501971846011145191444) (lf 1130511270421233712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 8707746009480191049784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054703836)) (node (node (lf 1215997189164187654) (lf 9150485880549023481910) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056381) (lf 138004279394392) (lf 2056381) (lf 2056381)) (lf 1925349) (lf 3391803)) (node (node (lf 10551960982613777399830) (lf 1130481580922486792) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504451858498) (lf 9076861008551869251592) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7449976939) (lf 3211639)) (node (node (lf 59926672416781) (lf 1130533258372415502) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 7305739405685070168100) (lf 130305886822541) (lf 130305886822541)) (lf 139104664576181) (lf 13691543628))) (node (node (node (lf 13221601413) (lf 7896161321232462676012) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1130538758212337712) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 1044943972181147718) (lf 778323) (lf 778323)) (lf 3293443)) (node (node (lf 1204243) (lf 116554675683392) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 1108015261108060268) (lf 8389140541) (lf 8389140541)) (lf 7315693637) (lf 3293511)) (node (node (lf 1026919682631049378) (lf 85221278679048) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 6125057700878335901710) (lf 40136939708425) (lf 40136939708425)) (lf 15906676941) (lf 548892)) (node (node (lf 8707655931444491223180) (lf 1107970730417373204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770662473870) (lf 1071946878650286116) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 13798705064518622036022) (lf 16643981379))) (node (node (node (lf 10134560903) (lf 7527172397661583638574) (lf 10134560903) (lf 10134560903)) (node (lf 100617327796375) (lf 107762542116932) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956932425629850) (lf 3178773)) (node (node (lf 1237015) (lf 7896161336625625464904) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 6789149491433807593480) (lf 4228243487) (lf 4228243487)) (lf 7449944167) (lf 3277145)) (node (node (lf 3288653861) (lf 1130494775330652172) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745161) (lf 7305649324896429572116) (lf 57730333745161) (lf 57730333745161)) (lf 1958119) (lf 98966985769012)) (node (node (lf 131403519221927) (lf 792723704772952100) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972254741) (lf 8707691956389057855526) (lf 48933972254741) (lf 48933972254741)) (lf 66528440393833) (lf 6442975260))) (node (node (node (lf 5033271307) (lf 98962489475124) (lf 5033271307) (lf 5033271307)) (node (lf 8120639541) (lf 1130531063107223622) (lf 8120639541) (lf 8120639541)) (lf 6376054815) (lf 3522847)) (node (node (lf 1237129) (lf 138552156323916) (lf 1237129) (lf 1237129)) (node (lf 97926090784102505085681668) (lf 7231952413996934955016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911015) (lf 3309929)) (node (node (lf 3825606665) (lf 1130537656284774412) (lf 3825606665) (lf 3825606665)) (node (lf 13758980235) (lf 7305658340891777351716) (lf 13758980235) (lf 13758980235)) (lf 16577896691) (lf 1335360)) (node (node (lf 1450159) (lf 1130512369261789222) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 882802289893998640) (lf 1761367) (lf 1761367)) (lf 66527500640313) (lf 117653516058654))))) (node (node (node (node (node (lf 286725) (lf 963886874261880862) (lf 286725) (lf 286725)) (node (lf 12148170899) (lf 1044926383417786406) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 9002902917461288992816) (lf 65426780905495) (lf 65426780905495)) (lf 1121531563521933496)) (node (node (lf 42334217805837) (lf 918833286473154612) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 1130538759688732742) (lf 16711622839) (lf 16711622839)) (lf 53332555800657) (lf 3391789)) (node (node (lf 12416360585) (lf 138552693194836) (lf 12416360585) (lf 12416360585)) (node (lf 125907840344261) (lf 8707691939896383438856) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3211631)) (node (node (lf 3154485291) (lf 738668412469018638) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 6789194542823244169252) (lf 44535388921869) (lf 44535388921869)) (lf 2007157) (lf 918844288233209928))) (node (node (node (lf 1409359877) (lf 954857684640202796) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447589) (lf 96767425839152) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 1044936275599753272) (lf 66526963769431) (lf 66526963769431)) (lf 8389599297)) (node (node (lf 9597722761) (lf 918844280247222336) (lf 9597722761) (lf 9597722761)) (node (lf 1466539) (lf 138005219033176) (lf 1466539) (lf 1466539)) (lf 1990887) (lf 3547567)) (node (node (lf 417827) (lf 1130494775062216712) (lf 417827) (lf 417827)) (node (lf 14430052551) (lf 6789140486433576091660) (lf 14430052551) (lf 14430052551)) (lf 9224444023324234301610) (lf 3449251)) (node (node (lf 90673421238057828838834188) (lf 792718756500865044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 9076626836764408348708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641205941) (lf 1117009266760155220))) (node (node (node (lf 1105927) (lf 136350985551916) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 1044936279022436408) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1108015258624950360) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 46731190509573) (lf 1135024762163740736) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389107757) (lf 630578719991365640) (lf 8389107757) (lf 8389107757)) (lf 16443580645) (lf 3178833)) (node (node (lf 3691372583) (lf 1130533257969762312) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964745) (lf 738668409583337486) (lf 48933166964745) (lf 48933166964745)) (lf 139104127590605) (lf 94568939257900)) (node (node (lf 26941189349415) (lf 1130511268676403222) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 9076861023945032040484) (lf 1728595) (lf 1728595)) (lf 136905775538359) (lf 245788))) (node (node (node (lf 11208417415) (lf 116559910174766) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 1130533261996294212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820749) (lf 3277079)) (node (node (lf 10256777031044682629126) (lf 1117002666804510792) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 565315) (lf 8707610875103090622472) (lf 565315) (lf 565315)) (lf 7449927751) (lf 3318163)) (node (node (lf 3288653833) (lf 1130511268005314572) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147913) (lf 6125057705276382412822) (lf 128106595147913) (lf 128106595147913)) (lf 16040960177) (lf 12214362166)) (node (node (lf 8781505959783715651750) (lf 137999715794980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 8707908129171172032550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440295481) (lf 954875276826345500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720897457799212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308920467) (lf 1071947981182058534) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1098975073886928944) (lf 135804116164807) (lf 135804116164807)) (lf 136905574121656)) (node (node (lf 11610988677) (lf 117659824472116) (lf 11610988677) (lf 11610988677)) (node (lf 1007667) (lf 138004279394384) (lf 1007667) (lf 1007667)) (lf 876645) (lf 3457327)) (node (node (lf 253979) (lf 138552827412566) (lf 253979) (lf 253979)) (node (lf 117111747289221) (lf 8560172030501967134728) (lf 117111747289221) (lf 117111747289221)) (lf 136904835915977) (lf 3342703)) (node (node (lf 15772000427) (lf 882790748645785614) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 792723700276658212) (lf 59928551661581) (lf 59928551661581)) (lf 68727329169461) (lf 1117002669690388552))) (node (node (node (lf 4630618117) (lf 11543248940) (lf 4630618117) (lf 4630618117)) (node (lf 134702322458773) (lf 1062946279485440048) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769417) (lf 891820484265033796) (lf 66526963769417) (lf 66526963769417)) (lf 3162371)) (node (node (lf 11879440521) (lf 1117002666804314176) (lf 11879440521) (lf 11879440521)) (node (lf 2056363) (lf 1130534363923857512) (lf 2056363) (lf 2056363)) (lf 8929278100447367282850) (lf 3260741)) (node (node (lf 1466531) (lf 1130504670667014152) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 8560027917512914272268) (lf 15503909063) (lf 15503909063)) (lf 68726792233005) (lf 3539325)) (node (node (lf 97318390243469) (lf 85222083985428) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966907023) (lf 8560172045895129923620) (lf 14966907023) (lf 14966907023)) (lf 139104664330421) (lf 14362001443))) (node (node (node (lf 4764803079) (lf 100067235512366) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 1130534360702631992) (lf 101717107957927) (lf 101717107957927)) (lf 2056415) (lf 3326217)) (node (node (lf 12147925139) (lf 16643981376) (lf 12147925139) (lf 12147925139)) (node (lf 16980091053) (lf 6493992579054663139336) (lf 16980091053) (lf 16980091053)) (lf 15906676933) (lf 3424597)) (node (node (lf 127005875364007) (lf 1130537656016338952) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9076536752677232869390) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 11544059948)) (node (node (lf 61026049777679) (lf 1044920335768289302) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 792724799251415078) (lf 14295916691) (lf 14295916691)) (lf 135805995245751) (lf 95661806960668))) (node (node (node (lf 1188989884648439812) (lf 7822239241346715402292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 35737953558581) (lf 1107993270875504708) (lf 35737953558581) (lf 35737953558581)) (lf 8389369885) (lf 3440925)) (node (node (lf 14429642887) (lf 136352864600136) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 792708306576998408) (lf 1614019) (lf 1614019)) (lf 6912794663) (lf 3162467)) (node (node (lf 7046750217) (lf 85221547114508) (lf 7046750217) (lf 7046750217)) (node (lf 1044945627757707400) (lf 738672807629848598) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 130857723297968) (lf 116559171977280)) (node (node (lf 1450033) (lf 1107975678689460260) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 828759093828583472) (lf 134704470204565) (lf 134704470204565)) (lf 8121131065) (lf 14227767324)))) (node (node (node (node (lf 1597573) (lf 810742495222071340) (lf 1597573) (lf 1597573)) (node (lf 31339638464533) (lf 828759098861748272) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 882806687403638840) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056427)) (node (node (lf 1171471) (lf 100062001102902) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 138005084799056) (lf 1548467) (lf 1548467)) (lf 942187) (lf 3424567)) (node (node (lf 10478164998020038606868) (lf 698134917183275016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670170696942895236) (lf 1044909887320621064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712016073) (lf 3277173)) (node (node (lf 1417261) (lf 1044920335231418382) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9002803831672416895012) (lf 130305886871749) (lf 130305886871749)) (lf 136905641320661) (lf 954875276826345507))) (node (node (node (lf 13221568645) (lf 7822338316140471222316) (lf 13221568645) (lf 13221568645)) (node (lf 9002839869819446395028) (lf 1098975076504469552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449987481672) (lf 1044942872669519940) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3227907)) (node (node (lf 1450125) (lf 112156629106752) (lf 1450125) (lf 1450125)) (node (lf 4362575925) (lf 1130538761970434152) (lf 4362575925) (lf 4362575925)) (lf 7047258181) (lf 3211591)) (node (node (lf 125906229502117) (lf 1130512367248523272) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 9076861010750892507148) (lf 44535120453701) (lf 44535120453701)) (lf 15906726093) (lf 10939269148)) (node (node (lf 130303739076749) (lf 1130533258775068692) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855441318030) (lf 90165859713060) (lf 130855441318030) (lf 130855441318030)) (lf 9298262528114529304756) (lf 786499))) (node (node (node (lf 4764917767) (lf 95663954591790) (lf 4764917767) (lf 4764917767)) (node (lf 101717107859607) (lf 1130512371275055172) (lf 101717107859607) (lf 101717107859607)) (lf 1728667) (lf 3211535)) (node (node (lf 14295408773) (lf 918844281589432392) (lf 14295408773) (lf 14295408773)) (node (lf 4362592287) (lf 8560027915313891016712) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 3178841)) (node (node (lf 1035923583015338118) (lf 1130484879725854732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 6125057704176870785044) (lf 57730333810761) (lf 57730333810761)) (lf 201218077802542) (lf 954870335063883822)) (node (node (lf 97318524510375) (lf 1107970730551590934) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 828753596270444582) (lf 1744981) (lf 1744981)) (lf 1112522164304265398) (lf 12214255644))) (node (node (node (lf 13490004101) (lf 918833285130879028) (lf 13490004101) (lf 13490004101)) (node (lf 66524816023607) (lf 108862053744710) (lf 66524816023607) (lf 66524816023607)) (lf 138553297895628) (lf 3408159)) (node (node (lf 1237141) (lf 117661435084876) (lf 1237141) (lf 1237141)) (node (lf 46734412161093) (lf 8781442887394336833544) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 3211625)) (node (node (lf 3825508361) (lf 1062934733606715404) (lf 3825508361) (lf 3825508361)) (node (lf 12175328511995280900106) (lf 6494001601647080685604) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1990771) (lf 10939531328)) (node (node (lf 4362477613) (lf 1130504672680280102) (lf 4362477613) (lf 4362477613)) (node (lf 1098995421161226388) (lf 9002839867066505691184) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121032793) (lf 16912449564)))) (node (node (node (node (lf 1335435) (lf 9297969755648862617644) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337380) (lf 891809493645049904) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 891813886658396216) (lf 53332287348821) (lf 53332287348821)) (lf 1139548161054703804)) (node (node (lf 11745222795) (lf 112162400469046) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 129752774836312) (lf 1564851) (lf 1564851)) (lf 1990885) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 698139315229851656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027664485213765386246) (lf 6051171644292049518604) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7449960523) (lf 3252619)) (node (node (lf 59926403915789) (lf 1098963530759962638) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 828752496758816804) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104933028069) (lf 13690830915))) (node (node (node (lf 11074183301) (lf 954857685445673004) (lf 11074183301) (lf 11074183301)) (node (lf 34638441930775) (lf 1130511270958104632) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825608356753915930) (lf 9076861042636729712710) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3318163)) (node (node (lf 1543675923) (lf 1117009263874179136) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 1130538762238869612) (lf 4094074925) (lf 4094074925)) (lf 7852564549) (lf 3342663)) (node (node (lf 1026915284114751620) (lf 137997836812296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 6493992582353198022670) (lf 48933703852103) (lf 48933703852103)) (lf 15906676909) (lf 100066497314846)) (node (node (lf 8707709976289488486540) (lf 738675561106538518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1098968476817162276) (lf 53331750395977) (lf 53331750395977)) (lf 113038991888536552793096246) (lf 16644595832))) (node (node (node (lf 11208302727) (lf 7822320302841473335342) (lf 11208302727) (lf 11208302727)) (node (lf 135802505322663) (lf 138001863344196) (lf 135802505322663) (lf 135802505322663)) (lf 6510321749) (lf 3195157)) (node (node (lf 30238650327059) (lf 9150539933640156676168) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292335) (lf 7231871349203642138632) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 3342681)) (node (node (lf 3825524773) (lf 792718755963994124) (lf 3825524773) (lf 3825524773)) (node (lf 99135754491495030974873608) (lf 738671708118220820) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16040911023) (lf 12080930868)) (node (node (lf 131403384971431) (lf 1130500274499485732) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 882796792335859750) (lf 64327403610133) (lf 64327403610133)) (lf 66528440393817) (lf 138546787123228))) (node (node (node (lf 7453250302387237781643) (lf 12080119860) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120705081) (lf 1062958374113345606) (lf 8120705081) (lf 8120705081)) (lf 1827031) (lf 3211559)) (node (node (lf 1515671) (lf 963886874932985940) (lf 1515671) (lf 1515671)) (node (lf 97926681079912863791333380) (lf 7305739390291907379208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781959) (lf 3195245)) (node (node (lf 7046897713) (lf 1107970729880502284) (lf 7046897713) (lf 7046897713)) (node (lf 1925323) (lf 747687703466000420) (lf 1925323) (lf 1925323)) (lf 16443662547) (lf 548928)) (node (node (lf 1450157) (lf 91269867634726) (lf 1450157) (lf 1450157)) (node (lf 48934106587159) (lf 8560172052492199690288) (lf 48934106587159) (lf 48934106587159)) (lf 136905775554793) (lf 6442975262))))))
set_option maxRecDepth 524288 in
private def p21280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55c5b7823d038a337c20386bd0dce1c343918553092e170a190c4f30ad62e340be8167173e2dfc12c81d78256056206dcbbb064213d406d85d903ae2f0465d8b7f09da05ac0b38b9f171a180c5db8bbf0af218646758bab06c61324389814703fa2182675c02b07b632d42c8863f8c7e1ac2389c57905e20ccc65883fd0b2216fc389871b8e521c6a65dc32101b613d409581590e1e0a1c5cf470f89ea175232cc06f0c9e1a7c387855283af13d417889e70c022e7c0b5817d16fe2e34095815902ae33ac2e685c703ae0ccc28a8cbb095d036e190865901b62dfc0b38b8d1a172f045db8569177a178c0fe886b039e02c45a340db864219645e082ff17562edc27a8bbb025605642ea823d173e326c5b7840501b5196617f8bab00562edc32c8b7f009a05ac5cf8cfd199d3406323806e8cb313d409581590cb2055a17fc4f506c608b6264851881b7012c173802b00de191c322872b0e521aac3318cb505fe0c040748bbf071e0f5c1ee80bd16562d7c01c822d01b5175609585d502ad196612c865899fb17040374659973e17560be81fd17190c865dd8bb105d217542ec832109b613dc27884f316fe2ef45e0812302d614745cf8603176e2efc200857919a90c862ec804f176e000c5cf86010c06342c5e08bbf16fe13ac67684010af2186435b86bd0e561b9c38a87230b2216fc1ef824719fa2d7a001c04f05d205ac0be8b7f171a04ac0ab8ceb038a076c5de8b4709ce0c8435a86b90e521c7c322865900de000c04e45d597622eec6838b9f1a162dfc2ea84a7093613c42798bbd0a3a2f042778123009e0ba45db8ced0d6e1ad439587290de2191424c806f0af200ac0138bbf17562d7c1f7822d0b6917565dd8bb71a162dfc0b38b8d09de013c2ea8bc119da100435e86e70e1a1c8c2b48bbd0bc614742de81470aa517566858b7f09de3434091804f05d21754037802716be340419186b70e561bc42bb85d28bab0ba4323864f0e561a7c37886bf0aee17541914d0d847a013c6848b6f04b62f0467686b50e52191407dc06f004e03ec5af4d09809e0ba42018d09064533be35b8cc48aef15dc24c856919dd342e02782e9025613dc64d815916de08f412c8bc119be101c684c6b50d761ca438586450cce0016037800501d1341e5d8804f05d205ac0be8b7f171a04ac27b815719d607145de851d09ce0c8435e86e71a0b1c342aa4cb187ae32c2681c25902b134062018cfc99ff0a1c0ac4cfb99f6072c5de4cfd81f62dba667c2e700560c0465a83dd199e2efc1168b5e99f70ec45a381c90ad22e3267cc41116dd33de0828b5e99630f6c1ef8bab19622d7a67ac66d0ced32ee1bf85268b8332ec35545bd8b82124c2de4cf3805632d2667c02b060232d41eb8bbf098e333a678c4f7193517561fe85d499df14745de4ced85d213ac200832299d7077464b4ce9820a2e7a65ac2e7097e0f6c180431f85d20c7a20dc2f106ca32d220cc4190896106a673c3cb082d33960818b5e99c70f741804ce199be338407446ef85de1bba670c23b0d75337e275840706451936373864c84d713fc030833284d309a414f826a99bb0f2c1fb4cdb898e180c28c4cd980a201ec0074cd78e3e196211dc70b0ccd08de11d8297046d31ce0358c7299ab12642dd86f10e561c7240fc2bd056e0ae440f4cd3825200ec09d4cd186f20ed2344c7110d110fae26b814284ab0fac22e425184aa09441594ccf8afa16d20adc50102b51a5e3938696999b0f342c24ccb8d6e33263958714998f04b40c68020998b13bc661c2e906413306174805906451c5e3858716997f04ac27e84ae997b13f402f815699771cac3234cb98d6a1ca43224cb78bba2a62367c7270d9d32d601b8316996712bc30a858108b932c60208316995f0b9c17f431d85d20c72656c7290d6932ae224845b074115fe30a857e99530b9c25b834d05fd15fe2bf845c994f16bc31044398a2e15d21cac5ab0b3612ba1c8c39108720e52206c40d194b190c33c462388ea188a266c6130c42188c2be84cd095d328e094803509aa08ac0a04ca180820c4a31ac00f0c6a18ca646c4111919327e2648310993b322c3254c9b8256095c0ac4c9989ee056264bc12b09ee055a646c2611919325610682b28dbb11c41d2463b8c761b7421946998e161a62635c2ef0252010c010471988e21172000c009000231aa32fc72b0cbd1c1639487048c7f18fc38c4c9389ae010c18a4c918dce1ac2635c0cd18d610ca647c3fd086532362be85d480ff044c03f41d983b2075c1594c8b8e161b72445c2191115320e1bc83a08ceb320c33a4c898a020562643c07f00413216095815a99071cc43744c8186fa01fa06bc0d101ae008263fc47107e531f6095850302b531ee35786618e161982380c71f0e0131e62be85b098d731ac32f47338e3e1cca63bc6130c4531d639586aa98e7140c0ac4c718e021c7c35646d58cda1baa343c72d0d0d190e32186d498df10cc636c6ab18d71cac36c4c698d261c9c3374c678d561cac37b4c6589f2174a631c12d025e0aca630c18b037d317e351866d8e5a19b2211c42307920f9a62ec20503160b2c1594c5b821a11bc08b46ef89a60c5a318c6310dde1262347c7110d1d1a2e398868a98b30f2c1fa4c578d423156398867498a7043423282bb022d3146087847b05ae0472627c37b073d) (ReplayFast.packedGroup 6 0x40c31940d1976e01745dc80d1000503ee5dc805d15a6000c5db80d186a61c32002c4e5000901765dc8bb105d2034402380fb0bb2222c569805d00be2dbc5bf84ef04822e7c3008603176e2f045df8403048e0c92120c0d111162b4c02f8b7f00ba2dbc1208bb109de048c02d8b47008e0ba45dc8bb708061ac45c68569177a073c33f43258af216fc19287208d63034402f86b091172ec40018347176d1bfe39586fe81a32ec400180d1176e0d1c68c40d181f62ec40018bb7068e2b4c05c80d08cff19fc0a540d197722e7c5c680d109ee1ac2068cb9f1772000c5db833917560cd41a38ad3171a279406886b182ca2dfa34dc37908b9034617784c9006e0c5c18a812b02ae0564068869b0c12165c257855b0a6e15c234dc12b08e217fc2e383f5095e114c05983bb8a6e0e921dbc3b7089a0eea196c4bf07c2164a07dcbb105d2000c5dc832d176e0d1c19c80fb15a62eac5bf822d00b213bc2798101020e2f045b78b5f080202fc12380e90cce0c9638586bb06491a0e04e86558e521952274c19d097a0e3c2ea432d9762000c5dc832d16fe2edc1a3833915a62eac274822d09e6342a33fc6830d3e1afc19244e9973e0cb46888b7e865b2edc07dc00317720d1c19c8ad319f22eaa005c7310d360a4a002c51d0b7e1c74392872b0d3e1bc43348499001603a2001cbb90006011c07d806b00d201845bf8b6f15a6222c19685d90c02180c5db8bc1177e091c27684050af216fc39087250e161a7c325866900090cb64458065168e0184569806916de01ac5bf84f5008e2edc0b38b8d05fe2eac46f832d09d22f042bbc4050aed13a6173856b177612f466786b10d561cac373867f0de613a246fc9e70a32336c2628bbf177617b430c83db11da237c239861c91170184035876596fe222c56940fb80062ee43b2810901f5338605f83dd0062033207dcbb901f6000a66ec3df08651ad62be85d081f71d9407f8cdd16fe1d940238b6f15a62ec427782e9176e100c19186b50e52191407d806e99bb1d94023806717622dbc5698bb7080633dc640c02719b91d965d8876500be2dfc2778b9f00ba2dbc12082e9008e320266eccdd00dd12362468cc299bb193c34f86bf063d1d96569876500ce2dfc445c16b173d220e203824519c11d965b78b9f008e006c5d88ad3176e05ac5bf876502fa2e323b2c40309ee0ba42b5856917762ef4273851d1a120c8c11e86bd02aa1b9c0e28d048c672edc5d58b5f07ba2e7c5df823707ee222a1fdcb5f173e2efc11b85f51105000e0018ad317720fec08484f505e20d9c1998633173e11fc07880ed190e2dfc121876500ea05940108b8d01420e0464cc5690771321e0958c728c6718cc27a83671a2a0bc4199847f13ca04ac0ab8c7305be17341338417054e082c2298075016602b464347238b9a09a2319c1091a2a2e7c27a82f106ce0ccc67c85191756131c5df8bb70bea0f6c46f810319b90fee0018ad317722ec468385d907f618043018bb717822efc20085791a2e13ac174805719be1af437387230b7e08f41238b7f025632621fdc0fd0c650fde1fb844307f5336631f85928c672dbc5d8863316fe2e7c12084ef00ae0ba4640cbb708060c8c35d870b0cce03a405f8ce48c672ec45b784f70256056411e86328ccb173420c40d185de132418a831701a200840c8808d013e3202319c05705d2040c05980ad176e2d7c5958b47080602fc01680e90cca199c395870b0c661aec66c8495064534660848ad29a0f2ee40018ad30212341a68bc10116dd343617783169a0f341c25880791a19344e04e8cd70d7134365cf851909ee344c5bf4d079a0e343468acb7f173e344e05c8d1182ca2e32687c4af0326156c0f54cef8d561cac02c8cee9a1b2ec45db84f70256056411e8cf917560ba402b840319d63392441c2191105341e07e8b6e99ff131c28c4cf989ee08b61b4822c99d700c41ee80bf060203a435486638e52198a65dc4530825123e177803d091d1c4e0958cfe8e1f0de41dc42438486090467c8bc08cb31aac1ee872b0db210da2eac51d0a6515de2f1890c89d3048c2b48bbd09d2073c2bb814b047a174a2e1c0bf01d112460ed8c96891f0e7418a432188fe117207dc02719ed036e2738cc280072ee406d80fb0006170c5dd400381f612ec5df8603173e05ac5bf84f70e1e000c5d840fb891e2dfc0b38b8d01f60bfc5d5856b097a2eea07dc321091e2dfc0b58b9f17622f040268491091a2edc67684010d7a1ad437387290e4619142ea8bc1009a091c07d8b6e8bab2edc2f185be8643123c5bf816b173e12c424684f3064214645dd84bb097a2efc5d5857d06c62edc5d88d0d0ba5123e258848d091e04ac27b815702b214640e2823d19762f042ea8b9f19362dbc0258713175612f40158bbb0aca19645de471386c62edc3898bb08bab13dc2ea4cbb89ee04ac0ac832104b22eec5cf84bd1a0e1c3617f8baa892f013c67640db9772036c24b85c38b862e7c386812b09ee33fa389c4eb1a11170e0be85c2892f036c1908bc1092e13d417f8bab0ad600ac5c68bb70bc605f40b38b9f16fe326c095815916de08f4025840500de16f4327869f0e49125e06d8bb1092e13dc386cb7f02ce170e2b58b8c8aa71cac3788498892f0c845e084eb009e0ba42b2856b177a2e340be8167173e2dfc64d812b02b2)) (q (ReplayFast.packedGroup 6 0xebe1a883ae8cfb1a9c33e46738d4e19ca30fc69f0c3d193e34f864e8c431b9c31046698dce1af2333c7110d89196e39386928c671cb431942938e5a0a4a31bc7310c6d194e39886948c831c2c390463d8e3e1b2a31cc72b0ca50dde39483768c471ca431144998de6126221fc6e5087d18de370843e8c671b8c21f43778d860dda149c69d0525080e3488202801f18e4007462f8c6e003a311c62f001d188631e800e8c3f190400740db80a6036a135c2f104d5125e1a3849687d704a41f5461d8c2a33322e7c059198916f630986228b230bbc650458585de327a2abc0671935030608880c08a5718542c24195825a06520abc12b02ad05560958154828704a40a141418252050209ec129027904fe094813e82a704ac0a9431385de0c4a18cc2ef0631149e30b852689db184c31044918c26187a247c6130c390cce1788332827704a409d431585de0c52188c2ef062109860338260864b019c67841c380c61242074c06b18f901561778c928007015407e8b6f01d2015c5d880550006140c0288b470a562e7c02f812b091e055c0ed8b8c837b06f414c81c2829711141dc40e980aa339402a80e90a56052c19a80030a06017c17883330aae2d1c19283fd16de170c333870b0cb603a4281805500be04ac0ab81c5016613b22abc0ad00a90fee2b0856e864b000c19280e8800714ac5bf800302da2e7a0a5c003173e052c5db8b6f173e000c2fe805501d20184178812b0a0616446398157047a07740ed855706660ff423f83b908a60dfc20b85cd0b9e1e4425784b102062d7c1fd8ceb09a62eaa2abc59101d201545cf83651756000c25b812b01d2140c02a806102ae07745de84dd176e17f428485570ded16465cf800302fe2e322abc72b0d560ebc672448f82fe000a1d7c031075d0786267848e83bf0b7c62e415980be04ac65e84fd03be07840ac455180be0012074c055020603a20acc159049e0aca074c0e90a57042402a431786f20e92074c003173e052c5d88003173e2edc1a28b5f09c20ba402a812b00be0c5c5b780bf080603a41918bc10d76140438586670b8608f40ac431781fa0152130c12b04c23222074c2e9110501560018ad303062e7c074804f00aa2ec2074c31715a6000c0c18b9f02de2dfc074806b000a2f045db85e5001a2dbc202812b18e608f42e186690d3e1c942de44ed813a01ec595440f838a0272074c00315a6060c5cf80ff01d10fb609582590a020552074cb6f01d20c5e5af800315a6060c674424386f20eca07dc12b02b2055c12781d881d3000c5698bb102de2dfc0958183173e03ec5c680e900c6090c5e082590a020c5c0aa424380062b4c1a48407190103a656980bf00062ec41a482e902de2dfc0958183173e03ec5c680051782337c20386bb0e16199c074823d04860562002c12b00090eee39686cc875f0b9c25b8ce286c3317c17240d185d2034212ac3ed04a90d7e1f0830185ce0c0218bc1dd076d0c0e16682b28487054c27e81db076d056e033812b04c2056a0c2c4e11985052e0b68b7e81f7000c0c08ad2801b04ac00640d188060c8a02ac04d00aa04ac5bf405d825609646394055809a012c5bf8b6f001b095c63940058a02340a001c0fb000a2dbc001810115a5000e02e8003066a2ee417880fb01a2180c5df8601178215e40c284ed176e17641a98bab099232c40b38b8d0ad215ac5de8bbb0a3a12ec30c85510b223324383400582962e3407d8bb901a218045e08185048e13b402a8603177e15e42ec8bb7080a16fc392869f0cd203a400685690ad62ef45dd84bb0009052e0c2805501f62ee40688601178213b409182470c062efc2bc85d9176e10142df87210e161a04121814a81a303ec0688d188487017467d8bb884830ebc22e418581f62ee402e84f516fe04ac0358159050e01745dc84f500060cd41788b7f00d60ccc23f80fb193604ac0ac82590636090413681850d0a1a9c3608361082e0f2c66d8bbf06be0f6c25f82e71782177c2bc8157038a14643d28561098a2ef45dd84e50a3a155424c87070e561bc2120c0fb1772017427a806b0256056412c8003066a0bc4199847f19362edc20b83530886114c1e583d11756132418b8c9f095e00f41dd40fb9772017427a82f100060cd45cf80fb16fe048c2ab806106660ff41218bb70482176420784b10992131c2628bab177e2eec17383db02ca2e343198bc10af219fc27685bf0e3a1cac37886ab0e2a1264181852b0b2119fe01780b5165518ce07d8b7f173e2ee420784c7177e2edc2648bab07b6090402e8003066a13d4178855700c20ccc12185cd020619fa207c2410bb22e7c07d8b7f00ba2ee427a8003066a0bc42ab80610666090c1fe840f178213b40b28b8d0ad615a45dd8bbd0a3a16f43198550881f155c0818bb700ba0bc4001833504822ee42ff8bbf196213d42ab8061066617342078b9f01f62dfc121867f006e106c18a86b188e20fd233fcbbf173e2d7c11b83f7043221ba120c05d177213d400183350a32155c5cf8bb70cfe2efc2fa8bb90992090233fc05d177213d4001833519fd155e3b280fb9772017427a82f100060cd4095806b06660ff407d815702b208f42e68bc1038a17642b08bbd09ca16f42ab86338e421c2c3844325847a321a07dc05d00060cd45dc84f5173e03ec67c8519098e2efc5db85f50483) (q (ReplayFast.packedGroup 6 0x30ac06d8be902de059c0d941d980e62c740be81830367304c62481af0e59036e6258abf157a06cc60980db188906ce0d981af027e334c24d849d044a03ec0ec801902aa065412982b281b701cc58e8abf157a060462484cb11160504023806b00c608a461f8b5316ca0d0c01380db0f2332e403741b3844e06ca379c4d502810fee10282df04cd0ea6220841680e702e40398061075215bc27d8c4918260fec0ab889a875301cc1d48bc7006a02e46098abf157a132c1b384f511be050428c8be9051223520acc0d918b1034607680c080e702cc37983a9178e00d459b807302820b2c4694073988e30fc0398c49068a13841d48bc70172304c26b84d5187231340ac802f196a1aa465680d10f21234e37980b918c206fc0398c4907522f1c01a8c1311360a84153805f02a6055c1418267095203ac6634073987e311c039833f188901ce4698c4507522f1c01a84cb02821bcc0398c3f025202e405988dc91bf00d402f888a91bb014c1658c13166e06fc03d82a7031e1cac62584f10a32123461c82ef1a1a12bc2d4861c8de701cc61f83a9178e00d462380ad01662d4c6228b3700a60cfc3798c490e5b132c09f46f389c2330c24686b9187218f4379805482b331240bf8c2a80e730fc0ac807307522f1c01a80b918262afc55e836b1116132c5f481410e5a23560b28c2a8e5b056461c833507522f1c6238ca3045231345b284bf00621cb2469c0ad16a5056619a83a9178e00d405c8c13157e2af426b8369028204fc62482cb015a2d4c0598b3702fe05a403d8c2b17d21cac0ac8c4a86430f2c19043a981720ea4609489d87ba0c020d9c1b30275226e0b48be8875305c41d4488b89ee132c0efc1d702ae05040ef813e9107135c0a0486f89ae04fa401c1af027d1e9606884030c7718ec35d479182022dd23c5c03502751d9601882e7017e1a54670473188fe1c3a396c3dd19de0c021d4c10918550e8e1d1844507511c1e01887068d93140c05281568d8f15142b741e383c613f4642469f83c61a7a068c05701a119062bc8cb50b7e1904357448d805e0e2c1e186c90d8e31d4656848c8e57014c06d81cd1a251ca610282308df714242df86410df51c9e106861c8e4b064c25747218896114c1dc471f8dee142238ac45108b60ed2388cc670a11006e03c801a8e170e246544245848a0f0a219c3dd08651c1e1ee82fc8dcf0de41cf46e399161aea35bcced08021ada360c48900051af625985088d6f1aec64584348cb319641d746b587be10da355c5fb170d19f6070863481a7034c060462f805e1b8a291c4bf0601121e5c784051731120601b84c906290f6627986010a3108fe27985ff0d69006e059801a81cf1af45d18b7902d22e1a00dc01b01fa000c073823f163e2d0c59d8b49071612045a2840311aa040c59c83dd07b22372240c0610d0a1c545a543d988e2091e1f98453074108fe081823f045a000c00d80e701fa1a0436183f31906091c5d98bad165a2dc45b082e900a600bc03d838b017e1e0c3174247820608b41ec8247080610fe24488e2848f2ea4594824716b90f665908b6d16aa091e1c583dd11a508fe001801b047e091c1db426b80be1a9a123c0e70d55091631e86ac847f000c00d80e701fa0184135869102060424134823f0e1601441228bc51706091c3884245848a2e6c5ad8ba716f20b9c25b824707b109160b68b7b16ae2e1417384b7048a0f662028cea847f2dcc5b5816d16cd039e34e80610d0a1c1c5d6834d1785006e07e8523163e006c01b80031692039c3738b4a81cf2cec4c28987006e1c545a282e900ae100c270878b06461adc35d823b19161b0424084870206042459c8b41017e00b42e185fd01ce18d411f843300fa047c1ec867d087d1b0621a84310be20f5c3604715967601841358691169e2cf412384050bca226c472828704d1148e01b85230dcf132418a8d0d045a1b9a388c4051135148e291801b076e1aae38a871102121c7c03d80b90e422e0c3558b788e43014c2e786b919ae02740e48b8702da2e4238fcb2f164605b4593471582122ed45ce816d16fa1c4602f870d89fa1bbe2b081568c5f18bc372c63d07851b16267831687df0fbc377452380c21a44135801b01fa02e408482690c1a148c36286e510051b16362870b97422f0c0b68b808d8b1b145d385e517451b9647280e51139148e5b98b6902d22d9a116c0610d09006e3858061003600dc37284c91a1a0c5423882ef076e13c41168565074a114c29184af0b2e040c1fa470b8dca1a1401b84c9062a3434373c471076e0de42b283a48dcb000c37280610d251b9605c800302121a4c37286910dce1af40b48ba28e130df403f448d891a32ba383c35706962eba379c38307851bc627d83328dcf2e041ab8b828dcb2e3c1ab8b908dc70e2c65446e18c1e15f430646cd9992164a365c4cf06291b162f485fd17891b0e225845307691b0668684d316991a4e3498bb306822f0a35ec6ab172205945c146ab82da05fc5bb46a783ba1a7e27e81568d3b1a745d9833717591a761a5833f17511a0622086808d2b1984007469386ae0cfc5da46918a060cca342c4f506651a0622283b48cff184c6534117821a045a08fc10f023d186e308861a8233043408c411b821a046a08ac10d02290bee17382fa85fb0b9c17e411d821e0472191c2e90645) (ReplayFast.packedGroup 6 0x31ac01f84cb074e05f45a58b4107f2059c4fc89a514260e3c1f088369697059c4fa4aad89d2094c03680ba93c70aa422b800513c5258e154845712b225cc4b184cb09ee001425789e3968214aa274c2ad054613a405281ea90232044021803712452046498803513c513a62748811155a248c5a4818102ae13dc4f54aad902213a45a4817302ea055c27b8940941f012c2e1481180ea066a274c19b006a13a44a481670302283c64b8aac89d3112422d8113022231ac1d3819b006a008c14d82ad037e13a448b816712b6055c27b818112e513a60ce8b4b071e12f427488110e06072c6488caf169a24941a789fe969b055c27b856e969724c40b389f902ae13dc0c08a6096870d7452e474b82e625123a4c749168625da3a4c199033a27b20cdc29b055a06fc22d8449033628bc4af874b074a27740cf8749071a288a5a2c16112511d2e14d82ad037e1d2a0cdc29b055a06fc5a2819b08b611245a683a516951d2e08881130e952d364ad815d02d22564396897296970444089819d0e9225ac1c68c6b13fe0574001474b827e04a425080208e93044408987490e9600824b5c96b071a0e244b2496b92d60e3c52c4b49969205740b98924969327640b38922968f2d1c0ba816913b12d1e4f5815d140d2d1614d82ad037e066c088811314162d140108129168d2d1614d82ad037e066c5058b45168f05744f64b45894204fa0cdc45b02221124089812b00420bbc25083a7033625dc5a2813f13d92d161778a6503321d2c1c58a908337112422d82ef074e2d14224845b05de0e9c0cd874b168e25941c4896a968f0bbc1c7838d14b12d1625082ef168a06743a5838f027e278a5a2c13f12b12d0e0cd89588cff11cc166867e8c77100431d8cec968308ac09e4b3d810e046259dc5370a7a12ba179c2f305e2105259cc53b0a6a12ba59bc59d0b5a12ba226c453089a105a597c47b10012c860518331076d07b615c81f3164107a60f682a103d12cae23f80ed082d2ca6052856103fa07aa593c1f11643061c0d24b1f8a02055258ec3d301812b4e1988cd0957f018c0a9427d990e0eda111c2bf026609f41114abd89a204fa4f3c4d1027907460a381d093cb14bc235861a930f158405283b8930b168c27648ed8702028403f48e58a7e14e425748e3811e022c01048df870a0f8a46ec4cf1a19235606c83f491a71a5c33c489b89fa05523c8c06303d51bbe0b08bd28da319cc36846cb8796105235ac32f095d092e0a3824a8d3f150c63b467d8a8a024c0df421589f217420d3c215034d119e15f8467010e046e064811a8cab135409e464787ea0fc402086ca8c8b00fc09d45b5899604f2292c13d0276126c008815686030f740188c6f0601148e26584c3806a04fa116c36704590c0e2da85b1040a0c0a0f1c06303c5036e2f88cdc80e70f8429140298052036c129807317d1094e031869e80e7036c0398b1d02de059c1298c48849f009c1a9889c805301cc58e802917d2093c0b78c4886bf135c261424f81b6093c129c5691825093e0148be900e6059c58e422f807e0d7a0d4c03f09aa08bc0a0419589ae010c18c402996a6065460980db09fa06a46248c450dde093c615832516ea00a40398b1d009200440358c3f068605cc5e384cb06be05040378b65042208ac3238649017e313432f863d019a0f0c1eb83e107060c6461c424f80e605f458e41a980e6060458e419581b613f40398b1d157e2af40ee815702aa006400885691892060c0bd8c2b178e094c12786b5056606a42928194813701bc3238645195a1954661831f0136125433e468384560502261c0431a19103e0f7856e87df01041f74241875609021bdc63d0c9100a60398b1d004600a40138bc716ca0d7e26581d9845205020e1c33d198506b606c823481f70dec29340db989601cc58e80db004603ec624840f035a2cdc01e803b007230e45e38b6502c205cc2618be91826070c5a9804900de191c63a889d188d06b607d8c49004601cc58e81ad1826059c0be817317d230ac5e3832500862dd461c804b00de192431e8c4507160f0a0d6c0fb1892008c0088073163a06b45f48161178e010c01f8c3916ca06b45f48073163a0134037864718ea31141c58707188d06b60398b1d0386325c5a981c5009201ec03786830c8903ee011801100e62c740bd8bc7008600fc01d8c3916ca2cdc1aa80fb0f2230fa07dc4b700e62c741aa817b178e06046098183185605bc5f48abf157a226c2818b5301f601240d6822700de04f432384d518ea0d7c62640db9896036c59b81d9081f311c0398b1d06b231120ecc073163a009455f8abd0f2230fc0ec8b53009201bc32386450c7219542078c4902de060c0c0817b17d230ac6098bc700d6140c07d86b5835a089c09d440f80e62c7403d80490d6a2f1c0b08be900d6103c64b46b580e62c7401284cb027e065c04483830d6a30e41c58c448d6b0d8c18a41d980e62c74012889b189207646098c4503862fa40b0804d02d62f1c0378c2b0996191c325814118ea322c114822b16ca313446985d9188e122435a48d385fe30e465a8c46913701940398b1d02de06045f48c1303b6222e28181568f2301cc0d98b1c83b301cc58e8abf157a059c0b98be9178e018c44541b389ce013c01287911985036e0398b1d01b62f1c0b980b71825036e0398b1d03b2)))) (q (q (ReplayFast.packedGroup 6 0xc062848c670c5d04d609a83010106019425245c194560d2450f437b80d6222a09ac13506030c042b3808300e202ea180c5670106159402d8063008e066e0cd89f10302281a0cdc16702de28aa09ac45b08a20ee2062c0a30175011e0418011055a0a6c023891b00c604d406281bf060224a2062c1350106011c48d8065018904d604180471236018c49281351251011e4948083033624d40358925008e04d60b48940808f24a4041819b126a01ac03482a3012e0ab40f28925039204d40918921122e01ec023801105360dec262830103720504108844908ae08bc115893d123e0fd44a683df017e00b43aa869501990dee4948083033624d403582ad00220a6c0df83018e5a2d220cdc31b149504d649281651259020e041870d01060ab4151879b0949020e09a80828333044408982ef006e0082041c19b010601dc22d8451168e15941dc40838106116c0888451022604a401a802105e20ed409ac0ad0107066c03b830106f6020c062c45b08a215941d9408388b60444224811312e625045468a7b004a0d0c174804f0e0e04d40cc89eb025231ac1d0836f14c21f8c3c187870106008401f89b31a0231d431a80c505f904d64b98941151a29ec383804f0686009422d81110892044c0b989eb025231ac1d0836f14c21f8c4188787004200fc09a89b31102032403785c105f91c1e088811307161d24530437b8602066c08881130f1a25043a4819b06021e34546894112e6044c08882f10e0e04ac010802314c20d3c1c587ad06f6273a3d6c00d0e951e3603b85650f191e6e44586c903d50dee02583c306f601ba3c6c70708a2116c36483b88e0f1c1c4928939122e1e3403b819b08b60ab408882a30892115c0898165169224b4635822f074224c448f83f3127a0e2c1ee856503ce25240e588628e0f1e340cd81110226059c0be8b4912b627fc4fa8c6b004a08bc3cd89f9134a280c1c587070d6603fc32789c1009601ba3cdc9ff069e27e23c6c301033625040b38a068e9705f4523474998d62d2a395c07319e626ba2e1c17302fa2782180c3010b8624e41ab893c8b870d741ad8a8889d30d545a1430183360604180893c894b116c22883b286e301ec395430183360444089830106e224c4635843382ea248a1b8c18103350c060cd85f7030205fc25b8917125a00bc0ba81691246249418083af196a247c0d4894c860300144a884df0e210bce2908cbe8337066c51582f3142e0c040c189288603066c51582f3142e0c0409483708603066c5158a2705e6285c2e184330bfa0444089802105de0bc450d8a1f096e040c07e89a71386100c1804433806a0dc60bc89dc85e70bcc0cd8a2b144e10cc2e180ff138604440898109094a008417782f1143e0dc4201878c894b129451542f3833628ac21980ff0222114408982f300421296094812b13ba058c4f84433944e066c515845108ae13a44f8800514761d244e1841708660cd41a28691143d10ce20285e5086604244944433894a0444089817b13ba31ac01f8a1b134e093c63684328e930444228845704af095c07a800d0825170e1ab8a2289d3058c0b789dd006a24a225cc17b13b9129625b84b91436010c4ee4497809e01340258a1f13e200344e1423b880e1eb20cdc95f08b604442248113033608ec01082ef1436288c1d0838b144e288c244879a874f1684276423b80ee116c228823b1252159405683b8847704a44ee812b02c227c20cdc19b1436257c5118cab0716288c513848911f1085e252854c8337010c01b804113ba24a44d3845108ae05dc0b08a1713e2001419284f703ae28ec4e1823d0096289c20b84050b8608ec35d8497143e0d8c3424077855a0a6c0df819b00ee28bc4af8217143600dc4948041134e289c02189dd033e114422b817b02ee05841d38a2b142e27c4002832509ee28ec20b89c303ae10143e4883d01920a0c40d43a7806e24a402189dd0082112422b830b07ea05ec0bb81611456285c4f884f719b5085e03b895f145e066c01184bd042e067c4ee8035007e24a44d38a2706a6093c359864f00de013c0268049143e27c4364898a842f112422d82f5074e01dc4af8a2f071e066c14d82ad037e085c01f89a705ea112422b8959144d085e224845b05ea0e9c03b895f145e0e3c0cd829b055a06fc10b8045020a24a44ee8177142d085e4ee8033134e13a410b8109142d13a614d82a9103101de0cd829b055a06fc22d844909d225dc3a583a714ca258c4a280350e9225ac03b8a7f15220e2c19b88309497025c38a49e388a20ed24b5c4e90336258c4a2803513da114422b815d02e205d45058a4b155200342a884170459258e274829b055a06fc0cd8015002e258c0c08aa892c705cc4f684cb08b60ab4151816702fa282c52584f702ae278c257852704a6343a3a5c043006e1d2c4f644e9833601d427448199032042411844e985360ab40df819b09d225ac4b14aad80f602224b5c93d033a0a6c15681bf08b611241d28939071a122441c496388b6112448b8037006a00cc1d3874912d625544b2844908ae25bc4acc3f307ba20da274caad09d22d340c0897309e225cc0cd8015002e0a6c15681bf0546059c0b9817d12b625644b18157099612ac6874b4d82ce094c4ad4b4b82e627aa556c575155a01b45a4819d03360a6c15681bf08b6044422484570226) (q (ReplayFast.packedGroup 6 0x12ba219c47f077110360c581ba880f156c2af84ae87db0cdc24643eb86a219620ccc37903310ef626e86bc872f0f4c595437783fe19f20d9c34303650d8603586c88407049c101432d85d60dda0eec2c503b9037e16680de813b0b2404e432189aa2d02154c35319e501ce018807285470b1c4f2425b808621ba12bc369090109560358690849f010c1f541dd88da2cf20e1c46d06c22cf20cdc5c70b962cea0ccc6c5074104d64b8896f08b90486206811c8227025c08f40f58b52235206fc5a309210276237811880f7010412a88dc808f0e5c1cc845c807308b423f83670992106c240847107961a6a01bc47106f20c82012c02514ee29cc1a58a54804b009452e833f14b1009619c83371511008e01b80230072011c0cd807b01b6020c0358039008e01ec06d80830336018c012407b80f612e4515407b83022d2a012c04708b6114401283bc808f00e434a80471252250406d8432804b148401c82a908ae066c27e80df0aae03d40c0817314f6265c4e789eb05d2013c26880db010625cc00e8011004a01ec65f8141027e08a41158197136614ac05f83ed038a027432b8cd70c7218d435c8649155a12540e1806f0706298419a805481eb00e406f85c1143e28ac24b817b09c2277466180db0d7e257c327802500dd037e06f81830302285a06fc74b145500e601c813501b700ec3a440398d2a036c01c8929124605c4496832501ea159406f89511242114422b84170aee24f207ac69502e224b4490845108ae180420b893d12a2101449c8489121100e634a80db08a2115c01c89dd0b860c944df80f50c02105c4f489ef080a27a428b800306b210fa07ac325137e114422b856501be27bc20b857713d100e60bb8173142e159401c80df855a0a8c1f68791000900e6228856514660c944e1812109ee04ac26282a908ae28ec01c80df09ca287c20e8a370a560ba420385790982176c66a87b30a3612ba01cc45101be28ec19289c30892115c178806b0226020c5138417007a00e45118707080a12241f888fe81bf28ec19289c308a2115c3018a27082e15da06dcb4913e22d144ee4023806e15ac01140518086026a011c0370d2a04443aa81dd0262134404d81b1007e2d040088023008604f4108805101b620444a0893d123e253425b8351113a0f742f886af0cc2322c38b8ce1065a24842bc895104b6323c07a40db81be036c0cc80ff139d06660b780ff1381037e54d816f1405036e06d89b31562298425f861e81b705bc27489a51426037c4fc4051806e077426881b1027a08443aa8b410136010c01f83f70046004401d81310d2a114422b82570332001420b8051049e036c4cb89951306267c4c784e901bf037c679424f939e27144d189cd13ae27542f284b7049e0f742bc8cd881b7012406d8a9b14ba2a8c2748cfd0e55036e06d8405156a29bc4de84b70c3f093c06fcc7b19c1036e3d780df137a036c4bf40df80920fdc32e89b3137226ac4aa84e909be179467983db0c820b9c03d86b3100e037c30f465d81b625cc4bd896509d2179467985790c7d036e024807b0eca298453584e901b63274037405188a2115c20b8023102224f448f89171242246c4a882e719c20f7405f807b00a2101432e87a30c45077634a845b08a21e340cc81dd0d2a1e340cc806b0e29095e088845108ae019c13082568eab1a543c387850eaa1f223c2c92d0f0a25023c3c69501361e1c00886a70f351e1e3c38941124a05b4496479b88a2116c0cc83b88f1b1eb43c689408c7f18fc19647878f0e1e6a3e4ca4702f627823aac1830ea91eb63d68a0702c227aa3d6c16f02f627623cdca4702de27d23c6c92502c6248a3c3c18302d6281a3c2c1790306248a3aac94102ee27aa3a4c4d1036e04fa383c9a707ba286a34ac0b9016601c4041463b806a026e0d88abc806f00dc54840778bd218ea01bc03712ee02cc04d807682270444089812b00d6008203bc0770e29026e4a28077013627b422d845102e605845178a0b00d6077635383b8813700dc4bb845b02221124089803b0136282c0ee8c6b073e02540d78a2f0d2a029c0b389448d2b00dc4bb81130076116c08881dd0252008417889e283bb077422d8451076a00dc4bb8695015628ba34ac05b128a026c0b38a0a894b025c1da41dd80c2251404d8a0b006e25dc25281af02ce28ba04dc45b08a2026c03181dc894b00ec22d844902260254437839e813700dc4bb803b0252116c08884510226008417883b500ef00dc0548976806f020401b899b0136282c031819900ed026e04d894502ce28bc01b80b1133506660ed80630d4e129204dc0371336020434a40378332116c2248081074a026c4a28451012e0ed401b8a6507160cd41b38aa9048a18ba0ccc45b089202041d2809b128a114404b83b5006e29941c5806100ee0bc41dc8707141604440898199004200d44f681630ea906663c28569069a2aa201bc061006e06641b284a306291c1e04d8945012e116c040845100be01dc13583b88137025c22d808108a21c1c04d808303bb01ac1da409b812e116c22883b90e0e009403d874903ba0124353837b00ce29fc4e982e901351d562b48aa88d071a0c0a0822907e91d261ac8a9e8e0f282c04b845b08a21c1c0b38c99145d1c3619a806e8e0f282c0b78aa88d2b016c0578076894b116c228837b0765) (ReplayFast.packedGroup 6 0x1e8e14487a280330064008809481a3033c0684a4795de05845e7488b91162f540b38afc911705f44454a3b95d62f2c0b58bea946f113c1da4a3384aa0eda1dcc44f08b20ee2517c47f082901a603483329457140c2574a2788660cca4f7c261082520f657e833b15fd136660d833d18450c4e4f78c1115e2060c5f841378b4e04da020c041062504de09b84d8831f12bc0c7883c940f280c5868a071631287e24d833294370a7c14a8232941705740b98ae0902304a450542258dde0894516892b02de27ca403c811100d285e2278459076520b6164882c81a70f3c06949d586aa30ca408c81102fa0604524489b91362752509c2bb0231280e5018c37067a30f2505c12d0375281e19d8b1294070d241aa8c2e93ff118422f88b293f32fc45788177171d27d6268854c93e30d7c1d140d187a603422c8c05506221644269823693df27bc0be817f163127be5818181184d27b6577816b179d1f9e232846108be1f9a020c043008127ae16281f7038527a64f48427085a24024f4c90d083e241245fc441117d27965c78bd102c22bc244dc89b13ca05a40bf8adc93cb226c57281651609278e29d8541063127664ec8ae302ba2b524ecc17302ce2e020adc15b08251e9e455842f1189081e048802081a7081c069478f89a2130a068c20701a1085e24d82168ab70b2c2ad478987760f8a3a1c743085e10b43c447438f1e10ac3d347418e820efc3a149d799760eca33ec4cf062100ce019867c8ceb03fc06042278cea0472112c2270449246e4eb89e113b2058c0bd891a93c3275c0c1816d12352766568816f16f1275e4eb89d902be05dc48d49d997b6058458249d797462e0c0b58ad6838307044eb816302f62b8a4ebcad502de2e020e0cbc3163205845f24041859600f402081c093ab27545e48bd303062b6a4eac9d515e605b457449d582de05ac5f946c58d8a231421688ba93a7081c06780c0939f132c1ec48bf888a0eca125c2d904951b16213841f117d1a6e362869a881311e420449cd92be271667a849492b7165c4ad49c386f2024c36e497b88e625ea4e0c2d7101126fe0f8818703a526f612d89e70ac7334c1d1414f829e158c0f448d38192234c4af42218b1a08824dcc201133d16ce26a85b28b3f0c541fb414389a2050a2a4c5490b3e12424d9cb8f0bee2e42126c20105b6093208dc2c108d2046a3e2c10d021e1f124d7c5a9035926ae07f8ce6934f161c110445d87a211724d2c5c507a2104a124c5c50b9223920e3c1c70491268e27f8cb2933f061c15f829293370b0c30d455384de154a110c2c10442257a10fc201043d052e220814a932f09b430449958b9a18321d3c473074d08860648220931f1504247454788ea151a4c5c47d121126162d086088a8f151c2cf848e930713d4257497f88ea150418b497b8b42123a109c213034125de13788a084bb09740f2497384160aca4b8c5970c391d562e680f10ea925be29483a292d703c423f8ce692cb131c2db49638ac215c24afc2c108d2032408b449585b61252441c0431105234e337865b04390936072847d049a234c08e487192be21c413c889692bf09c413a887c844331a4110495b8b4a12ba40dc46f0592206c04e4959837e06ec379c03b0de5255628b8374928b251401a823092a31584387494d864e054e23f815284fb09f40f44949860a31fa4a2c2310d8a04fa49ac2cd130912e625c89129263162431846b587a611721bfc3b9076e0dfc35a46c58462135411a44b98972233232cc23309a219620d2c6c5034924b612d83a2924b061c0d0492388e20e7a490c6c50341247e0bc8bd2903719cc40d491b95ba2b340bc8ae4922f11041f948d588aa111c1f94121879211f409046ef91aa2e443778af291ab23540b7817b16ed23fe0b08b3291bb1c0437c48d5959e058c56d489d859616b42a48490913705f40c0816717b5222e0b28ade91030b2462d486f8a2e183a431c3d10b8a166432e483d91ca149c257480386f2200a131c20504c520c617b8c3290371cbc30d481995f2186457a4811900e24bc0bf8942900f24ac50c81831459200e193847f07651fa615381b88c6b11fc31a47e381fa099a3e4c89b0f91054e361841480cf2c7c074815300ce10623e4c0e9157e0eda3d9c2cd0b791ebe16685a301be14ec32c47ad88fe09523d1c5a901b208da3cdc4f90bad1e4628b83728f1b150c06f47878a8a06f23c2c32906d918d631a84148b7b15042de4765826208da32bc12f0cad1d56134837b0cc91d2e30b818f05651d2628b860a8e570c9c1b94725820608da38bc59904691c562d385110c1d1c1e62b811c8d9309d417241ed83da1b1634486708d7f15e42ee863e8d67019c0ab469b8b6208d2299cc710a651a561538299055a187a348c2a7053208ca33ec0cf00411976104852a8c7f18fc0394659846608d401f813e88d711ac23787e88a4f0dfc2934657840e0082320c5a70c0d12362388305091a0fc231ccc55023d18d622983b28c3f318c39282b28b8700ec39645c180c600122c5c5170ae515de17782f106d507060e082388ab70acc631818f095d154e62b82e48a37017c0a944e9860a0e7a112c225056512fe23e811e8973189c48844978076200a24ac0e508fa0472246c453073d120606c83f683830a9c0e0445b8b16154a228c5c70b9612ba21fc5590aba))) (q (ReplayFast.packedGroup 6 0xc6c22c844f16e628040b7816d12760424521422f896e0ddc22c844f09aa08ec51281b1092e2a4c4b6838f005e1ab43808301032e175454a8b73140205bc0b6822e8603135409f8321006a290c0c1893a847706040bf822f9276328c521418580a6016c1bb84cb030a06a446a89ac830b014c1bb839f099606142b28a950362289406d896d06e2264c30b831b0c2a113c22a8129152e08bc27b806303ae12bc00b81410602170419282851532272c20e85db04750c065128a4305c617bc180876a845f014c54b839f030a159454a81b1144a016c1bb82af054a111c22a8a0103ce072c0b28a43045e26b41fc83e110be1d5c5b641858636285c0298a930996185c1578615053a04a427884af002e1cb42b48a25037e061452182e30f010c0628b877a830b014c02d84470c26115411786f3135a0fe454b83e10c321ea2029c05b073e185c30a81290cd2014c26584f1095e15940c283890f4106162b48a310802094c506816702ca251c0848a4c80a7016c02983890716061455580db12e906160c2866900b6014c1c585b2830b016c029838907160e7c1bb81b1155625e424b80ab09aa267455d85d10309014e334839f00a60c0406d81b112ea0fb425289528b670c6c22c844f076a129612984a50b6627cc0c080a7124d16ce0b78169014e24aa252c96102d22572180c0530cd20c6c22c844f0aea2dcc18083ed094a02ac4ae816f015e2462252c98902de05b448e810913190fb618d8459089e1292180c31b08b2113c4ba821581560ed2029c66900b60c6c1bb8459089e0fb42ba8b7300a62aac50484bd19de00ba029c44f08b20c6c3348b7300b6014c1bb862f06021aa463a8cad0dee17641bb86150bc22af41fe85b3042a294a2d9c5e102de176402d84b709c20ddc2d985cf015e2d5c4a745cf8bd626821f6c05b00a619a41cf837709a206c41f68301145a173c4cc82531411173e02d839f088e11540b381651286292465181d915660fe44da83e111e90c0627084b706010fb61cf81b109a219a435c85e107da05bc5a443ed8bc20fb40b485cf128517862ec8a090bd617e450a85b313ed173e2ec837702d205945248ca303b22acc2f089b50b9e2ada1f6ca2d13e624ac0b685eb1432328c51c405380a60fb235cc31b08b2113c5b9463b84221afa02dc31b00b6298c31d8b6b14cd18ee31d86698636285a31dc4010a52016c53184cb0c2e0abc30a829d025213c42578017027e18ec2b481be8c77016c53184cb04a627ec24b8a1d02ce05944998109147d100618d8459146d016e52d839f06ee138402d8991030a1ae4334863d0dfa100450e81b114ce1af42ec85e714e20f0c4b3849709aa29b42f98a3f0c762d744998adf82de27ea1e1c38d078506c630b861309a206c42a6463b86ee18ec6518a6714da17ac35e440186ee05fc0c08169147e24cc4fd8ca300be001456f8a710bce142202dc4e106ee2dd450e817f030205a451f893313f6016c651800515be29c42f385090dea32b418e840114bd2dd618d80af126605bc4fd8253142d0616029818496e7094c1da4b7189e2285a46ac8d50c2a184c2d885b70bb217fc301821115162a6452183dd000104d655080db02692dbe65f8a1680532aac11f802896db185c30a8129099614342574aff9576036c4be402f805e2bfa5b5c565142d2d9e1c4838b12af26dc06d89568aef145c2bb4b65820e26ea5a7c4d5169d2d8626a81a916bf08ac46a85b68e231c4403940018802000403b45cf8b9e298a5aec6150a0209642e945d195be138433486fd16ad173e03986a9195a174428085cf1411174630a85d10ba60ff412c8abd14112d6e08389b096af17ac28441d9807e07625aac5d90bba2d3c5524b53949a060c4a345e18bc2176c5594b4f8c2a184c0d488d50b610e7e22c84470742036c1cf4afd874a01521bbc33515fa0abc14e8377169e2d4c53c833715152d4e1a5833914e92d3e52b8a5b067e297a5a2c2af053a04ec0a084d1037d2bf619a8b45169a2bf419a82af053a0dda5a6cb43055e0a74531837784b60ddc02a4b4b968604a426b8a2b14122d260b38a2c874b11642238051157e0e92553c9a3154d179e2ec85e70bba28fc2d98a6c925f05b44974b47924e05a44954b45968a0bd457e4b4596862a3c1a58a9c968704a42658982968300ac3854a2b8c2e18541788a2a88b71bfc22d8530967b0cec039493f8be224fa2d9c6150c2616ca599ca6d0be2297a2d9c22b0b65260e30b861505e2260a595c61708b20ac4227844714e2295c58fc2f113452c660b68a0c95ff0e3c6574afd95fa297c1a68a8a95fb0d441ab8a5a94a717e42f08a5280b3280402c8a7495cb185c30a812905de135c25744bb89760f6c1c482fa95bf12dc25a8a6c84bb0a9c12e471986f21c62379c22b0de52afe0d7825a957b13bc6604ab5983e0ce460b4ab182be2b82556c17d02ee2e4a554c05f02ad2a8e12a85cd190d2a7e05b83a28dab1b542454a91910233d408e41ad840a0a0c0d64a7f8a8225ea53dc133000529ce1608116944f018c64b482d944e0eda2a4c2bb105911ae167854888c7118c2354a6f855a008c294829b037d070e16281c293cb27644f249d788fe275a535c2d505a6213a532cb0d069a2c62530c23307de08c252cc2c502311996078866494ab0a541334a4b877e22c2416c2c51059) (q (ReplayFast.packedGroup 6 0x142658b4314ae001c5408389142e00c630b861509e21e84257400780a62d0c52b84cb005e0e7c1bb86170c2a04a406d896907161e84257850d11b500160298005126e02e40298a7d00b62882002c39f025200140038031128e13440d88a2b168d00d60b48926806300d409a8ab9006228c40b48184806300d409a8031016a25e2018c03500e604d455c8031096e00bc3178c750dee0ddc28484e3030b0614506413585e20e7c30b8615025213440d88a2b095e13ec51a8169142101ce17886170c2a04a45338a6909a213ec2574035873e04a401a8a6709a206c45158a1d02d227ea01ac4dd005e0ddc25b80310a121bdc63a862f00e60ebc01a8aff0352255a039c459089e111c22a8134806b0ddc26e802f096e00c428486f718ea01cc1ed82fb02062d9a018c2f1073e185409485d9169e00c42f885e515762b0410a84ff11c900c6178861708b20ac4227844702522a8455284d10bba2a9a003c00505e200bc1cf83770c2e0abc30a82a502522aac531894301b613440d88975145612bc516838b141213ec55781e7039601e442e400585e200bc1bb86170c2a04a40038035000a298c55784fb095e13545598a9d09761abc33080fd020604244e889b5149208646704005806229a400289fb021205b451f40058252185430b82f109f612bc26a8b3314be29b4259806106ee321c135823d035e003400289c714e2137c2bc84050df506be50e817f147d00c6030803106f606bc0e2c6a703b60ee20d7c0310a5215bc0c2c56106f500c60188a11021205b45274031805e0e2425982f1073e185c30a812909f612bc26a8031020f2854223861308aa0fc41808a048063138c0b681290c2a185c17884fb095e13540178377006232a463a86f70a1217dc2f58aa480630ddc018810718ea061437b85090be22d9411d410786ee0bec0c283db1376041c117418596b6291201ac0070a520bc401783770c2e18540948943129624cc27d8389095e13544a7893f006a1af437286f8806b250c271892700d61a9c2ba4007805e0ddc0038943126600d44958185123218bc356863d078506162a780ab077100d62a78529081d001e17484dd096600bc28e8377006a13540d7800714da2ccc1de86f70dea1bfc3828185132202ac4b3838d0c3214c20c2c555038a073c1bd89fa800f0ddc01a84d5035e0ba426e8007030a1bdc35e8109047506161bb802f000e061463a862f016a25f20c2c1850975001e22a844707e200bc1c482e709ba12cc28e839f06ee184c552800705f61e5c47986a918ea18c437b85890d79001e1c482e709ba12cc28e837707c226c40838a450be60ef437b8c7508b6001c38541af8a9e14a42b7403585d200d42a78529027e06bc01a813f032e12cc017805306ee04a41908b2b12ce179c1c683bd11ba1752190c035027e065c22782f10252111c30b84590562268c26e84b3005e0ddc1c485d50e061bfc64886f70c5e1af44c085e516a90ba601a802f0a3a14a41bb8a63097a0e241748a2d064204fc24b8197064a25d2190c4d5156600bc5318389073e111c3098455153a0fc4180c3db0c3223ca174c54f081d048e26d84f109e613dc5418a8713fa14742bc81230c6108ee2f885fd14a108be51f8a4514a20ebc0d489a8845318543098b60830b31d42f886f707790406283880680b7295c227844708aa05fc0b48181148227f449b8551194604045438a851392107453c83f1080a0f6c480403b83022882017c05302520e7c53a8b43151e00bc54984d1036228ac5128169140100be01d8a5b00a629d45a18a8f096e0ddc2948185152e016c1148a95077a1bdc63a802f12da06be0d7856e8453014c53a8b43151e08bc1148a42845f014c53a8b43151e061454b805b14b612dc1bb822f1402321c006823d04b2272c54c857909be142437a871b0b7e1014545422f80a629d40c28a9714b608bc5a18a8f02de041c49d422f96862a3c271805b096e0ddc38889ac830b014c53a8b43151e1854309812909aa06a45158b5f140205b4521403b80a629d45a18a8f073e0a741558129007625b410a8a93030a2a5c26a81a9064219545158945140205bc49d422982fe060c0b68a25127609ac50042158c2e184c4fa418594b60e3c30c858714b6111c309845515160fc41ed88f28077014c53a8b43151e296c1bb803b19a604fc10884d5152e016c10a8229030a26b210ac05314ea2d0c1b88a8e830b12dc039863f18ea124c38f405b8be22a2a029c37706360e7c02d8053030a2a3c27084b7045e2a5c180823b05d225b46698371045226b459e8c750dee0854512818102d224ec50085090aa232da10ac31b08b2113c10a43719486060c0bf893b016a2892174c39f00b6014c0c28a8f063608bc54b830104762a4c25b84e105d20ddc22c844f005e31d437b83710c8a08a4521816d0be628041de8b7315290dc625b802f18ea1bdc648838f152e111c3098455135a0fe41f088370f2e23cc29684990b121422180c37701b613440d88a25030205fc0b4893b1486280401a855103b22d1454c863b135908ee0cb805b00a6061454784b706ee2a4c11d8a950a3a0c044b6838f064b14cc017430180a62a4c0c28a8f04762a5418d839f00b608bc54b8377035e28940c0817f02d224ec5218a010aa22a642ee83bd0dee31d40398107135908ee0298185151e) (ReplayFast.packedGroup 6 0x30f428c8bb309520bc400e815d02e22f843898c2080df0bc402182ef185e016e1a68c3a8087010c00382ef01720166605833717f9010e177803b066a12a42508519003a12a417882ef00b20cdc34e804302ba0a1c0eb8bde80b312a400e800302ba05c45f18713184901460f7857080872eb40b88c18807700ec619833b188100ee1a08337186d00d6501834706ba0d4c618403186720d145874007800e0bc41778031161a2c4c19b8b1480630bc4177803106860d3c617403185e20bbc619833d1875001e00382f105de00b4584833f161500b61a583391621001e1a98006805319bc36783e48013222c51d400785e20bbc1ac8347185900161e589170d9500060028001006a290c00383d7032a0e94512813502fe2a3a003c001006a290c545800515ca0ddc0038a8f168613cc27b8008800f000401a8a43151600145728377000e2a5427d84fd09f2002653a805900ee2a62003c001006a290c003817f1449001e0008007035226b40188005110608441bb8abf00a225b4549802d077a1bdc37e865f0c9a033400480bf00de272c07e893a800f000401a8a4300622a2c0028ae5110608441bb8a97096a00a454a803b077a05fc0038a92807700041bb800515ca220c1088a8b00622a5c25a829d006a0aac11a850709b61bdc66485930af22a6427f850114ea28043d281691396289407c837315f900d6018800115160014441821115ca135c12d8377088e115411581d9152e0fd44d6819507be0e9409a8a8f096a1b1c014c4fb09fa13e453a805900522a62018c001151600145728883006a290c1158a970be2177c01840358bd217f4018ca9909e62a3a017c5c90825001e0288a2480030014000802f000e2b9401a803115fa0d9450b40318062140c50b4031806200ea01ac02f000200d40028ae509fa00c402180510075010e506816d149900be0218007000a135c2238455194600ba021c00509ae001c20d8a17000a135c1778615025210fa01dca1902da27ca018c16902fe27da014c57919da332c2c94001800e00d400284d704b6111c22a800106d22aac0148ca303b20fd42a281948053001c002800106d200d45558051145a00c426b82ef0c2e1854524816516de2822000c007006200d40028ae51106096c1bb805506be2bf401d80010a8a2a02000c0d907ae084414e844f0556115411a804309e6104c2a28029149a26dc0008aa08087292451689b5153a05945048501156e00062f48000807700141af8055000e135c22a8ca3008500c600282f506ca2d32003c035000a016c06d800700622d0c5a58051155500c60028ae5150229f402884f71442059c4fe400781b6001402d8035000e2a04028803a800f02d400280310252001426b8a2b0a0e001c06dc00500b600d426b8129128e24dc0288100816b016c00284d7025202d406d893702032d0c5158b471285036e05a805b000a036c5a58a2102fa290206dc101016b016c01a800509ae04a40288a81149a2d0c5158b191555016e01a800515ca016c0288947016a29345a9816b155613dc50640b5800a00c61d280310329016e18d8617000a0bbc30a84d716de00d40028ae500b6041c05a8a31145a036c2788961036628d205ac00515ca016c083812309e202d2091c03502ce283450880db03662572083c31b16e2250a003c0071105016e28380051106001c5a34035800a2b9422c844f0a52016c0918135030a250c4958107076613f401a4185800a096c29482af053a048c0df818508b2113c05383b4830b001412d83650126015209ac005026a2b92091c00515ca048c09acb4316e1048e002825b03f6048c1d2819515fa2b9415282ab00620dcc09a85010fc6146a09ac0050a522b9409a84f90ad904d6002812315ca135c1778615025210fc2824123800a0e940ca8afd00b6135c0948a2b06ca249c018892f1285016e294800515ca01b402d8afd0a1a014a02dc00515ca016c5a1810789f615ba02dc00515ca2dc400284d705de1854094843f0add014e1948372808707643584031800a135c021844708aa1a0a017c1d907e9001e03682af05620a94403818104490016003805306f601ac0e28129000e014c51584b100622d0c002802f06ee041c531802b00b5041e094800700a628ac26a84b1190e00c45a1800500da00bc1bb8107168231d437b81811472201c12c8a3d09be17742844107800a060450e40b582ce2822029c031000e2d0c002802f06ee014c531802b00e712f402dc389048a32ba029c00515be00bc0188005073e0e240b7818313ee08a40834031800a01b40038b4306ea001c5a18005073e116401881b1155605bc506837b0a0601ac35381db105900c60188007168600140948a2d146205bc2688a2b13e500c60038b4305e200141cf8615025206040b38aab1412085428188e4800f00141cf8053000e29f40188a81036200ea018c05314ae001c53e84b7005e0014036836f05ce0e7c1bb8459089e184c1c48b4111b21e0c3548c75030605bc37b8a4113fa08a45b98a851506147426e89310779001e002805314ae00ac017839f06ee04a42658007150212f41c48caf0d5a1c0402d81970baa00c4541405b80a6295c017800715020e24002802b06ee12f465786a909960b9c30b8615025216d43968017095e13dc09189fd150a05ac1158a40800b00bc1cf80530252))))) (q (q (q (ReplayFast.packedGroup 6 0x256094812b00b21bbc0cf838f025a05740ce82db02c615042b2825d03ce0b4200fc015025204ac02c81690dde145c251819f064234341c7801f012a11d42a086e682d3067c02c838f0e9e07dc1a28059033e0e3c095812f02521ddc13582b50eba04cc1bb816702d20dc456b4377825604a4566818117060dc628b837f13b10d160cf8059071e19fc1a2874f06e229fc1354371825604a40fb875d04ba04cc561816716450d160cf826b064301641c78015003e29fc04a42fb85f61df215ac2890f5d06a615b839480b3005402c81a9033e278c2a0867f03fe07f40f7826b074e0ad4190426b84d61df202cc059016e0c5c23a819e80b306a4251801506320164239819e80b300540d484a3063207bc0fe81ff033e31dc1a2867f056a01620d4c1a9033d0d1613580df05a109ae1a287b4835309ac0ff81fd03de2a7c0d482b5059a0c8616880598eda1cdc3a3825d0ea61d740ee818700b10b461b8879d0e761d3c3af82af84f227aa0d4c26b153e02c405b80b903fe31dc0a581a90ad20b44157812b02521e7439d874f07be27aa157c12b02521ddc12e837709120702135c1ff016e02e4058852903de09ac0fe82af0e8e1db439b875304ba0774162818703490abe094812b095a15ac48d83df0946159c0a5872103fa15340f7838d06e20dd40e082ad09121d0c00189350ebe04cc3a742ad8e721d340e1879883db021c0f681dc84d7320c2b3814a84bb1d1c39b80870ed907a668686e6833f067c3da41a9888e1124631419f833e1df20aec12b025206a40ae8320832707f40c9403f84b600fc1fb41938ac200bc23f8413014a0f2c0f48193190e103c365419383d2173416f8ce703d6155c12e8299055a0abc0c9402f879611fc197802e8327064c4b8826b0556144430544138ac204ac0d8440f990e27ba206c5730a4215d2105c20b163908362e3820d04cd101e23985a112f614ec29a84ed0c0a0a5c285861d03b510061e6871887f707ec63041e58222086453741b391060e8a0a6c2df031607940a68613059e06cc10c811112e506ce167861305be062c5378c9503650fce2e6896a873f16a443782f082bb07bc0ae42e388e213a2159c41f05c50a7e00082b282030324080425d853e0972150c1ff073d0936143824c848b0a8412243ed8002277a152c47f0549010633e8040831f0a740c743df84da27821e1c289135d0ef61438994848b0abc12243b9841a14aa1d7c47f12a10e963d1825b002d0e3e167838e873f024c3c3417385720aec39a415d825604a40d4815d02e62b721cac2d70aa612521c7c5431021010e1678042871b04141f9437f8ede10ac3b44377825604a456388ff00050b6e16d875d04ea1d6a1b8c2d50eb10d5613f89ea869b0a1c3aa4349879201da1a2c62b0f750d060f982e4867b11d44c7432985ae0b4c39f41e785be079a0cfc6290f8106760958129033e0674194433b825604a45988ac502c22c92194cacf035205ac5bb432583520c86574816117910c0633686a304f20b9217dc2d70e890b6e13882790ec509360788722808707ec021415984de093201ac5af02b100c616d88a2805b00d4503802d00622c22179c47f064e3342178c01700aa1e8a177c8df0c6d06e61938a2e8367062c0ba81f903ca31840d981b880df01bc08b407788d2032403b42b3835606d415942e984b61e3c1d141df89f231dc29081de85c70f2423c840a844f11ec113848a800b00142ad418f800a063a158c0050cad00ce0028032855700144ad4249800a0922152c00506fd0a76002843e84d7001430f4245800a1a520cdc005033508ee00288e4846b0014203422f800a114206bc00501ad08ae0028b388453001459d4225800a2cda10cc00511c508560028cc6840f00141ca41df800a13320edc005095d0086002802083b307f40f44037806e0c520e7c04f068e1ada0e5c99f0d45017e02f849b02ad07161538299046106fe002808d040d06ce00284d105e504fe45c862b11f5007614183fa800b00143dc801d027d05d60c581f903d5058e0b18b93174a05f456c416382c62c1c0b98bf482c72ab40b88af481cf039c0b1817102ea05745ed416382c6057c48f41b1814a07a20d7c0031416291a0d4cb79170e059c56841639792058c5f94185815e006a09fc7810c561efa09ac6d512bd048e0728120820f199c376410188d2163421140db859e150c24840cd859e1a7a05ac13303ee2e1a03bc95f00df1b441f34025804a1364582405b823a33d44af40598ce21a2409981a08087150c206403b88ea24d2012c83d06920d5460a401d8aee1e5200bc5a90901001e2db860e800b001c00e801705e20bbc07e81030ef210942158773000a1dc200ec017003a0bc419c834b000e00ec60f82e30172300a00ec2f105de005c003803b003a0b8c012833f01722fe201dc109000d009617180b917f5007617882ef156a0cfc60a4017866a12a425082f1003a005c02180010282016401d85190512009453b8c2103be05945f04025866a005c00e804300b200ec250814109521464144805b066e000417882ef004a30940ef816517c5016e25080170952000400e82ef14ba30640ef816517bd00ee177803b05de0bc4617805b1879016600b84a1008604fc17882ef03fe01646024043800e0bc4021806f01723012037c335094212a4178804300de) (q (ReplayFast.packedGroup 6 0x20244508845138a0772093c82b010e1f72092c125024e002a0d3c187034d12ee288853f0ae912e616a81f50d9110ce0ce843283b307f416684ed18ee16b42ce8169025e15cc27b81d886030c044af44b7810e24840ee44b5926a1104222898683970b54137820103960d02259cc3518820d4c58b434185720b541a0449383fa124a0f4c1e90c0912c60f88924895f0b342d180df050a081432c44ad85da231a133c53b0a6a0572132c60d04ce099428586b2895320bc3148848894b1f8431487f685b70b6c417427d8ac209f2249c55f092509f60fe80a504f9128e40086291019116e22d87e089431f8431587f4829b053405482ce87f70b640a389be83bf07741df86d482cf0c9c16e811f023a025c06e83b702ce077c1fd446b913a16741c641a18266061c0f8808703410e360ce8570834b077404381a4834f0b1c297861103ba021c33586711036002c34481a68453036c235838d045112661df8134826f113c43180410866157409b44978e2a0672249c50d0ae5100627e8572839b310c60581cd16a10e4630a840085870adc16142cf859e0e420c5c78d031501861b28060890b166c2d58458890715742e4832f13ad120616a82d70ff5118616a886487f711fc1fd445b83ba20ba22cc19d033d1156288857487f30b342d6849085b718ac423415b81d2056c51742a7869a019a0adc0e902b508560a583f881df03bc16d420b865e1462076c0ed0371030615380c10429011e1e8804682ff05fc0c18aee82cf0c9c34040f381e6082a0b2c16713da05f40b2444997e230440b68bd0844b0dac0f4860882c3000c1128b0102c22f5a112c177156108662248225043111463008574889f11fc28b83270ae615d44d2855d02e5001e370800682cb05945704449844a2b8a215c57f12c90b0e16182c10fbd04d6232842b0269111e1ae8351161510fe460842d119d00d62398034886715cc2b8850b02e5108e0ce832f04850c4627f84f306e5010618884d3008110761938634883700bc0c7441388ca117c3ec440f912a241c4af87f68817224c482895f0fe90ad623f83270a2e0ad4401411182221ad2203c8850fca0324470416796022f5c0b38bee87f71b0c20e43a988860ea21efc50f0a2a01621cac32f0b9210621c9c3d1082d0076078801c81db03bc07643918a860fea09bc173031e144409b40f5879611c407a40ed81da00821c7c55d0ae5062e16785430316036a083c46108560bdc245810707210e362ca819c84271a1c15b82d5030e084c4cf421d8ac2162a007c21d001d0dfe10e862286ef0874310433b8b32169c0ce42fb85ea0f8a176c62911910a4e29481ec838f19dc33c82930d2e071a175c14704ea07d45e442d18a5e07b201fc13b0caa00fa123c471037e0c3c12342ab8a9e0aaa156c50b025d0aae04b80dd0b720bea147c5130ae909262398095091d087610e82d10f6d08763bf87b70e7a0aec3148465021a0bb4175824906ee0aac1738761055a257c0648483085619ac33787930c6e196c3678517051e0cec1de85870ece036c137821c85cf218c06f85a3051204bc2e4860885570aac3db42498f6e0aac12482e6855b1edc39e895f019219bc36782ac85cf1edc39e82ed0f561ec420f838d0ea20b9c3cf84750a8224d41bf848e871b1cf417680db0f1a0dfe2c380770ec10b9e39e87b708ca0b9c175808703ba19c433786670d9e0e4c15685290192037c3b042498f6e18a439e846505ce0bac3e1847312f629fc06685290f3e1d4404381dd049219c21bbc7ab0f860dc64bd80150a7614d41b5c5c90b8a01621a2c08112fd09ce097857084430804139822086771cf417382ed01920fa2194c91b113607fc12d4321860a255217dc44d08650b6e1988a2e85a31ef4315877e856b26941b5830703390ab617382ed08be0f92155c6290f85087610e81330ea101860308a1f08350a9606483e4853b0a7408e41998332343214ecca5081509ae2b8859502d109762c680768493199c1c941f9989e02520a6c1f9029908ee03c810a846b09e461241fb897207ec314862b122907ee25c81fb11a108be27a83b683f71894467418b831607ec4ac406580ca1a12115ca1b04c505c60af8171179d08a62a18570844b08945818161174108960af816b15a908665c0817717b1005600a8406829b00540a641e5802a07920efc01503bd06fe00a81be840f00544c1418f802a063a019c015006507a600a82aa83cf005458f41db802a09220cfc0150549067600a829c833700540cd4173802a08ea0b4c0150469057600a822e81af005406b412f802a08aa096c015045104ae00a82248253005410c4095802a081a02cc01503b5008600a8020803f145c686401584d6007c02c819f071e02543bb815d002a05a41bf84a31a1a1dbc3a3812f056a1d740998769025604a45c78b81175a059417b8ba1025a1db20b4c4a3002a168453f859e803f01e400f415d8206007a04ac059025604a40ae80e70a2e067c1c7812f0f5e025417d817302d209e43af4173802a067c251847514fe15040f4416980b22fc402c82ad09122fba0aec109003d04b623a85410aea180c247409583ee1d3a00fc059033e0e3c3a7826b02d20164094812b0dde145c00f833b025e067c1c782b5035e02ec04b809504da180c143833d04ba05cc19482e5055a1a843a084850c71) (ReplayFast.packedGroup 6 0x14a408388aa81eb00d407a862b121903d6464803580760bec01a828905ce059c07a8629069a12944528113095207fc15382ea82270b540d240f582ce0b9c1448863165e128c38a80f50fc20b7425481dd0cd6067462a8113033d03d60ff80f5026d059e17388b90c5223f207ac2890b520bc406c851700f208ec3a4841106e500d601d82fb01ea00d409f816703f506960f982750385059e250829305760b3416e847b05b6061c0f981dd034a19ac2948c5507f2124408f859d012e116201ac0f500760bec0b3803503f5059e0b3829303f5059e0fd89ff027e0b34467847b1182116c216866b0cda315437581671496122a07ac8010c56202a01dc0f5035a00ec0e882b58c52243a0e8c03b095906b607a81ad0c5618a43d9890a835b03d446286250f66231a07ac38105f61ecc1c8886305c618a415a80f5042612a40e880970e62153c0ce81ad0e29074616e847b023e19ec347834d03a22292171c391056a03d410982e30f6612a416e847b023e19ec347834d03a22262171c09705c507460c381f103a10e463d981fa87031ecc25142f3879611fc193807906da0c2c076838101420ed2169c32700f20bcc1b680a301420b4a186c47f15a50bee15c884a85c70a2443184970e610b3e072822685730ae4314885a857309fc167878d05710b4e1848020859f0b3c33f82b8859f09fc3fd82b908f60a2416685a309da037c23a852910de1f4440a886710ca2184083c087077e041a15cc16f10b109fe435862b10b509de3c684ae84e71e9c2138425115d090e3c486d2843f24b411b4215883e109445441d386f2074c171870f048601942b74213812615144f882a082db0b2c0b641d38aba0de41c8819d025a0c3449141b3857207cc49241ad83f609b41428341114a136435041858b0e0bea0b7c62910d905b614485a9078606b4304860f0412142c2eb41458c522252095c0930a8a06cc15040af85ae046a012c891119a010c0ff8845026607f410981fb04f202bc1de827903de07fc0fe8845026604ac057856d0a9e21a40c389c1004a05140e9868f0d4a0d02012c1fd04f2010c0ff8845026602bc109812b004a135c0c281fb050e246a057c02503fe010c0fe82130256135c00181fb0a2e23ac1a68287030a02ba095c04303fe21140fe8869030e207c0f7852903461a1c234402583fe00942da856b042a07f402181fb1122211428b813302da000c5d2816f017202be568812b06b20dec10c4025842a07f40ff804303f622444228133042605b4012878b015e265400d416d84f22332012c04303fe07f410982151122211409981fb069a087c12789e7027614941ba856d002205b4378802502dd087e48d8ba315a2000c1bd835b06e623aa0a6c1d90299085602181fb03fe07f414382139122233442289130c222024087821280c7018c1db416f906623a429788d682db05bc10a816d03062b9a10acbe702d62c6a0ecc1d9088e12ca0ecc34b06ae0d64587416f98522c1c0b78bdc829b299458a412b95a20d0c5ce40918e420852021c8cd012209fc0488273029a02442a181ff0fe60aec48888f9114211b4095827700860b3c0988081142619bc32d80db0b0e135410f81d9112109fe13980910f1a062c448827f11f10536048814d04e7024c2a58475062d053647c812b029a024604882cd0b7a0b4a0ecc5710b3a05a20d8c14b014a07620a7c0a5029d04560fe85610361024608a8091105609cc53f826b087509ce048882b04e620e2048c11509b6137c00fc54108ea123c2ca8a7f0a8e25fc373819d0122007c2b644df90fa09cc44344db822a136c53f82d289bb07cc08d44db920623344e087f3097b07dc08d42d3919a09cc47c4115908a04544484223830e04cc0f884b6822b088c1698541022a07f425e411592221fcc08a886889af093c2b144bd88e6123c2b885ab0b3605a213dc133171d06163c58184822b043415f88cd05a607cc13d8341022a1a8a235c2c5034911a63518340844722443f989110446240a1a2c47f022304440df42d3919a0b4c47c4115868a0452135c1fd08ea15042a3826b091d10ee40e88130f9620fc16a84da846721a40a388a080df11a410287290466030c2c3806e84471634064895f18d2088a1f0c5e317310c3e18783a0842721a40e588a0822b19b452c81150876084a095c27304fe07fc2a180db0ae215742ac812b11210a4e2a181ff08d6036a13fc2730fe62024066847305ae21a426d890284e709fc13982d305260f8444884bd05ce24221f0c4b50fa50a4e42282930fe50b4e42282730fe62284169827712210b4e45082d313d50d5616b82ae84e709fc1aa84af11220f84422414f83fa053c2b0827287c307f41438267095e0a4c3e587ed0fa604cc0fb8279170e191412d865516c62fac1f08bf686ab1fcc4e0884506aa2442149c9c1055d09fe434827f09ae0a4a26cc68b07f50a4e42288910fe6136414980de89b321143f981f311420b5448882770385135e422821104fe0b540f984d70fe509fe3f984d9108a224415d82d503ba19b425786a304fe244226cc4d91089136e0fa811a89b30b541574267850e25ec133898489af21c40e1430181460082007c699001d046e15d83008203046c368810089a701c401044d1819e0354010427f83ea09fc17244cd92ee22420c6c18d11d9132e04b894c897b))) (q (ReplayFast.packedGroup 6 0xbec07d8071022a19c43448121010202340d980330ec904861748724822b11946298a590186020417482368217158408a80a5146503ee05c809f083e12a400781fb094a119409b8289010a128c16b82b504220aec23c82fb01f619ac3388c550d12047c04b813081f707dc16b828908ca314c52c80c3010202ec085816517de289c0bf40b9813e12a40078629028623f40fd84a508ca04dc144808509460ad405c821103fa0bec0c381ef05ae11941448085083e0aec23c81570cd619c43368c550d121bac6288495023e122c06e88a5012e02dc09081a305ce1a4450d860f041a03ea0abc21103fa0bec0c381ef05ae11941448085083e0aec23c83fd18a629640618081024202c424581610dd61a1c0d1414383f604dc14484a5030a077209bc00f0c5207ec44a8143026e07fc09588fd0946055c15a851700f2162c21c8373081a13ec0b981e90b72171c0ac88a482af0b5c252862908ca07ec21283bf044e03944528287046904de0fd8143001e18a444a84a5057611941fe84a9049e23f417582b5084a01fc1bc813702dd050e0078629112a129423281fb013e103c20f83c9019219bc36783e505ea050c09588fd05ee0e0415a4143813e12940078629112a12a425182d70979003e0fd83fd0286003c0a0c0170f4605b412d400f83f6050c1448141094a119404f80850426003a042c3c9083e145c03c886f06e618341ba8587063616e417a82430811003e0a1814103f6003c0fe856104fa02944b182a700761c840cd83b8801f027c20f84a50a9212a40fd81430512084425185d9021a11e417d8305038e19ac3388c550d12125408e811f01c2038c04b809902ae04c40f880b314522cd45f88125010a003a098c1fb0176020414481f1096204c44fc4157817207bc251830508f212940e3866b18aa047c04b86710d12055c254814304220bec0c3809f083e152415a81fb0512050423280b70242068c17386910432183c30487c90b8e03ea0e3c4a3094a05040a1809f095215242328a590102045c0618157060a0ad40fd82890242042c174819f046d042e144810a82430a2405c810b8792107c23c810b01ba047409086770cf216e41dd86430c120acc2c3833707c5055e0a1821105f6128c182809f083e12942a481fb051211e40ab41a382620d7c4b781a282c308dc0b0833b1465003e007828082af119424586eb0cda045c061822701ba055c05c810a82870504252846503f60ff443f812b058612a415b809f05d60ad4212807f06f2216c09bc187028619c43448137007e09ea09bc1ef0266068c05b8136828707ec17581c7025629cc52c80c30102091c36e8143026607c45c7856b01721a4c12a81c0856f21fc15b84a4828312940fd88b902820a240e4809f083e06140ee84a903fe01040e6c51700f20c4a020c09f056a01041df883083930a241cf41858cda1bac33786cf094a11940fd8479083e0f2424583bf056a145c03c886f030a0dd20a0c4a503f621fc12781ff056e027c0e48489084a0ad428b80790b1612ec1b9840d06ea13ec0f4830b02ba050464381ae83931294251887f056e027c12782c308f205d40fd81ff060a216c04584bb02ae0efc15a851700f2162c1b9840d071e06741d8832b03d2160c2c086e1017604a406b867482af119424586e90dd63154336811f0232025c0408c0b017607340e480710aba055c5f142b7883e0f2403b858f11a1093e252846503f611e425481dd0cda1bac15b8489084a0ad428b807906ea093c53d42b783f6122c1df82b50a2e01e41ba824f03a1071e1868a7a83531254072810f056e06a41378201038d0b6620f81d085a72344308885b13722262009c01305a503b642d82d91131004e00980ec82eb1584052817505be09f21dac5451386084a114c1ff04510c06045830081db0f4c07640fb8a2203ea160c2c111a50e4616284b6848f0044123428f8a7a0a3a186c12b13790c1616b830485e3028c186418d88f6262a01ac2110069022e045818c838f0b640e342478026091a03fc0a500fd04ee09d8cd30c8a0bc202dc133111900c606e80f1006211ec02d438180f225520e8c0790a2e07441b9437d80f2145c1ba824f06e621ec20f81d08643321c37741d183a20c840e0430585ba216a0b3c0a10146059c06b8305079e31fa0e8c51706260a1c0e841f980f20c143c284710a8207e4246407f80fe254408a8561075e112c1db825512920cac06b40b584f202d2190c1fd06f506b60d6882712be205a0d6c1dd035a22cc0648876861f19b40ee88f485e30c2c1fb865500890bae03c832084f707c413d42e786f20cec1f7814b07410b8e420841f10850ab616685a309da110c24886070cba0ab216ac7ad130d075e28b80790e5500762e6801c8323321c0eb84f706e505fe0bf8c0d02fa2c5a04fc8c10c52241a03fc191013e0df4046807e856b22c431488f0854f169c2cc8169007507461b98375190e096c4f241ad858a119408b41a5893e126c2eb419f8b320cec01d416788e20de405180a1037e0c3c01041378a521b72089c19d007503ee28585690ad603ec02c410780ea134a07ac1bf11d900ee2b885730a1604b201ac2fb007600d407a810702260ad416685a30f1a1244294884303da1fc2089c03b006a23da083c7fd116a11ec2568289059a168c3c6867f092221bc41487db1176) (q (ReplayFast.packedGroup 6 0x132c08f4033803207ec00788c9006600fe23a861312fe0de417883448067003c00c81fb006621fc01ac035014a15840d84033801e006409f88c903f600cc3f0803f165e0bcc458842f024100fe3f088c1087e088412e8899078e10f40788499037222c2019c019119d00a604b80dd079611cc4a684850c8e123a00cc019006600fc00c8029001e12d4447403f803200cc00c802904d6062c020800f11ee210c3f881f7055e04cc14583908053003c01f802880830064019800f119100fe00c803384fa0ef412680f10cca173428b844d05a9007e05283ae803301041a680190c52007c01982fb10da213c3e8837101b6080413789a710cd00ce020801f03fe00641a68067045218a445281f5028e2f442448bce803f0064020834d14d6003c01a803f05f600cc41087d510e607cc13a81c3003e222201fc01900820d34314803f102a21b442787d106e2080413781330582219a01fc041003200fc25487f90f9a0dc40fa80af108100fe00c8041069a003c01a806714d600fc1b881f304f201444f5811b003e23d2028c27906821a84329868b18aa1f1c3eb847b18a2047c10083fb0556092a01fc1f30c5222942528051028e04cc086803f13b6072a028c4a50236027a00cc0510452014400f800f006a21fc020834d00a20dc402d880f0f9e213400c885280b720bc45c818703e204cc1c887e080a301040078035006601440ff812b11721294597847f089e12ec15a83bf026a027c017841b095617144d5822480a301041a6889910b6003c01a803301da12a402884a5021a2cbc25182d30cee1a3408f80970e62153c1fd4051801e00d401984a910b601041a680ed1172129408681a711a101060078041003e00a2020c00f005200d40208481111e23dc3f882af0452210a020c00f005200d442a88b50fb608a443d8829057e088a014c2ed121d0066099820104e20b0200ac29714a9003e00780150f66006433f87e708f20ff4014862b094224144f483c900b619fc31589050f6604fc166811503ba23bc33680790dd6122c0288041092211042228529130e07b413f4029801e00543d980190cfe1f9c23c83fd11821b143f083c90052016e14982da805319fc46087b3027e0b1408a808703ba22c4338866d00f21a24375848b005201460ee866f0d9e19ac08685870b3a16b41f182ef033a0bd41c482910f0a11ac097805080530b342768491088211142948987164e09fa00cc00f002a006406f85290f1a168c13b867f0f661f9c014828910de0ab41fe805b084a0ff402d85b90216120404288f5113e048c402408588f20efc08a8823059e1fe202dc83511b607b408582b880531e342d187b30cfe11e446088b9105e107c144886f022a22c200cc00f002a168c13b867f0f661f9c23c87ef0fd61f5c20f828910de1f941df848b0dd2315424a87c6802b003c01480150a8202ac19e40158052003c00c8015094211cc09f808d0b36033416d862b08f20214212805b11dd023606682db0c560102042c473019a0b6c315811511de01042cd805b80b614a409781ed092621aa02dc5ab0b3606742398c770ada0a64286852701290106276848f052a0a642948b2903da21aa014c019002a1284232862b1126003c23c83fd120a27a420583c906920324335866f0cda161c36786eb01b60f9424582db067a1194086813f070a18dc14682ae802b00a4007847312f6168429d80150a6a010403c886f062203ec02c4041811a00a6007801f001e08a400c804107fa00a428b807906ea06540e88489083e0b8c02d8002805300a4212841f11c100a6114847907fa021401483bf11ea20ec444810b08c21374432402988ca0ff446d88e1110a20d41e4802902160e240f68860810b119424586eb0cda314c2038085111204544104085826a0c3c42040418faa007c3f783c9083e117c23c87eb00821f9428b8079010a0dcc1ba8287190e06540e0404188be0efc17b848b0dd60eec1f283e30436000c0ca8c328033003c0208473019a02e400c84890201006605c800f008204c40fc80790fc211cc06682db027e021c43f813b02662cb456a8019016e2e3c4f2817d030206445d08bc304b2325c0a7859b0e4d04c6007804101721f8423c83fd04e622c4090c473019a0b6c08a813f0a82123c055c59b0b5616f414c897f071a067429380ab0ada08bc04a411588ca077a080c87f05b604cc001813d13ce126c24e82488173003c020847307fa16841338015017201e443783110bae03ee1e6810507e902e6020808d801e00541d3829b12f614d429d82670b4229fc23983fd0c8e112c22983cd03ce1e6c1d94041801e0ff402084750a82123c2c3808d0d8a23043f083c901710236007801f0083003c1fe80410d8a23041e487e1011a0b6c06d8587017301dc43f408d80821f84460813f010e21fc08088ce8083104c00783fd0082145c03c822906ea0bd40ca808d035a19bc36780b9083e0f24152837c817321e441381330d820742046c2d90fb10106209800f0fc208a410a847907fa06b4338866d0d121bac245810b00820efc45c4041914e209443a8851058a0682014c0c90052119a019c14510fd003e0fd83fd026e05040fd81370512003c314809f083e00cc0ff81cd0426010447e403383f604dc0078629013e12a40a188fd094a119414480850172067c10883fd0216) (ReplayFast.packedGroup 6 0x22c061810309a2035400580a30632002403587c902a20edc361818f067600fa003c08703f6001c01280010026010a003c005000e03b405c846d01b6021c03b802508ee04742c7895f019219bc339800b0d9e1cbc1f4899b079214a408a85710aea07ec2ae85110041001e0128001000a021c00381fb0026120c25d84770043063c23f808b0c2a17141e889a5072e03bc083812903ca090405d4013897600bc11284ab031d0006000804305120232000c1ff01fe0414084847f00260004010832f066215c41d880bb02520f4c58e80f3082e083c22885d2804311fc0a984150c6a0f4c1e8830102720672000c00108fe14a429f8539036e06d40d580230176008420a84190c6a0f441b5825118c9008623f832f064e0ec40b983d1082e273c2b9401381fe041408480050042004c01d853f0aca18d420e820a807706f4054808f02a60cc401d8128804311fc1ca802108a206f41cb8419066204a2010c1db072605ca009c72b0aea021c00981e100b602bc06f86270139004e23f808b0176004c0628b1d0042011433e86cb076215ca01dc3d3163a030414b81ba80270a5c3f44005876a00140ff8093011601e400980bb000e00ea002c1470116024c0ff8061076a059c04280a3014a01f41658a6f010e0c2418382b1004202240008091047603ac04c869b05c20b2c3a5800507be014a04cc09303fe021c165807d002e07ea048c28301fe274c221831705c20a7a044c23904620a2407f85b107aa274a042c08b012607fc0568061817603f408380d113a6034c22186c300c2320a03ec08b01aa033c08383010175018e03c8071020e0344378403b807615144e1403b814602940a081010142025c0a382a1023a021c03b80b9059211bc05a82dd0c22065c1c180fb06be31ac00980bd022a11f41e484bf0cee19ec33686330d1e045c08c807d018e0224328832d06fe147c0c4814903a9005e10482890e2d002e019800b0076025403180ab05ea021c0fd838100820bdc08d80170326001a031c03b00e602ac440866d0d460aec17a808700c607ec1c0801700820bdc08d406385ae018c04f81f505c900ee17a808700ee03b4231803b023a0bdc06f8079010e25540fd403b810e01dc05c88810ce61cbc3358c5505920bd404282a30c36033429481ff007607ec04883f68077021c08281fb03fe00ec048c5a50b2e0e3201dc6090c1e00ec2798511031d02162c3808700ee02e444086710d1219ac62a82f50c3202142b080a502961c841f84085810e01dc05c82c9016a02140938b270199021605a82dd0116021404c8115008612fc06c80970121026659080d707ed02160ff80870ab215740fd801707ee12ec02181050449002e019800b00e7021c042400b85ea021c0a381fb012a11bc16488810cd619b43398c550d461cbc0058099006201cc29e853701c60dac0ae80e080e70bd404381fb0702010403382d7012a0b242ba83a30166170c0fb82e504da09e40b180350c32005c08d82f9033e20640398c0e81c714a42b2861b0b0e181204cc567153d002e00580308077171c2e281228017025404c88810cd6315404381fb001607f401d85c70b8a038609084950219026604382f5028e07ec23782c9110219b433986a30e5e02640fe85710a52186c2c3803105ae019c0fb899705c90266018800b85ea051c440866b18aa0b24308810f060a049433686a30cde1b3c237808703f60e040338041013e061c1a0800b00c6084400b811b05f205340c6810d1522047c24a83c901c2038c210809906ee0f9c2bd8202829b218c39880b10075018e04381fb000e0d340314123822a1254091401d803a0d320a3c0930a8a0e8a09fc5fd027d01ce1a78072828b09540c9837a801f003c1194025801e0092093c00f024d050e00781ce8283003c3e2413f801e0faa09ec00f102504ee007862c826f003c2184135801e10d2098c00f078904ae00784368247003c44b4121801e228208ec00f1179046e0078902822b003c461410d801e2422080c00f0ffd03ee007877481db003c45b40df801e22b206dc00f10f90336007882a8173003c3ee40b7801e0f0205ac00f10ad02be00788e88157003c47c409f801e21a204ec00f11cd01fe0b4824503d501de00788ca80b3185430b80588087003c4668007801e010c489800f1122003c04e807f004a010c04687f31212202447c89030792163c4e6807711421084143800711d501fe00780431226003c308809d004a023401a8909101223e417583b5061a01fc4228869016a06a414388a0813b003c0468043012a244c00789c108da0aec08680250c222244484880908fa0d5413c884502ea21a40d481f511420b9414386a10d462fc45f78c550cda047404e83ff070e18da04ac00f0fe502360fd8087801e010a042c00f1225019e007884480c7003c266405b829a076402d84b3069e30da02dc35b13a9014607480631909010600788ea807f171c1dc4035801e2242019c00f101100c600788cc800f145c1478006805306743984019815a006a007c00f003207ec019862b121a00fc0198019001e18ac48681fb027e1fd4020803108e6202c06682d705b607743358c5518a200a408f4031803200cc315800f008207ec01880351125010623d880a806300cc3158019001e243409f87f5120a257c3358c55093223bc40582d70062)))) (q (q (ReplayFast.packedGroup 6 0x288c00684c9040e004e01e80371a19001600784f5098a001428c400d801a02640308aea801b2bbc0208bfa800b000c002800f09ea1804301801915de2bec57c806115d600340f08579098213141038529004613d400980bb0aca0eac57b847f09ca011403d85bb0b0a2b2438e83d704361b3200cc4c5040e14a401184f5013201045fd81e1002611fc0228585028a06ba009c065017500361fe840500d22b2a002c00d0009003e0078aef011e300a007c08901322bb2002c109000a336c279800f011e178c604400f800a336c27985e315f5001600284c907b2003c0478af90bbe2bea007cc070bbe3022006c5d909ea0bfc66d8109000b001402085ed180100162f68af880072e3c0078acf00061764002807d011e01045c88b8b05fe2e22002c005001e2b3c0258b6900de003c567804d16ee013c5c5850300962da400185d9171e17d42f48b97191a2e62002c003171e0f840078acf000a00345c880030026003c5678b8f06c62e2400c8b9705520f6c3578c8b018900660068b91098e003c5678363171200ac00180130bb22e3c01883d7018a1b7c327870c801b000c28389b28007003c5678019170e000c0c18b908007003c567800d16d2012c5c780031732121c0a18b8b004a03041b186df1712193c015870c800700645c3800f159e2e3c0b58b770006023c0208b8b17122a8c17f4003801e2b3c00c8b8702d62ddc2798b8f07da277400d802106c6321c1bd8b890006097c0158029172e131c2be824500fe0c0c1eb8039071602a4592401b971e003c56785ff172e00a400d8b8880432e3c0078acf001a2da40258b8b080600ca00cc00f159e2e3c010800d16d204145ac80bf001e2b3c013801917162e3c02483631712000c01483dd016e00e436c86db07120e2c32f87330196206c09d4049801e00645c5800d16d2012402e84868093003c567810516b200645c5800d16d22e3c06086d70cc6283c11e8320801b003c5678005171e003c567800d17120104001802b00b22c941c5804900ae1c32024c00f159e012459f804d06c22dda02cc00d171201640078acf00562e3c020870d009202a459f4059971e003c567800d171201043258c8b00b202da02bc6490c7a028a006c00d1722003c567801b004b003c5678b8f00430264001401b86c600160028b8a801b003c5678b8f0a0e1bbc0c18261170e2e640068143171500660078005159d003e010800f06ca2e2c1b48b9109c200645c7801b170e17f4039401b804a0084007836517160da400c805700d9003e010800f00360d9c4d9401b801e2e2c00d8b8f09d613bc5cc8b770aa21aaa02cc3dd00b1006e5c5801b0d76322c5c4801900422e3c04083dd0189003e5c4801900422e3c0488b8b001e01ce00d80730d75006e00c80af0041003e0108b8901222e2c07e800f129a006a048c02106ce2e445c7810302122d6409f8b8680e7322c060401987fa006201cc0b718da02e2010cb8f00422e2c04480028043000c5c783ed13ba01840358b8900722e42009c9b3171e024c01083671716100c0094021971e00845cc84870bd201bc5b44021971e024c0398acf000a2e2c1b18021171101ce5c78b910bca2e645c88acf00e62b3c0028b8b00bb0174377408182062d62039c183170d00865c7804100060ff411f8b9705521ab431e80bc800b2e3c0478b8f004200142018b6904c22ddc0b5806f81fe2e1a02cc0f716b1009607f8b68800b013c0028b87171e17ec0194005804200945c4804f171e01b4300800507ae0162036cb8f172226cc27080c10dc602ca002cb8f000a00c45cb85ed006700cc0604059818a00ce36b8cad014900c60438c7880432e3c0108b9880530f6c1548c6d016d009618d806d05ea0db2010c5e30285004e07e8b68801f139c2778b9504a62dda005c087006201bc039812104ea07f4007800100ce020404680250512002c055852f00b20f5c010859117aa307410b8154801700c40378073024207f4000800b002600a4086809108fa00ca048c09f0066039438384b880530094046828910c61c540588028810300040468025074a046a037c031004a02340fe809500160004039801300ce00cc04f801d074a0634086811b05a202ac000846f050a01bc3358a131102020406180910ace0cec10f406f850a315408f809700de15a419d860e812302c4037c3c9003a0a140fe8001076e0c6c1bd80c9012201bc06e829c80df0a1413482630b960a54199806f00221cb404d856c819301e41c083630651031e5e88bcd010a2f2a062c335026d030619a8134817b0cd409840b9866a0bf205bc335025502ce19a8322815f0cd418e40a5866a0c7a051c335016d01061a9804081430d44020409d869e010204cc3590081024e214804081231084020408f868e0102045c3430081022619f8040810b0ce4020407d86ba010203bc35b008101ae1ab8040807f081401f400788fe001a030c34b0081016e0fb81f50279016603c851707021e440fe837b0651014e2e28392808f14f4096805908b90116023812c807f0a14530403b834a1902017c0051a1900b61b7802d0081008617b8040802f11540894013857a0b1c066400b890200c2004c50b0a220162003c53d084604b2002c4c9099e15d2000c08703f6001c16580010e2a07fc0028017086500160038005039207fc0ba80010e2a) (q (ReplayFast.packedGroup 4 0x2b400f800109060bc4009837903ae11fc005800d003200240108083008a15c200cc00b003215bc1cc8046800f009400f800105e2004c1bc81d708fe002c00383b1003a003405d8021073a00242ba401d8762004c005810900561e2c00e402b81a2018c0df870905d2040c0e2400788fe002c4d28006804b075c241847f000209f4012805101d2078c361815a804b002c009802b021200c4291825b004a1122018c00301ce095c018803300c22fc40af8bd0806705c45f7403197d6057c5e5402b801a015400281af004f02644f2402380160874085401b8036057c063401d8046000a00ac47f01e202341f98287077a173402983950752113400a84170c12009c22b801d085500a63c78574803300640148a8d00fa24e2014c09900d6250200cc0191279009e0978c76804b009403080a1181900965fd806b17fd001656d80030dde057c574800515e1008e0338133006900861cd811080372fac5f6808517e1006654480771535005e3c585230076130a006c00d17fa302c04e8af08027016c05a81f10199001e0038016800b0014007800d0992081c00c809912520084009801a8043006404c8929001a13240028021001d006600684c9000a003c511801900431a140088d0d062a15c41d681d2803300140078019003702ec1d885708033) (ReplayFast.packedGroup 3 0x8aa00ac00f011a002400282850016004c5f78003002a0c94574837b02f62fb45f985170115005600a800f011a002400282850016004c5f7807900ea00bc5f5806117e1005600783a50119003e0048005011a0d34021400984fa023400a8022800f003c578808b1809001604381fb000e0004005827d00261f2400481af0dde145c0138004801309f40008013000e002c12d83810019001e0008007001209f43e4801300f2042400580310212005a004c07100f201d408480070002010c1d280090676005c11b8691019e03d4268400980160024253849b022500261bc8333105a22fc05381990741001e01280070e62))) (q (ReplayFast.packedGroup 2 0x1c57984011551001e004801906f6004c0058003002a05dc0468517002e001c57740198012004c0058003002a057c0bb800f011a001414280e715b6005e00480130016000c007808d000a0a1410285170a1608b455480170bfe099400c8295007d0066007808d0012001414280130016006a00bc23701f2) (q (ReplayFast.packedGroup 1 0x4c0058003000e0034014889a801b096c28b85230019001e12d837b000e00b43968011192d001e02f84c280070024009800b000600540bc81770032) (ReplayFast.packedGroup 0 0x100120234002834d001e02340048005050a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21280 : (runProg 6 (evenMask 217) (s21280,get4 s21280 0) p21280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h103 h104 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5267 u63 63) u79 79) u96 96) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),(R Z6420 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z7649,Z2197,Z2197⟩,Z3087⟩,⟨⟨Z247,Z5608,Z247,Z247⟩,⟨(R Z1436 u12 12),Z6584,(R Z1436 u12 12),(R Z1436 u12 12)⟩,Z2440,Z3503⟩,⟨⟨(R u76 Z599 76),(R (R Z5842 u63 63) u127 127),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1736,(R Z6831 u104 104),Z1736,Z1736⟩,(R u113 Z2616 113),Z3813⟩,⟨⟨(R u20 Z1008 20),Z6096,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7494 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2933 113),(R (R (R Z4552 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5442 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1330,Z6460,Z1330,Z1330⟩,⟨Z2244,(R Z7698 u108 108),Z2244,Z2244⟩,(R Z3207 u128 128)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R (R Z5701 u63 63) u112 112) u127 127),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1490 93),(R Z6636 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2509 113),Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),Z6918,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2708 113),Z3855⟩,⟨⟨Z1116,Z6160,Z1116,Z1116⟩,⟨(R Z1972 u104 104),(R Z7515 u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2984,(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5493 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1368,Z6500,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R (R Z7797 u104 104) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327⟩,⟨⟨Z455,(R (R (R Z5737 u63 63) u96 96) u127 127),Z455,Z455⟩,⟨(R u29 Z1506 29),Z6704,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2531 49),Z3660⟩,⟨⟨(R Z933 u84 84),Z6006,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1824,Z7084,Z1824,Z1824⟩,(R u120 Z2774 120),(R Z4214 u79 79)⟩,⟨⟨Z1146,Z6242,Z1146,Z1146⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z7544 u104 104),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R Z3024 u63 63),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5550 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,Z6546,Z1406,Z1406⟩,(R u45 Z2331 45),Z3417⟩,⟨⟨Z525,(R (R Z5773 u63 63) u127 127),Z525,Z525⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6810 u104 104),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u49 Z2578 49),Z3733⟩,⟨⟨(R u20 Z992 20),Z6056,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1843,(R Z7208 u108 108),Z1843,Z1843⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z1192,Z6358,Z1192,Z1192⟩,⟨Z2156,(R Z7598 u108 108),Z2156,Z2156⟩,(R u64 Z3057 64),(R (R (R (R Z5147 u63 63) u78 78) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5306 u63 63) u79 79) u112 112) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1287 93),Z6428,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,Z7658,Z2210,Z2210⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R Z270 u8 8),(R (R Z5624 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u76 Z1455 76),(R (R Z6602 u104 104) u108 108),(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u64 Z2452 64),Z3531⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5856 u63 63) u112 112) u127 127),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1751,Z6839,Z1751,Z1751⟩,(R Z2649 u56 56),Z3822⟩,⟨⟨(R u29 Z1057 29),Z6120,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z7502,Z1936,Z1936⟩,Z2947,Z4562⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5458 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1347,(R Z6467 u108 108),Z1347,Z1347⟩,⟨Z2250,Z7718,Z2250,Z2250⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5710 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1494 93),Z6654,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2513 113),Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5982,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1797 103),Z6950,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2734,Z3866⟩,⟨⟨Z1122,Z6192,Z1122,Z1122⟩,⟨(R Z1976 u104 104),Z7522,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2988,Z4668⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5508 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1381,Z6512,Z1381,Z1381⟩,⟨(R u109 Z2317 109),Z7835,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3353⟩,⟨⟨Z478,(R (R (R Z5742 u63 63) u96 96) u127 127),Z478,Z478⟩,⟨(R u29 Z1510 29),Z6752,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2551 113),Z3690⟩,⟨⟨(R u20 Z942 20),Z6014,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1828,(R Z7088 u108 108),Z1828,Z1828⟩,Z2778,Z4334⟩,⟨⟨Z1154,Z6260,Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z7567,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3033,(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5580 u63 63) u112 112) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,Z6556,Z1410,Z1410⟩,(R u45 Z2336 45),Z3430⟩,⟨⟨(R Z536 u12 12),(R Z5781 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6818,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2588 49),Z3758⟩,⟨⟨(R u20 Z996 20),Z6068,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1860,Z7308,Z1860,Z1860⟩,(R u120 Z2873 120),(R Z4514 u96 96)⟩,⟨⟨Z1197,(R Z6374 u108 108),Z1197,Z1197⟩,⟨Z2161,Z7625,Z2161,Z2161⟩,Z3062,(R (R Z5160 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5422,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1307,Z6436,Z1307,Z1307⟩,⟨Z2235,(R Z7667 u108 108),Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5646 u63 63) u112 112) u127 127),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1481 29),(R Z6610 u104 104),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u49 Z2492 49),Z3560⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5867 u63 63) u112 112) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1759,(R Z6848 u104 104),Z1759,Z1759⟩,(R u120 Z2665 120),Z3830⟩,⟨⟨(R u93 Z1082 93),Z6132,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,Z7506,Z1947,Z1947⟩,Z2967,Z4579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1354,Z6476,Z1354,Z1354⟩,⟨(R Z2264 u12 12),Z7735,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3318⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R (R Z5716 u63 63) u96 96) u127 127),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1498 93),Z6662,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2522,Z3639⟩,⟨⟨Z883,Z5990,Z883,Z883⟩,⟨(R u103 Z1809 103),Z6959,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2755 u56 56),Z3881⟩,⟨⟨Z1134,(R Z6208 u108 108),Z1134,Z1134⟩,⟨(R u103 Z2022 103),(R Z7531 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2993,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5532 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1390,Z6524,Z1390,Z1390⟩,(R u109 Z2321 109),Z3372⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5752 u63 63) u96 96) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1553,Z6795,Z1553,Z1553⟩,(R u113 Z2555 113),Z3715⟩,⟨⟨Z982,Z6022,Z982,Z982⟩,⟨Z1832,(R (R Z7145 u104 104) u108 108),Z1832,Z1832⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z1169,Z6272,Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R Z7571 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3046 u127 127),(R (R (R Z5114 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5593 u112 112),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u20 Z1415 20),Z6564,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2360 109),Z3455⟩,⟨⟨(R u76 Z548 76),(R (R Z5788 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6822 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨(R u20 Z1000 20),(R Z6076 u108 108),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1868 u108 108),(R Z7313 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R Z4528 u96 96)⟩,⟨⟨(R u20 Z1202 20),Z6402,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2183 u108 108),(R Z7636 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3066,(R (R (R Z5182 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5434,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1323,Z6452,Z1323,Z1323⟩,⟨(R Z2239 u108 108),(R Z7690 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 Z3169 64)⟩,⟨⟨Z314,(R (R (R Z5662 u63 63) u96 96) u127 127),Z314,Z314⟩,⟨(R u93 Z1486 93),(R Z6624 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2505 49),Z3585⟩,⟨⟨(R Z695 u16 16),Z5956,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1763,(R Z6863 u108 108),Z1763,Z1763⟩,(R Z2678 u84 84),Z3848⟩,⟨⟨Z1107,Z6148,Z1107,Z1107⟩,⟨Z1967,Z7510,Z1967,Z1967⟩,Z2976,(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5476 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,Z6484,Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z7761,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3323⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1502 29),Z6676,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2526 49),Z3645⟩,⟨⟨Z928,(R Z5998 u104 104),Z928,Z928⟩,⟨Z1820,Z7039,Z1820,Z1820⟩,(R u120 Z2764 120),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1142,Z6222,Z1142,Z1142⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7540 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2999,(R (R (R Z4708 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5540 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,(R Z6538 u104 104),Z1395,Z1395⟩,(R u109 Z2325 109),Z3385⟩,⟨⟨(R u76 Z501 76),Z5759,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1564 29),Z6801,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2574,Z3726⟩,⟨⟨(R Z986 u84 84),Z6046,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1836,Z7203,Z1836,Z1836⟩,(R u120 (R u103 Z2816 103) 120),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z1179,Z6350,Z1179,Z1179⟩,⟨Z2140,(R Z7581 u108 108),Z2140,Z2140⟩,Z3052,(R (R Z5141 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),(R Z5601 u96 96),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u20 Z1424 20),(R Z6576 u108 108),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2383 45),Z3463⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5810 u63 63) u112 112) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1727,Z6826,Z1727,Z1727⟩,(R u113 Z2612 113),Z3795⟩,⟨⟨(R u20 Z1004 20),Z6084,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7490,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u49 Z2895 49),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R u72 Z1230 72),Z6410,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2187,Z7643,Z2187,Z2187⟩,(R u64 Z3070 64),(R (R (R Z5221 u63 63) u79 79) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5274 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1278,(R Z6422 u108 108),Z1278,Z1278⟩,⟨Z2198,(R Z7652 u104 104),Z2198,Z2198⟩,Z3093⟩,⟨⟨Z255,Z5614,Z255,Z255⟩,⟨(R u76 Z1442 76),Z6588,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u64 Z2441 64),Z3506⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1737,(R Z6832 u108 108),Z1737,Z1737⟩,(R u113 Z2617 113),Z3816⟩,⟨⟨(R u20 Z1009 20),Z6102,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1924,Z7495,Z1924,Z1924⟩,(R u113 Z2934 113),Z4553⟩⟩,⟨⟨⟨Z35,(R (R Z5453 u63 63) u127 127),Z35,Z35⟩,⟨Z1333,(R Z6462 u104 104),Z1333,Z1333⟩,⟨Z2245,Z7699,Z2245,Z2245⟩,(R Z3208 u128 128)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5706 u63 63) u127 127),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1491 93),(R Z6642 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2510 113),Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5974,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,Z6946,Z1789,Z1789⟩,(R u113 Z2719 113),Z3856⟩,⟨⟨Z1117,Z6170,Z1117,Z1117⟩,⟨(R Z1973 u104 104),Z7516,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2985,Z4649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5498 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,(R Z6504 u104 104),Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R (R Z7799 u104 104) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3333⟩,⟨⟨Z459,(R (R Z5738 u96 96) u112 112),Z459,Z459⟩,⟨(R u29 Z1507 29),Z6717,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2532 49),Z3661⟩,⟨⟨Z934,Z6008,Z934,Z934⟩,⟨Z1825,Z7085,Z1825,Z1825⟩,(R u120 Z2775 120),(R Z4218 u79 79)⟩,⟨⟨Z1147,Z6246,Z1147,Z1147⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z7546 u108 108),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R Z3025 u63 63),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5552,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,Z6548,Z1407,Z1407⟩,(R u45 Z2332 45),Z3422⟩,⟨⟨Z530,(R Z5774 u112 112),Z530,Z530⟩,⟨(R u64 Z1624 64),(R Z6811 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u49 Z2579 49),Z3735⟩,⟨⟨(R u20 Z993 20),Z6058,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1847,Z7227,Z1847,Z1847⟩,(R u103 Z2832 103),(R Z4470 u96 96)⟩,⟨⟨Z1193,Z6362,Z1193,Z1193⟩,⟨Z2157,(R (R Z7605 u104 104) u108 108),Z2157,Z2157⟩,(R u64 Z3058 64),(R Z5148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5311 u63 63) u79 79) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1292 93),Z6430,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,(R (R Z7660 u104 104) u108 108),Z2211,Z2211⟩,(R Z3102 u108 108)⟩,⟨⟨(R u72 Z276 72),Z5635,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1474 29),(R (R Z6604 u104 104) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2457 u16 16),Z3536⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5860,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1753,(R Z6840 u104 104),Z1753,Z1753⟩,(R u120 Z2659 120),Z3823⟩,⟨⟨(R u93 Z1070 93),Z6122,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z7503,Z1937,Z1937⟩,Z2952,Z4565⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5459 u96 96) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1348,Z6470,Z1348,Z1348⟩,⟨Z2253,Z7725,Z2253,Z2253⟩,(R u64 Z3283 64)⟩,⟨⟨(R u72 Z382 72),(R Z5711 u96 96),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1495 93),Z6656,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2515 113),Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5984,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1798 103),(R Z6951 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2742,Z3868⟩,⟨⟨Z1128,Z6194,Z1128,Z1128⟩,⟨(R u103 Z2016 103),(R Z7523 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2989,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5520 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1382,Z6514,Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z7844,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3355⟩,⟨⟨(R Z481 u12 12),(R (R Z5745 u96 96) u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1531 93),Z6767,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2552 113),Z3691⟩,⟨⟨Z962,Z6016,Z962,Z962⟩,⟨Z1829,Z7089,Z1829,Z1829⟩,Z2780,Z4336⟩,⟨⟨Z1155,(R Z6264 u104 104),Z1155,Z1155⟩,⟨(R u109 Z2110 109),Z7568,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3034,(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5585 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,Z6558,Z1411,Z1411⟩,(R u45 Z2337 45),Z3451⟩,⟨⟨(R u76 Z541 76),(R (R (R Z5782 u63 63) u112 112) u127 127),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6819,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2589 49),Z3759⟩,⟨⟨(R u20 Z997 20),(R Z6070 u104 104),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7309,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u120 Z2879 120),(R Z4516 u96 96)⟩,⟨⟨Z1198,Z6378,Z1198,Z1198⟩,⟨Z2171,Z7633,Z2171,Z2171⟩,(R u64 Z3063 64),(R (R (R Z5164 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5426 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1315,Z6438,Z1315,Z1315⟩,⟨(R Z2236 u108 108),Z7680,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z289 72),(R (R Z5651 u63 63) u127 127),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1483 29),(R Z6612 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2496 49),Z3566⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5868 u63 63) u112 112) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1760,(R Z6849 u108 108),Z1760,Z1760⟩,(R u120 Z2666 120),Z3842⟩,⟨⟨(R u93 Z1083 93),(R Z6140 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,Z7507,Z1949,Z1949⟩,Z2970,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5468 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,Z6478,Z1355,Z1355⟩,⟨(R Z2266 u12 12),(R (R Z7741 u104 104) u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3319⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5718 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1499 93),Z6664,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2523 49),Z3641⟩,⟨⟨(R u20 Z894 20),Z5992,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1815,(R Z6963 u104 104),Z1815,Z1815⟩,(R Z2757 u56 56),Z3889⟩,⟨⟨Z1138,Z6210,Z1138,Z1138⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7532 u108 108),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2994,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5535 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1391,Z6528,Z1391,Z1391⟩,(R u109 Z2322 109),Z3373⟩,⟨⟨Z495,Z5754,Z495,Z495⟩,⟨(R u29 Z1554 29),(R Z6798 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2556 113),Z3718⟩,⟨⟨(R Z983 u84 84),Z6032,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1833,Z7165,Z1833,Z1833⟩,(R (R Z2809 u56 56) u63 63),(R Z4378 u96 96)⟩,⟨⟨Z1170,Z6274,Z1170,Z1170⟩,⟨(R u109 Z2122 109),Z7572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3047 u127 127),(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5597 u63 63) u127 127),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1417,(R Z6570 u104 104),Z1417,Z1417⟩,(R u109 Z2361 109),Z3458⟩,⟨⟨Z554,Z5800,Z554,Z554⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6823,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z3773⟩,⟨⟨(R u20 Z1001 20),Z6078,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7314,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R Z4532 u96 96)⟩,⟨⟨Z1203,Z6404,Z1203,Z1203⟩,⟨(R Z2184 u108 108),Z7637,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3067,(R (R (R (R Z5186 u63 63) u78 78) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1327,Z6454,Z1327,Z1327⟩,⟨(R Z2240 u108 108),Z7691,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3183⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5666,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1487 93),(R Z6630 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2506 113),Z3589⟩,⟨⟨Z696,Z5958,Z696,Z696⟩,⟨Z1765,Z6869,Z1765,Z1765⟩,Z2681,Z3850⟩,⟨⟨Z1108,Z6150,Z1108,Z1108⟩,⟨Z1968,Z7512,Z1968,Z1968⟩,Z2978,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5480 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1359,Z6486,Z1359,Z1359⟩,⟨(R u45 Z2300 45),(R (R Z7769 u104 104) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3324⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5732 u96 96),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1503 29),Z6680,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2527 49),Z3647⟩,⟨⟨(R Z930 u84 84),(R Z6000 u104 104),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1821,Z7054,Z1821,Z1821⟩,(R u120 Z2771 120),(R (R (R Z4186 u63 63) u78 78) u127 127)⟩,⟨⟨Z1143,Z6224,Z1143,Z1143⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7541 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z3020 u63 63),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1396,(R Z6540 u104 104),Z1396,Z1396⟩,(R u109 Z2326 109),Z3386⟩,⟨⟨(R Z510 u78 78),(R (R Z5760 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1565 29),Z6806,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2575,Z3727⟩,⟨⟨Z988,Z6050,Z988,Z988⟩,⟨Z1837,Z7204,Z1837,Z1837⟩,(R u120 Z2817 120),Z4422⟩,⟨⟨Z1180,Z6351,Z1180,Z1180⟩,⟨Z2150,Z7582,Z2150,Z2150⟩,(R u64 Z3053 64),(R (R Z5142 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5602 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1426,Z6578,Z1426,Z1426⟩,(R u45 Z2386 45),Z3464⟩,⟨⟨(R u76 Z594 76),(R (R Z5815 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1733,Z6827,Z1733,Z1733⟩,(R u113 Z2613 113),Z3797⟩,⟨⟨(R u20 Z1005 20),Z6090,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1905 109),Z7491,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2902 49),(R Z4544 u96 96)⟩,⟨⟨(R u120 Z1231 120),Z6412,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2188 u108 108),(R Z7644 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 Z3071 64),(R (R (R Z5234 u63 63) u79 79) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5284 u63 63) u79 79) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1281 93),(R Z6424 u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R Z7653 u108 108),Z2199,Z2199⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z264,(R (R Z5616 u63 63) u127 127),Z264,Z264⟩,⟨Z1443,Z6592,Z1443,Z1443⟩,(R u64 Z2443 64),Z3515⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5851 u63 63) u127 127),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1749,Z6833,Z1749,Z1749⟩,Z2626,Z3818⟩,⟨⟨(R u20 Z1013 20),Z6113,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1925,Z7499,Z1925,Z1925⟩,Z2942,Z4554⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5454 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1335,(R Z6464 u104 104),Z1335,Z1335⟩,⟨Z2247,(R (R Z7705 u104 104) u108 108),Z2247,Z2247⟩,(R u64 Z3276 64)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5707 u63 63) u127 127),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1492 93),(R Z6644 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2511 113),Z3617⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5978,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1791 u39 39),Z6947,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2720 113),Z3857⟩,⟨⟨Z1119,Z6182,Z1119,Z1119⟩,⟨(R Z1974 u104 104),Z7517,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2986,Z4661⟩⟩,⟨⟨⟨Z87,(R (R (R Z5502 u63 63) u112 112) u127 127),Z87,Z87⟩,⟨Z1370,(R Z6508 u108 108),Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R Z7810 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨Z466,(R Z5740 u96 96),Z466,Z466⟩,⟨(R u29 Z1508 29),Z6719,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2549 113),Z3675⟩,⟨⟨Z936,Z6010,Z936,Z936⟩,⟨Z1826,Z7086,Z1826,Z1826⟩,(R u120 Z2776 120),(R (R (R Z4250 u63 63) u79 79) u127 127)⟩,⟨⟨Z1148,Z6254,Z1148,Z1148⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z7555,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,Z3028,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5558 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1408,Z6550,Z1408,Z1408⟩,(R u45 Z2333 45),Z3424⟩,⟨⟨Z531,Z5776,Z531,Z531⟩,⟨(R Z1627 u16 16),Z6812,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2586 49),Z3741⟩,⟨⟨(R u20 Z994 20),Z6062,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1848,Z7285,Z1848,Z1848⟩,(R u120 Z2867 120),Z4474⟩,⟨⟨Z1195,(R Z6370 u104 104),Z1195,Z1195⟩,⟨Z2158,(R Z7612 u108 108),Z2158,Z2158⟩,Z3060,(R (R (R Z5156 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5312 u63 63) u79 79) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1293 93),Z6432,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R Z7661 u104 104),Z2212,Z2212⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u72 Z277 72),(R (R Z5637 u63 63) u127 127),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1476 29),(R Z6606 u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2490 49),Z3538⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5861 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1755,(R Z6841 u108 108),Z1755,Z1755⟩,(R u120 Z2660 120),Z3824⟩,⟨⟨(R u93 Z1076 93),Z6128,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,(R Z7504 u104 104),Z1940,Z1940⟩,Z2962,Z4568⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5462 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1349,Z6472,Z1349,Z1349⟩,⟨Z2254,(R Z7733 u104 104),Z2254,Z2254⟩,(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5712 u96 96) u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1496 93),Z6658,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2517 113),Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R Z6952 u108 108),Z1800,Z1800⟩,Z2743,Z3875⟩,⟨⟨Z1132,(R Z6204 u104 104),Z1132,Z1132⟩,⟨(R u103 Z2020 103),(R Z7524 u108 108),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2990,Z4684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5521 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1383,Z6516,Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z7846,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z5746 u63 63) u96 96) u112 112) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1533 93),Z6793,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2553 113),Z3708⟩,⟨⟨Z979,Z6018,Z979,Z979⟩,⟨Z1830,Z7092,Z1830,Z1830⟩,Z2785,(R Z4350 u112 112)⟩,⟨⟨Z1158,(R Z6266 u108 108),Z1158,Z1158⟩,⟨(R u109 Z2115 109),Z7569,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3035,(R (R (R Z5101 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5586 u63 63) u127 127),Z141,Z141⟩,⟨Z1413,Z6560,Z1413,Z1413⟩,(R u45 Z2338 45),Z3452⟩,⟨⟨(R u76 Z542 76),Z5786,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6820,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2590 49),Z3761⟩,⟨⟨(R u20 Z998 20),(R Z6072 u104 104),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7310,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z4518 u96 96)⟩,⟨⟨Z1199,Z6382,Z1199,Z1199⟩,⟨Z2180,Z7634,Z2180,Z2180⟩,(R u64 Z3064 64),(R (R Z5173 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5430 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1316,Z6440,Z1316,Z1316⟩,⟨(R Z2237 u108 108),Z7688,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z298 u78 78),(R (R Z5652 u63 63) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1484 93),(R Z6616 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2498 49),Z3572⟩,⟨⟨(R Z692 u16 16),(R (R Z5872 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1761,(R (R Z6856 u104 104) u108 108),Z1761,Z1761⟩,Z2668,Z3843⟩,⟨⟨Z1091,(R Z6142 u108 108),Z1091,Z1091⟩,⟨Z1950,Z7508,Z1950,Z1950⟩,Z2973,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5472 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1356,Z6480,Z1356,Z1356⟩,⟨(R Z2267 u12 12),(R Z7742 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3320⟩,⟨⟨(R u72 Z391 72),(R Z5719 u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1500,Z6666,Z1500,Z1500⟩,(R u49 Z2524 49),Z3642⟩,⟨⟨Z926,Z5994,Z926,Z926⟩,⟨Z1818,(R Z6975 u108 108),Z1818,Z1818⟩,(R u120 Z2762 120),(R Z4130 u78 78)⟩,⟨⟨Z1139,Z6212,Z1139,Z1139⟩,⟨(R (R u103 Z2025 103) u104 104),Z7533,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2996,(R (R (R Z4706 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5536 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1393,Z6534,Z1393,Z1393⟩,(R u109 Z2323 109),Z3382⟩,⟨⟨(R u76 Z499 76),Z5755,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1555 29),(R Z6799 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2557 113),Z3719⟩,⟨⟨(R Z984 u84 84),Z6034,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,Z7174,Z1834,Z1834⟩,(R (R Z2810 u39 39) u56 56),Z4395⟩,⟨⟨Z1174,Z6282,Z1174,Z1174⟩,⟨(R u109 Z2128 109),Z7578,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3049,(R (R (R Z5126 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z5598 u96 96),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u20 Z1418 20),(R Z6572 u104 104),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2363 109),Z3460⟩,⟨⟨(R Z564 u79 79),(R (R Z5801 u63 63) u127 127),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1712,Z6824,Z1712,Z1712⟩,(R u113 Z2604 113),Z3793⟩,⟨⟨(R u20 Z1002 20),Z6080,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7390,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R Z4533 u96 96) u112 112)⟩,⟨⟨(R u20 Z1206 20),Z6406,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2185 u108 108),Z7638,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3068,(R (R (R Z5191 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5438 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1328,Z6456,Z1328,Z1328⟩,⟨Z2241,Z7692,Z2241,Z2241⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5669,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),(R Z6632 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2507 113),Z3591⟩,⟨⟨(R Z747 u16 16),Z5960,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1786 u39 39),Z6876,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2682 49),Z3852⟩,⟨⟨Z1111,Z6152,Z1111,Z1111⟩,⟨Z1969,Z7513,Z1969,Z1969⟩,Z2979,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,Z6488,Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R Z7776 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3325⟩,⟨⟨Z406,(R (R Z5733 u96 96) u112 112),Z406,Z406⟩,⟨(R u29 Z1504 29),Z6682,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2528 49),Z3649⟩,⟨⟨(R Z931 u84 84),(R Z6002 u108 108),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1822,Z7082,Z1822,Z1822⟩,(R u120 Z2772 120),(R (R (R Z4187 u63 63) u78 78) u127 127)⟩,⟨⟨Z1144,Z6226,Z1144,Z1144⟩,⟨(R u103 Z2029 103),(R Z7542 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3022 u63 63),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1400,(R Z6542 u108 108),Z1400,Z1400⟩,(R u109 Z2328 109),Z3412⟩,⟨⟨Z512,Z5768,Z512,Z512⟩,⟨(R u29 Z1567 29),Z6807,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2576 49),Z3729⟩,⟨⟨(R u20 Z990 20),Z6052,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1838,Z7206,Z1838,Z1838⟩,(R u120 (R u103 Z2819 103) 120),(R Z4426 u96 96)⟩,⟨⟨Z1181,Z6354,Z1181,Z1181⟩,⟨Z2151,Z7583,Z2151,Z2151⟩,Z3054,(R (R (R Z5143 u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5603 u96 96) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1428 20),Z6580,(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u45 Z2395 45),Z3467⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5816 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1734,Z6829,Z1734,Z1734⟩,(R u113 Z2614 113),Z3799⟩,⟨⟨(R u20 Z1006 20),Z6092,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1906 109),Z7492,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113),(R (R (R Z4550 u63 63) u96 96) u127 127)⟩,⟨⟨(R u120 (R u72 Z1237 72) 120),Z6416,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2189,(R Z7645 u108 108),Z2189,Z2189⟩,Z3072,(R (R Z5262 u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5292 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1286 93),Z6426,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z7657,Z2209,Z2209⟩,(R Z3100 u128 128)⟩,⟨⟨Z267,(R Z5620 u112 112),Z267,Z267⟩,⟨(R u76 Z1449 76),Z6596,(R u76 Z1449 76),(R u76 Z1449 76)⟩,Z2446,Z3528⟩,⟨⟨(R u76 Z605 76),(R (R Z5852 u63 63) u127 127),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1750,Z6834,Z1750,Z1750⟩,Z2628,Z3820⟩,⟨⟨(R u29 Z1044 29),Z6115,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1928,Z7501,Z1928,Z1928⟩,Z2946,Z4556⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5457 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1344,(R Z6466 u108 108),Z1344,Z1344⟩,⟨Z2248,(R Z7712 u108 108),Z2248,Z2248⟩,(R u64 Z3277 64)⟩,⟨⟨(R u72 Z380 72),(R Z5708 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1493 93),(R Z6648 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2512 113),Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5980,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1796 103),Z6948,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2731,Z3861⟩,⟨⟨Z1120,Z6186,Z1120,Z1120⟩,⟨Z1975,Z7520,Z1975,Z1975⟩,Z2987,Z4662⟩⟩,⟨⟨⟨Z88,(R (R Z5507 u63 63) u127 127),Z88,Z88⟩,⟨Z1380,Z6510,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z7825 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨Z477,(R Z5741 u96 96),Z477,Z477⟩,⟨(R u29 Z1509 29),(R Z6723 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2550 113),Z3689⟩,⟨⟨(R u20 Z941 20),Z6012,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1827,(R Z7087 u104 104),Z1827,Z1827⟩,Z2777,(R Z4326 u96 96)⟩,⟨⟨Z1149,Z6256,Z1149,Z1149⟩,⟨Z2083,Z7559,Z2083,Z2083⟩,Z3029,(R (R (R (R Z5072 u63 63) u78 78) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5571 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,Z6552,Z1409,Z1409⟩,(R u45 Z2334 45),Z3427⟩,⟨⟨(R Z534 u12 12),(R Z5780 u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6813,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2587 49),Z3756⟩,⟨⟨(R u20 Z995 20),Z6064,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1854,Z7307,Z1854,Z1854⟩,(R u120 Z2870 120),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z1196,(R Z6372 u104 104),Z1196,Z1196⟩,⟨Z2159,Z7618,Z2159,Z2159⟩,Z3061,(R Z5158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5420 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1299 93),Z6434,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R Z7664 u104 104),Z2229,Z2229⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u72 Z285 72),(R (R Z5642 u63 63) u127 127),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1479 29),(R Z6608 u104 104),(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u49 Z2491 49),Z3540⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5862 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1756,Z6842,Z1756,Z1756⟩,Z2662,Z3825⟩,⟨⟨(R u93 Z1077 93),Z6130,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z7505 u108 108),Z1943,Z1943⟩,Z2965,Z4578⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5463 u63 63) u96 96) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1353,Z6474,Z1353,Z1353⟩,⟨Z2259,(R Z7734 u108 108),Z2259,Z2259⟩,Z3317⟩,⟨⟨(R u72 Z385 72),(R Z5714 u96 96),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1497 93),Z6660,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2521 113),Z3637⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5988,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),Z6953,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2754,Z3879⟩,⟨⟨Z1133,(R Z6206 u108 108),Z1133,Z1133⟩,⟨(R u103 Z2021 103),Z7525,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2991,(R (R Z4689 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5531 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1388,Z6520,Z1388,Z1388⟩,(R u109 Z2320 109),Z3359⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5751 u63 63) u96 96) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1535 93),Z6794,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2554 113),Z3710⟩,⟨⟨Z980,Z6020,Z980,Z980⟩,⟨Z1831,Z7093,Z1831,Z1831⟩,Z2787,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z1167,Z6270,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R Z7570 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3041,(R (R Z5104 u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5591,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1414,Z6562,Z1414,Z1414⟩,(R u45 Z2339 45),Z3454⟩,⟨⟨(R u76 Z547 76),(R (R Z5787 u63 63) u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6821 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49),Z3765⟩,⟨⟨(R u20 Z999 20),(R Z6074 u108 108),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1867 u104 104),(R Z7312 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u120 (R Z2889 u104 104) 120),(R Z4526 u96 96)⟩,⟨⟨Z1201,Z6394,Z1201,Z1201⟩,⟨Z2182,(R Z7635 u104 104),Z2182,Z2182⟩,(R u64 Z3065 64),(R (R (R Z5177 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5432 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1321,Z6450,Z1321,Z1321⟩,⟨(R Z2238 u108 108),(R Z7689 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,(R (R Z5658 u96 96) u112 112),Z300,Z300⟩,⟨(R u93 Z1485 93),(R Z6620 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2499 49),Z3575⟩,⟨⟨(R Z694 u16 16),Z5954,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1762,(R Z6857 u104 104),Z1762,Z1762⟩,(R u120 Z2671 120),Z3847⟩,⟨⟨Z1095,Z6146,Z1095,Z1095⟩,⟨Z1956,Z7509,Z1956,Z1956⟩,Z2975,Z4593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5474,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1357,Z6482,Z1357,Z1357⟩,⟨(R Z2268 u12 12),(R Z7748 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z5720 u96 96) u112 112),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1501 29),Z6668,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2525 49),Z3644⟩,⟨⟨Z927,Z5996,Z927,Z927⟩,⟨Z1819,Z7029,Z1819,Z1819⟩,(R u120 Z2763 120),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z1140,Z6216,Z1140,Z1140⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7539 u104 104) u108 108),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2997,(R (R (R Z4707 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5537 u96 96) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1394,Z6536,Z1394,Z1394⟩,(R u109 Z2324 109),Z3384⟩,⟨⟨(R u76 Z500 76),(R Z5756 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1556 29),Z6800,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2558 113),Z3725⟩,⟨⟨(R Z985 u84 84),Z6036,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1835,Z7202,Z1835,Z1835⟩,(R (R (R Z2812 u39 39) u56 56) u63 63),Z4396⟩,⟨⟨Z1175,Z6286,Z1175,Z1175⟩,⟨Z2136,(R Z7580 u104 104),Z2136,Z2136⟩,(R Z3051 u127 127),(R (R (R Z5137 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5599 u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1420,(R Z6574 u108 108),Z1420,Z1420⟩,(R (R Z2381 u78 78) u112 112),Z3462⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5806 u63 63) u127 127),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1723,Z6825,Z1723,Z1723⟩,(R u113 Z2605 113),Z3794⟩,⟨⟨(R u20 Z1003 20),Z6082,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1894 u39 39),Z7489,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2893,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u20 Z1212 20),Z6408,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2186 u108 108),Z7640,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3069 64),(R (R (R Z5192 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5441,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1329,Z6458,Z1329,Z1329⟩,⟨Z2243,(R Z7697 u104 104),Z2243,Z2243⟩,(R Z3206 u128 128)⟩,⟨⟨(R u72 Z329 72),(R (R Z5679 u63 63) u127 127),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1489 93),(R Z6634 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2508 113),Z3613⟩,⟨⟨(R Z748 u16 16),Z5962,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1787 u39 39),Z6887,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2693 49),Z3854⟩,⟨⟨Z1114,Z6158,Z1114,Z1114⟩,⟨(R Z1971 u104 104),(R Z7514 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2983,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5489 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1366,Z6496,Z1366,Z1366⟩,⟨(R u45 Z2312 45),Z7789,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3326⟩,⟨⟨(R u1 Z408 1),(R Z5735 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),Z6684,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2530 49),Z3651⟩,⟨⟨(R Z932 u84 84),(R Z6004 u108 108),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1823,Z7083,Z1823,Z1823⟩,(R u120 Z2773 120),(R Z4206 u79 79)⟩,⟨⟨Z1145,Z6238,Z1145,Z1145⟩,⟨Z2041,(R Z7543 u104 104),Z2041,Z2041⟩,Z3023,(R (R Z4728 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5544,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1404,(R Z6544 u108 108),Z1404,Z1404⟩,(R u45 Z2330 45),Z3413⟩,⟨⟨Z524,Z5771,Z524,Z524⟩,⟨(R u93 Z1590 93),Z6808,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z3732⟩,⟨⟨(R u20 Z991 20),Z6054,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1841,(R Z7207 u104 104),Z1841,Z1841⟩,(R u120 Z2820 120),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z1187,Z6356,Z1187,Z1187⟩,⟨Z2152,(R Z7590 u108 108),Z2152,Z2152⟩,Z3055,(R (R Z5146 u78 78) u96 96)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5607 u63 63) u96 96) u127 127),Z244,Z244⟩,⟨(R u20 Z1431 20),Z6582,(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u109 (R u103 Z2419 103) 109),Z3500⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5838 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1735,Z6830,Z1735,Z1735⟩,(R u113 Z2615 113),Z3811⟩,⟨⟨(R u20 Z1007 20),Z6094,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7493 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2927 113),(R (R (R Z4551 u63 63) u96 96) u127 127)⟩,⟨⟨(R u120 (R u72 Z1243 72) 120),(R Z6418 u104 104),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2193,Z7646,Z2193,Z2193⟩,Z3080,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21280 ok21280)
