import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s38119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 8781587024572645507120) (lf 57349)) (node (lf 6510092317) (lf 810742495423397932) (lf 6510092317) (lf 6510092317)) (node (lf 2056363) (lf 7527172388865490616350) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403))) (node (node (lf 145136138895364) (lf 3211577) (lf 9076897092324469669996) (lf 145136138895364)) (node (lf 1044936279761125512) (lf 1144024264971190339) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681079912863791333380) (lf 7896071250339426730030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1071957876786708536) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 3195253) (lf 11745353871) (lf 11745353871)) (node (lf 8781442908838841073806) (lf 864790094702706740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 9371954907919625748556) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 140753326931995) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447049751) (lf 711654507528044572) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 7084360458003596869660) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 1130500273023090702) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 8707800032884510294036) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3244303) (lf 9002893914660080746552) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1144021519279570988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 6715398563727063498796) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1130504672680280102) (lf 15101305037) (lf 15101305037))) (node (node (lf 1253513) (lf 3293509) (lf 1253513) (lf 1253513)) (node (lf 26941055131661) (lf 1008923977362178134) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430036103) (lf 9371765743541136310324) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 1130534361507938372) (lf 15638241445) (lf 15638241445))) (node (node (lf 14027202701) (lf 3539325) (lf 14027202701) (lf 14027202701)) (node (lf 1450157) (lf 1008911879848591424) (lf 1450157) (lf 1450157)) (node (lf 8117504253868195217548) (lf 828747552714588168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 7674584199774221926408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615985488007) (lf 900805692213452828) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 9371810766343270563868) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 140754333843470) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249001657) (lf 8560226081394077073430) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 1153030369411907652) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1008905279020490804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 140754334040102) (lf 1827031) (lf 1827031))) (node (node (lf 9887797112474035109892) (lf 3391829) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130304007577765) (lf 1008892088639291420) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 8265006136212335362102) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465171) (lf 94568939978796) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 1144037460855996512) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159878) (lf 1130537656016338952) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315726385) (lf 1153029265873731592) (lf 7315726385) (lf 7315726385))) (node (node (lf 828746454143238280) (lf 878296495940796446) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 1130533258775068692) (lf 14430150809) (lf 14430150809)) (node (lf 2056427) (lf 7674674287159932289060) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 1153052359779008582) (lf 2617368583)) (node (lf 12416508041) (lf 954868685058244672) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151792) (lf 8265105209906579554348) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 827459) (lf 1098975076504469552) (lf 827459) (lf 827459))) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 900814493675225132) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 1062977065811017832) (lf 1908967) (lf 1908967))) (node (node (lf 117108525703317) (lf 109964250251336) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 7379472334386467536924) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843409) (lf 1130517865075179532) (lf 1843409) (lf 1843409)) (node (lf 7852433461) (lf 9076861010750892507148) (lf 7852433461) (lf 7852433461))) (node (node (lf 990878240020267148) (lf 918821190502998046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417819) (lf 6715425577628246376478) (lf 417819) (lf 417819)) (node (lf 761883) (lf 1130517865746268182) (lf 761883) (lf 761883)) (node (lf 9445881521099733975230) (lf 9076861025044543668262) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 1153049059767681072) (lf 548871)) (node (lf 303139) (lf 864785690951942188) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 9371846796239801221150) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1130517866685792292) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 145140366778372) (lf 3359035) (lf 145140366778372) (lf 145140366778372)) (node (lf 3154485291) (lf 963882476215304259) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 7822320302841473335342) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 140749837656120) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3252619) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 1008905282778824756) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 698136016694919176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833233580) (lf 1130538762373087342) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87421443301523) (lf 878296495806578716) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804037) (lf 891797947900542990) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 9003083046053221351444) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1153030368606601272) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 918841538044854318) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 1144037459110920259) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 7896071253637961613364) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1130538759554515012) (lf 16443547845) (lf 16443547845))) (node (node (lf 936845489046913160) (lf 3441023) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 3691421747) (lf 963880281621315656) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 891797947497889800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 8560081958509419560968) (lf 17114718439) (lf 17114718439))) (node (node (lf 7895918115861830975622) (lf 954870333855924252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 7822338307344378200092) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038151) (lf 1130494775867523092) (lf 14967038151) (lf 14967038151)) (node (lf 17248985321) (lf 9076861016248450646038) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 8781713136357328388164) (lf 11074117765)) (node (lf 12282290311) (lf 918834384642531382) (lf 12282290311) (lf 12282290311)) (node (lf 12819292319) (lf 7896071249239915102252) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1130511270421233712) (lf 1826975) (lf 1826975))) (node (node (lf 13758472331) (lf 3424599) (lf 13758472331) (lf 13758472331)) (node (lf 130303739076749) (lf 810734804546256926) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 8265060179407863906358) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 140750776483867) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801187861) (lf 95668451606574) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 6715326497336932417564) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065127054) (lf 140754333794312) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385143260479536) (lf 8560226073697495678984) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 221203) (lf 810737553727979550) (lf 221203) (lf 221203)) (node (lf 12953526425) (lf 7895981169550786134046) (lf 12953526425) (lf 12953526425)) (node (lf 1761433) (lf 1130538756333289492) (lf 1761433) (lf 1761433)) (node (lf 208914457788476) (lf 8707800041680603316260) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 1153049061915164752) (lf 4765048839)) (node (lf 11879620745) (lf 1008911876090232867) (lf 11879620745) (lf 11879620745)) (node (lf 581699) (lf 7379508373079091216430) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 140749300785200) (lf 1892581) (lf 1892581))) (node (node (lf 25840603750407) (lf 3342691) (lf 25840603750407) (lf 25840603750407)) (node (lf 61027123585063) (lf 1008900884732313644) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679563) (lf 8265105220901695832128) (lf 1679563) (lf 1679563)) (node (lf 13355938164705535279146) (lf 1099005862830047336) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 99516339626117) (lf 116559172534356) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1130533258238197772) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 9076861011850404134926) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 7896017198347805163550) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1130533258909286422) (lf 680011) (lf 680011)) (node (lf 17249067201) (lf 1153022671488221232) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1153051258790969392) (lf 1204357)) (node (lf 1351843) (lf 918828892922937388) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 9371864810638310735902) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 1071946881670430756) (lf 794717) (lf 794717))) (node (node (lf 10268778631) (lf 3522875) (lf 10268778631) (lf 10268778631)) (node (lf 7181033515) (lf 1008918479804039244) (lf 7181033515) (lf 7181033515)) (node (lf 8412670170696942895236) (lf 8265060175009817395246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722761) (lf 3187075) (lf 9597722761) (lf 9597722761)) (node (lf 4362477613) (lf 918834389742878774) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082885) (lf 698140414741495816) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307430383788) (lf 140753864188020) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 100615985504407) (lf 810737553593761820) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 7822239228152575868956) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1044920335231418382) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 8707655918795945803798) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3326231) (lf 9076861034940148318264) (lf 2483101701)) (node (lf 99517413499013) (lf 819754099167117364) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 7084360466799689891884) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1130531060959739942) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476787339) (lf 3244363) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 783712107270357020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1130517868967493702) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 10939990083) (lf 1204243) (lf 1204243)) (node (lf 7717969971) (lf 963882480644571212) (lf 7717969971) (lf 7717969971)) (node (lf 14027382927) (lf 1044920334828765192) (lf 14027382927) (lf 14027382927)) (node (lf 1144045712696983726) (lf 7305739390291907379208) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551422750854) (lf 1008895937198424092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 7896161312436369653788) (lf 12953526455) (lf 12953526455)) (node (lf 16577650839) (lf 882790749048438804) (lf 16577650839) (lf 16577650839)) (node (lf 16443580601) (lf 6789194542823244169252) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 1153052359644790852) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1008906378532118582) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325151) (lf 7822320301741961707564) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 1130517867491098672) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11610988677) (lf 3391835) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 918821195603345438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399365) (lf 7527172407557188288576) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 1130531063778312272) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645553156100) (lf 98966247596084) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 64324987297813) (lf 7822131141761518780444) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 747682759690207244) (lf 5436448841) (lf 5436448841)) (node (lf 7986896947) (lf 8781713103371979554824) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269907) (lf 878301993499017246) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 6715398556030482104350) (lf 516157) (lf 516157)) (node (lf 1745049) (lf 792718756635082774) (lf 1745049) (lf 1745049)) (node (lf 1720444884563640382) (lf 1153035864822644772) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 1153051260938453072) (lf 13355786375)) (node (lf 15637717129) (lf 1144019869408149568) (lf 15637717129) (lf 15637717129)) (node (lf 1630403) (lf 9371756733043346669614) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 891813891691561016) (lf 1876131) (lf 1876131))) (node (node (lf 1215997190170861578) (lf 3309929) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 91277957943850287122169870) (lf 864786796167823406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 140754334580840) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822122132367603810436) (lf 123155503644707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 7084333436405832597532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1130537656284774412) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 8707655917696434176020) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 855771350710796430) (lf 1008893184392585246) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 7527091324072197799966) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130538756467507222) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 8707746005082144538672) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1153056756349190192) (lf 1204359)) (node (lf 1351717) (lf 963864884029186092) (lf 1351717) (lf 1351717)) (node (lf 499757) (lf 8265105202209998159902) (lf 499757) (lf 499757)) (node (lf 6241820701) (lf 140754334023716) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004101) (lf 3506497) (lf 13490004101) (lf 13490004101)) (node (lf 11745452171) (lf 1008922871206674499) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 9371909855430677545006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 1130531062973005892) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026924169) (lf 3416479) (lf 14026924169) (lf 14026924169)) (node (lf 12953460911) (lf 900825488791502912) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323533) (lf 747682759421771784) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 6124994647185017716744) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782161559) (lf 878301993364799516) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 7527136358968959959068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 1071941932995690510) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023669) (lf 8560172038198548529174) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 7674737355146901635140) (lf 2483200005)) (node (lf 30239724199943) (lf 954862082686738484) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1130534359494672422) (lf 8523603999) (lf 8523603999))) (node (node (lf 42333143932933) (lf 3457357) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238059478307602444) (lf 900805697582202908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 9371954894725486215220) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 107212853936156) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1008922874964869204) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 1130533257969762312) (lf 13624729743) (lf 13624729743)) (node (lf 7449944145) (lf 7305793433487435923464) (lf 7449944145) (lf 7449944145))) (node (node (lf 12416393367) (lf 1144000075715338268) (lf 12416393367) (lf 12416393367)) (node (lf 1515703) (lf 9371909845535072895004) (lf 1515703) (lf 1515703)) (node (lf 9076798001593970114710) (lf 1130517865612050452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1908921) (lf 8560081973902582349860) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 8707800060372300988486) (lf 1543577607)) (node (lf 15637733541) (lf 918839882200645667) (lf 15637733541) (lf 15637733541)) (node (lf 4362543153) (lf 8265060173910305767468) (lf 4362543153) (lf 4362543153)) (node (lf 17248821457) (lf 1062946279485440048) (lf 17248821457) (lf 17248821457))) (node (node (lf 13758734477) (lf 3318163) (lf 13758734477) (lf 13758734477)) (node (lf 26941189349391) (lf 1144001176972279838) (lf 26941189349391) (lf 26941189349391)) (node (lf 13490495625) (lf 9371846814931498893376) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 1130534362313244752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 105564056256576) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 6420241642551826022428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 882790748511567884) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 1153052355618258952) (lf 2007157) (lf 2007157))) (node (node (lf 4093878293) (lf 900809546275553310) (lf 4093878293) (lf 4093878293)) (node (lf 516147) (lf 7822203200455068467230) (lf 516147) (lf 516147)) (node (lf 1646745) (lf 1130511268676403222) (lf 1646745) (lf 1646745)) (node (lf 141304358953199) (lf 1153018272770555942) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 9076861061328427384936) (lf 11208417415)) (node (lf 15637880969) (lf 963880277192015939) (lf 15637880969) (lf 15637880969)) (node (lf 46734412161093) (lf 8264961095818015064110) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1044936279022436408) (lf 1892515) (lf 1892515))) (node (node (lf 1171595) (lf 3375473) (lf 1171595) (lf 1171595)) (node (lf 131403384971407) (lf 963865987970154542) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710733) (lf 8265096220299510841420) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 1130537662727225452) (lf 7315742765) (lf 7315742765))) (node (node (lf 7822230220957885309060) (lf 139648916717694) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796951) (lf 7895990175650529263644) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135043605) (lf 738675560569667598) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 9002839851673342902292) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 7527136360068471586846) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 792723704772952100) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 8707755012281399296048) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 1153035865627951152) (lf 155653)) (node (lf 158336117096476) (lf 819749694678155308) (lf 158336117096476) (lf 158336117096476)) (node (lf 2056347) (lf 7822320294045380313118) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667))) (node (node (lf 1188989884648439812) (lf 3227961) (lf 1153056760375722092) (lf 1188989884648439812)) (node (lf 1044936280432230536) (lf 1144024269602144328) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681115941660810297348) (lf 8265006131814288850990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819))) (node (node (lf 1302671) (lf 3309941) (lf 1302671) (lf 1302671)) (node (lf 8781505959783715651726) (lf 900818891721736244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 9371954912317672259668) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 140754334613612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256632915856606773254) (lf 878288799225069596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633258023) (lf 7379508363183486566428) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509764628) (lf 1130504671069667342) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783959) (lf 9003056024455457079316) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3326223) (lf 1153029269094957112) (lf 1597579)) (node (lf 10773348927598900822020) (lf 864786796906020910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 7084333445201925619756) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 882796796832153638) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490135177) (lf 3342661) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 1144031961552699459) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 7379562419573154644020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1098986071620747332) (lf 16443613413) (lf 16443613413))) (node (node (lf 14027202697) (lf 3359103) (lf 14027202697) (lf 14027202697)) (node (lf 12953460909) (lf 1144019868669952064) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 1130504670667014152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718443) (lf 7305658325498614562824) (lf 17114718443) (lf 17114718443))) (node (node (lf 118208171532423) (lf 918820090991370268) (lf 118208171532423) (lf 118208171532423)) (node (lf 171527639580724) (lf 7527172387765978988572) (lf 171527639580724) (lf 171527639580724)) (node (lf 103367511432038389123694614) (lf 1130485979774369812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023657) (lf 8707800033984021921814) (lf 2023657) (lf 2023657)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 8560226106682844512324) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1008913530995081268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575583) (lf 7379562415175108132908) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 828759098861748272) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887797121270128132100) (lf 3424597) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304812916909) (lf 1144000077460652060) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 9371810780636921724982) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1107994367903711259) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509587) (lf 94568201084972) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 999913480043151502) (lf 1107970729612066824) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315529777) (lf 7674737322161552801800) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269787) (lf 783715955963707422) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 7379472335485979164702) (lf 12416622745) (lf 12416622745)) (node (lf 15101255881) (lf 1071941933398343700) (lf 15101255881) (lf 15101255881)) (node (lf 208914994790492) (lf 7674728330355460833316) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 8707908152260916215888) (lf 4764852231)) (node (lf 15637880999) (lf 954868679756505152) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231119024) (lf 9371954890327439704108) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942183) (lf 1130537658700693552) (lf 942183) (lf 942183))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 918828892184739884) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181279307) (lf 7896161332227578953792) (lf 7181279307) (lf 7181279307)) (node (lf 1908965) (lf 1130533264412213352) (lf 1908965) (lf 1908965))) (node (node (lf 99516071190661) (lf 112161126023244) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 7527046286976412385308) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1044920335097200652) (lf 14027432137) (lf 14027432137)) (node (lf 13724904574675183108148) (lf 1153051256375050252) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873428) (lf 918841536971112478) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 352283) (lf 7084360459103108497438) (lf 352283) (lf 352283)) (node (lf 778323) (lf 1044920335768289302) (lf 778323) (lf 778323)) (node (lf 9445881521099197104318) (lf 1153051258119880742) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 8781713125362212110384) (lf 548883)) (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 7822338308443889827870) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1044925283906158628) (lf 1810525) (lf 1810525))) (node (node (lf 10268778631) (lf 3391803) (lf 10268778631) (lf 10268778631)) (node (lf 3020251147) (lf 963882483530252364) (lf 3020251147) (lf 3020251147)) (node (lf 8412670172896167502018) (lf 8265042160611307880494) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 140754334187576) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480967) (lf 3277175) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622125) (lf 1144013271600185396) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 1130481580922486792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 140753461534830) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834835) (lf 783715955829489692) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 9371756723147742019612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416773) (lf 1130512367651176462) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 1153055654958497812) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3162391) (lf 8560226100085774745656) (lf 1089541)) (node (lf 12148056197) (lf 1008901984982138926) (lf 12148056197) (lf 12148056197)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 1008927826794610844) (lf 936839992360697894) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 2885804043) (lf 3342663) (lf 2885804043) (lf 2885804043)) (node (lf 33538124849165) (lf 1144037463741677664) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 8265006135112823734324) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 140750642962500) (lf 16443547813) (lf 16443547813))) (node (node (lf 114361021612172) (lf 3473791) (lf 114361021612172) (lf 114361021612172)) (node (lf 3557187603) (lf 1008916277895102536) (lf 3557187603) (lf 3557187603)) (node (lf 14027415751) (lf 1130512367248523272) (lf 14027415751) (lf 14027415751)) (node (lf 140203773452463) (lf 8707655911099364409352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026205551489900690) (lf 963859940924637212) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 7896125283639350624284) (lf 12416639157) (lf 12416639157)) (node (lf 14967038103) (lf 792718756500865044) (lf 14967038103) (lf 14967038103)) (node (lf 2105589) (lf 1153051257046138902) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221601413) (lf 3277089) (lf 9003074065242245660740) (lf 13221601413)) (node (lf 15503515783) (lf 954863182198366262) (lf 15503515783) (lf 15503515783)) (node (lf 17114325175) (lf 8265006130714777223212) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 891809493645049904) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049483) (lf 3490135) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 819742003801014302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 9371864823832450269238) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 140750777180230) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801122309) (lf 95667712712750) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638464533) (lf 7084261378811794538524) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978770662473870) (lf 698136016963354636) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657385143260282928) (lf 8707800026287440527368) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 221195) (lf 810734798842003486) (lf 221195) (lf 221195)) (node (lf 1581241) (lf 8264916051025648255006) (lf 1581241) (lf 1581241)) (node (lf 1843413) (lf 140747891441684) (lf 1843413) (lf 1843413)) (node (lf 1711431637323710524) (lf 8781587017975575740452) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 8781713142954398154832) (lf 9597689991)) (node (lf 15637815461) (lf 1008911880586788928) (lf 15637815461) (lf 15637815461)) (node (lf 614467) (lf 7527082325669036064814) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 140754334122032) (lf 1925349) (lf 1925349))) (node (node (lf 9961448981879698046982) (lf 3178857) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 1144008873553674284) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9371909865326282195008) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1130537662458789992) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670533) (lf 116558433779779) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 9371720694350722990108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 1071941932861472780) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 1153051256509267982) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563215) (lf 963857187447791646) (lf 2080563215) (lf 2080563215)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 1071941933532561430) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304358772929) (lf 7305793455477668479024) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 9076870037741356564528) (lf 1335429)) (node (lf 1368227) (lf 918828887084392492) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 7896161313535881281566) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1130534359360454692) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3350935) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 1144026463994478659) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 9371864819434403758126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 936856485035114564) (lf 7315693605) (lf 7315693605))) (node (node (lf 11879440525) (lf 3219847) (lf 11879440525) (lf 11879440525)) (node (lf 11879702701) (lf 963870386016665654) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301381) (lf 1130485978969063432) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 140754334679156) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 810733699330375708) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 1153018271696814102) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 1153051259327840312) (lf 4630585349)) (node (lf 125906229502117) (lf 864790088998453300) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1062940781927301158) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421184014633310388236) (lf 810733705034629148) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874309) (lf 9371846808334429126708) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1044943975603830854) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 107214463729699) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1008918476918358092) (lf 12282405043) (lf 12282405043)) (node (lf 16040845521) (lf 1130531058946473992) (lf 16040845521) (lf 16040845521)) (node (lf 7449976937) (lf 8560117987306438590472) (lf 7449976937) (lf 7449976937))) (node (node (lf 84122774184073) (lf 1008892084880957468) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 8265096193911231774748) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 891797948303196180) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007225) (lf 7231916400593078714404) (lf 2007225) (lf 2007225)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 9076897070334237114436) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 1008913531129298998) (lf 11879637157) (lf 11879637157)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 1044931880975925296) (lf 17248821471) (lf 17248821471))) (node (node (lf 13758472325) (lf 3440987) (lf 13758472325) (lf 13758472325)) (node (lf 8707709974640019669132) (lf 954849992622374942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1062963871671484496) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657363) (lf 100066498117686) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 7895918118056491204636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 792718755963994124) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 9003074032256896827400) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 864780749256523806) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 7084333437505344225310) (lf 499763) (lf 499763)) (node (lf 1843401) (lf 1130500273559961622) (lf 1843401) (lf 1843401)) (node (lf 1720444884563509310) (lf 9003074047650059616292) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 1153056758496673872) (lf 10134610055)) (node (lf 12416589961) (lf 1144019866924638272) (lf 12416589961) (lf 12416589961)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351))) (node (node (lf 1215997190170861574) (lf 3342697) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318524477583) (lf 900815593186852910) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 8265096218100487585864) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 1071986464089030764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957885309074) (lf 123156242301024) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 7379481341585722294300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 140754333827084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 7231952420594004721684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999886538786652302) (lf 1008913529518686238) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 7896026205547059920926) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 140754333909014) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1153029268558086192) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 7305793459875714990136) (lf 1335431)) (node (lf 29140078338053) (lf 1008900885470511148) (lf 29140078338053) (lf 29140078338053)) (node (lf 499741) (lf 9371909846634584522782) (lf 499741) (lf 499741)) (node (lf 761933) (lf 792724797103849499) (lf 761933) (lf 761933))) (node (node (lf 10268778629) (lf 3522881) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 1008922877850550356) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 9371954891426951331886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1062957274601717828) (lf 15906709733) (lf 15906709733))) (node (node (lf 14027202703) (lf 3441021) (lf 14027202703) (lf 14027202703)) (node (lf 1450159) (lf 918839887301017664) (lf 1450159) (lf 1450159)) (node (lf 130306960629957) (lf 1130494775062216712) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 7305586267904576503816) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488019) (lf 864780749122306076) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 9002893895968383074326) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 8560181070686570725444) (lf 4630683653)) (node (lf 56628540203047) (lf 954870335466537012) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1130537658029604902) (lf 1843423) (lf 1843423))) (node (node (lf 42334217674757) (lf 3490125) (lf 42334217674757) (lf 42334217674757)) (node (lf 130304007577771) (lf 918820096091717660) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101424440460528091144) (lf 7527136373262611120182) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927751) (lf 1071965573368102982) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 89620802109470) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 1144030863786229844) (lf 16308953267) (lf 16308953267)) (node (lf 16040681615) (lf 1071941932593037320) (lf 16040681615) (lf 16040681615)) (node (lf 7449944113) (lf 7674728314962298044424) (lf 7449944113) (lf 7449944113))) (node (node (lf 10268876937) (lf 1144021518205829148) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 9371954881531346681884) (lf 12416639129) (lf 12416639129)) (node (lf 15101255893) (lf 1044920335634071572) (lf 15101255893) (lf 15101255893)) (node (lf 1153056760913526968) (lf 8707655926492527198244) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 1153035867104346182) (lf 2617319431)) (node (lf 12416589991) (lf 918839888039215168) (lf 12416589991) (lf 12416589991)) (node (lf 11806208975238779568176) (lf 9371864818334892130348) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942032) (lf 1130533260654116912) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293049477) (lf 3375457) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189316623) (lf 783720903363379244) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399305) (lf 7822338327135587500096) (lf 14027399305) (lf 14027399305)) (node (lf 1908841) (lf 1130537660848177232) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 105563317362752) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 6641602571436743295004) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 891789696731144204) (lf 15101206733) (lf 15101206733)) (node (lf 7852679253) (lf 7674584201973245181964) (lf 7852679253) (lf 7852679253))) (node (node (lf 85837127663780156267462668) (lf 900806791725080606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 7895990176750040891422) (lf 516139) (lf 516139)) (node (lf 1008923978503880856) (lf 891797948437413910) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358887647) (lf 8560226090190170095654) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 1153051262549065832) (lf 13355901063)) (node (lf 828759099600830600) (lf 963880284506996808) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 55530505183301) (lf 9371765740242601426990) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891))) (node (node (lf 10671480967) (lf 3408241) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 1008901984243941422) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132727140421) (lf 9371900864724097204300) (lf 51132727140421) (lf 51132727140421)) (node (lf 893005) (lf 1108015258624950299) (lf 893005) (lf 893005))) (node (node (lf 1237015) (lf 139648178307139) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 8264925057125391384604) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544308438262509879364) (lf 747682759824424974) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783987) (lf 1153022669609173012) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330141) (lf 783720904101576748) (lf 4362330141) (lf 4362330141)) (node (lf 1466523) (lf 7896071241543333707806) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130500274499485732) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 1153030368069730352) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 8707908134668730171440) (lf 548869)) (node (lf 158336117375004) (lf 864785690750451747) (lf 158336117375004) (lf 158336117375004)) (node (lf 9224227824150015983770) (lf 7896107270340352737310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1130512369127571492) (lf 2056395) (lf 2056395))) (node (node (lf 1188989884648439812) (lf 3277113) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044936280432214152) (lf 954875276826345539) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747322053) (lf 9371810776238875213870) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1130537659237564472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1433743) (lf 3342709) (lf 1433743) (lf 1433743)) (node (lf 8781505959783715618958) (lf 918833290231250996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 9371954913417183887446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1130537662861443182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044238822162438) (lf 774708756574732316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 7527082315773431414812) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916741) (lf 882790748645785614) (lf 14295916741) (lf 14295916741)) (node (lf 17114783927) (lf 9003074038853966594068) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3391763) (lf 8560181064089500958776) (lf 1335443)) (node (lf 12148121765) (lf 878307492130979886) (lf 12148121765) (lf 12148121765)) (node (lf 12685058205) (lf 7379481350381815316524) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045))) (node (node (lf 1646729) (lf 3162439) (lf 1646729) (lf 1646729)) (node (lf 26941055082509) (lf 1144031966183538774) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 7527136372163099492404) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1130537660042870852) (lf 15906676933) (lf 15906676933))) (node (node (lf 96766553849992) (lf 3383707) (lf 96766553849992) (lf 96766553849992)) (node (lf 1581233) (lf 918844285347528776) (lf 1581233) (lf 1581233)) (node (lf 8707854109071898132620) (lf 882790748243132424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 7231916385199915925512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782210711) (lf 918841536836894748) (lf 118209782210711) (lf 118209782210711)) (node (lf 171528109367350) (lf 8265042150715703230492) (lf 171528109367350) (lf 171528109367350)) (node (lf 14430134471) (lf 738675560972320788) (lf 14430134471) (lf 14430134471)) (node (lf 16577798329) (lf 1153035863883120662) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13221568645) (lf 3178785) (lf 8707800059272789360708) (lf 13221568645)) (node (lf 12282355879) (lf 864791188510081078) (lf 12282355879) (lf 12282355879)) (node (lf 17114341567) (lf 7527136367765052981292) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1130504673351368752) (lf 14967038111) (lf 14967038111))) (node (node (lf 10537246859) (lf 3359063) (lf 10537246859) (lf 10537246859)) (node (lf 130304007577741) (lf 774706007527227422) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 8265042165009354391606) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1107994370387132486) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801122323) (lf 107213927677996) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864371) (lf 6420178592157042720796) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074081079438) (lf 1130538755527983112) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7047094321) (lf 8560181037701221892104) (lf 7047094321) (lf 7047094321))) (node (node (lf 237595) (lf 783713201077731358) (lf 237595) (lf 237595)) (node (lf 1515701) (lf 7527046288075924013086) (lf 1515701) (lf 1515701)) (node (lf 1843415) (lf 1130534358286712852) (lf 1843415) (lf 1843415)) (node (lf 208914994790460) (lf 7674737337554715590692) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 8781695128555888640080) (lf 2617434119)) (node (lf 15637733513) (lf 954870336271843392) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620096901296) (lf 6715425586424339398702) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843843) (lf 1107982275759226928) (lf 843843) (lf 843843))) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 954857689203769388) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167996939) (lf 8265096213702441074752) (lf 5167996939) (lf 5167996939)) (node (lf 1908937) (lf 1071984265065775208) (lf 1908937) (lf 1908937))) (node (node (lf 117108257235077) (lf 112160387203139) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 7822194192156302082076) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 1130531059214909452) (lf 15101206733) (lf 15101206733)) (node (lf 16443662549) (lf 7674584203072756809742) (lf 16443662549) (lf 16443662549))) (node (node (lf 990895282651873420) (lf 954852741804097566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 7379508364282998194206) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778315) (lf 1130531059885998102) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 9076870032243798425638) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 9003074054247129382960) (lf 77978150488493595035746308)) (node (lf 352291) (lf 900814488306475052) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 7896125284738862252062) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1130531060825522212) (lf 6510321749) (lf 6510321749))) (node (node (lf 1122439) (lf 3473723) (lf 1122439) (lf 1122439)) (node (lf 7181017131) (lf 1008918477656555596) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 7822338317239982850094) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 891820483057057819) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 3342711) (lf 11745222791) (lf 11745222791)) (node (lf 3288719405) (lf 864791194214334518) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939107644646129676) (lf 698139315229851656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833036972) (lf 140754334629998) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118207768879251) (lf 783712101566103580) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 7084369465202851627036) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 936833944174329870) (lf 14295802005) (lf 14295802005)) (node (lf 140204310421687) (lf 7674584207470803320854) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 3277079) (lf 8707800052675719594040) (lf 872488965)) (node (lf 15369412773) (lf 1008901980485607470) (lf 15369412773) (lf 15369412773)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3375433) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 711654513232298012) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 9371810779537410097204) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 140754334285892) (lf 15369543845) (lf 15369543845))) (node (node (lf 114361021612168) (lf 3506559) (lf 114361021612168) (lf 114361021612168)) (node (lf 7717953587) (lf 1144024266716463176) (lf 7717953587) (lf 7717953587)) (node (lf 14966988999) (lf 936833943771676680) (lf 14966988999) (lf 14966988999)) (node (lf 16040911023) (lf 1153018270757289992) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026202252887867526) (lf 963856087936163868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 8265060165114212745244) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577650887) (lf 1130500273425743892) (lf 16577650887) (lf 16577650887)) (node (lf 17248985273) (lf 1153052356557783062) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11074183301) (lf 3326241) (lf 9076861041537218084932) (lf 11074183301)) (node (lf 100617059360903) (lf 963877534855512118) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 9371810775139363586092) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130512369932877872) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3539287) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 864778000074801182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 8265105215404137693238) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 140754334302278) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836931262867980292) (lf 107214061895726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 7379409283991684235292) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 698139315498287116) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 1153035862943596552) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1286299) (lf 819744752982736926) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 9371720695450234617886) (lf 12953526425) (lf 12953526425)) (node (lf 1745097) (lf 140754333892628) (lf 1745097) (lf 1745097)) (node (lf 2089087) (lf 9002947946860493013028) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 9003074071839315427408) (lf 10134560903)) (node (lf 12416491657) (lf 1008911876090257472) (lf 12416491657) (lf 12416491657)) (node (lf 680003) (lf 7896017207143898185774) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 882806692436803640) (lf 1990885) (lf 1990885))) (node (node (lf 1215988393071165446) (lf 3211625) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 91276186993368266130636814) (lf 810743600639279150) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 9371954901322555981888) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1108013062084804712) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136348821) (lf 116561320018004) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 6641611578635998052380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 7674584206371291693076) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4228112399) (lf 963877533244899358) (lf 4228112399) (lf 4228112399)) (node (lf 1548443) (lf 7084369466302363254814) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1130534358420930582) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 7674728336952530599984) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1153052358302613552) (lf 1597573)) (node (lf 1400995) (lf 918841537910636588) (lf 1400995) (lf 1400995)) (node (lf 499765) (lf 8265096195010743402526) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 1130537657895387172) (lf 6241820749) (lf 6241820749))) (node (node (lf 10268778629) (lf 3375425) (lf 10268778629) (lf 10268778629)) (node (lf 11611234443) (lf 1144026468625399884) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1130517868833275972) (lf 7852564549) (lf 7852564549))) (node (node (lf 14026924173) (lf 3375485) (lf 14026924173) (lf 14026924173)) (node (lf 106114751783085) (lf 1008906382290452534) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 738675560167014408) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 140754334695542) (lf 8523735147) (lf 8523735147))) (node (node (lf 100615582834823) (lf 819744752848519196) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 9371765730346996776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1062934733740933134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 1153022669743390742) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 1153052358839484472) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 878307492533633076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1130533259983028262) (lf 8523604055) (lf 8523604055))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 819740904289386524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 8265060178308352278580) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079))) (node (node (lf 82814444134824463330082835) (lf 89620667891740) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 1144026465739718732) (lf 12148170899) (lf 12148170899)) (node (lf 16040730767) (lf 1062924286098104328) (lf 16040730767) (lf 16040730767)) (node (lf 7449976913) (lf 9002839845076273135624) (lf 7449976913) (lf 7449976913))) (node (node (lf 10268893333) (lf 1008913529384468508) (lf 10268893333) (lf 10268893333)) (node (lf 12953526455) (lf 9371900838335818137628) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 1130512368053829652) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105577) (lf 7305703376888051138596) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1153056757691367492) (lf 1105927)) (node (lf 12416508069) (lf 1144014369366499382) (lf 12416508069) (lf 12416508069)) (node (lf 4362592313) (lf 9371846803936382615596) (lf 4362592313) (lf 4362592313)) (node (lf 15101305041) (lf 1130531061630828592) (lf 15101305041) (lf 15101305041))) (node (node (lf 11611119757) (lf 3473755) (lf 11611119757) (lf 11611119757)) (node (lf 8707709976289488437388) (lf 963857191877132318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 7896107289032050409536) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1130533262801600592) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 100065759223862) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 8264852999531353325596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 1130500272888872972) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 9076861008551869251592) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 864777994370547742) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 7379481342685233922078) (lf 499755) (lf 499755)) (node (lf 15101141145) (lf 1130504671606538262) (lf 15101141145) (lf 15101141145)) (node (lf 1720444884026638398) (lf 9076861023945032040484) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 15637881009) (lf 918844286085726280) (lf 15637881009) (lf 15637881009)) (node (lf 1728707) (lf 7379517380278345973806) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 936849887965347896) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 3359083) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 918829991696367662) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 9371900862525073948744) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1130534364192292972) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 123155503644739) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 7527055294175667142684) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 698140415144149006) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 7305739396888977145876) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 999903581552459926) (lf 1144003926154002462) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 8264961087021922041886) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 7674737344151785357360) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 8560172056890246201400) (lf 1597575)) (node (lf 55528894341157) (lf 1008900880973979692) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 9371954882630858309662) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 792724804284579878) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 1144030862041055299) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052551) (lf 7896026217641687826484) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 1130533261996294212) (lf 16443580645) (lf 16443580645))) (node (node (lf 11879424137) (lf 3473789) (lf 11879424137) (lf 11879424137)) (node (lf 12953460911) (lf 954868684320047168) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 792718755695558664) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 8559964864919107715080) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532435) (lf 864776894858919964) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 1130537656418992142) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001705) (lf 1153029266813255702) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 8707755023276515573828) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 963869282075697204) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341855) (lf 7084369473998944649260) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 1107976778201088038) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217805837) (lf 3244369) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 954848893110747164) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532526851584983048) (lf 7822284278442500816950) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 86871619690526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 1008923974476496982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040648847) (lf 1130534357481406472) (lf 16040648847) (lf 16040648847)) (node (lf 7449747505) (lf 8560172030501967134728) (lf 7449747505) (lf 7449747505))) (node (node (lf 12416393365) (lf 774708756708950046) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 6420241643651337650206) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 1130531059751780372) (lf 14430150857) (lf 14430150857)) (node (lf 2089211) (lf 8781442902787499622436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 9076861042636729712710) (lf 4764803079)) (node (lf 11879637129) (lf 918839882200670272) (lf 11879637129) (lf 11879637129)) (node (lf 869299194305118384) (lf 8265096202707324796972) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 1071953478740197424) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060967) (lf 819749700382408748) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012041) (lf 7896125303430559924288) (lf 15638012041) (lf 15638012041)) (node (lf 7047258185) (lf 1130538760359821392) (lf 7047258185) (lf 7047258185))) (node (node (lf 86321931657349) (lf 107215269855296) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712333) (lf 891797947766325260) (lf 1712333) (lf 1712333)) (node (lf 7852679221) (lf 6789194529629104635916) (lf 7852679221) (lf 7852679221))) (node (node (lf 121506572181645) (lf 900827138461597726) (lf 121506572181645) (lf 121506572181645)) (node (lf 516123) (lf 8264925058224903012382) (lf 516123) (lf 516123)) (node (lf 778333) (lf 1130512368188047382) (lf 778333) (lf 778333)) (node (lf 141304358887615) (lf 8707800042780114944038) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 9076870070726705397868) (lf 13356032135)) (node (lf 1044936280432230564) (lf 1008916274136809539) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 55531042086981) (lf 7527136368864564609070) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1062950677531951160) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3457393) (lf 11745222791) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 1144009973065302062) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 8265105227498765598796) (lf 59928820162629) (lf 59928820162629)) (node (lf 892973) (lf 1108015261108060268) (lf 892973) (lf 892973))) (node (node (lf 30238650327059) (lf 139651064201342) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 9371729701549977747484) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200348022960848916) (lf 1130494775464869902) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 9002893894868871446548) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813789) (lf 878297596391964716) (lf 6509813789) (lf 6509813789)) (node (lf 2056371) (lf 8265006123018195828766) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 1130504672546062372) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 8560226095687728234544) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 8781695110963702595632) (lf 90119)) (node (lf 1335331) (lf 864785697394393132) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 8265042151815214858270) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 936838892849070116) (lf 1663131) (lf 1663131))) (node (node (lf 145140366778374) (lf 3309881) (lf 145140366778374) (lf 145140366778374)) (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 7527172397661583638574) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1130538758749208632) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3162487) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 963869286505037876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 698134917183275016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233612) (lf 1108016360619688046) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10256777044239291965446) (lf 774704902311346204) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93694038668630720082395158) (lf 7822230220953321111580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 1130511268139532302) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 9076861015148939018260) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3195157) (lf 9002902921859335503928) (lf 1597587)) (node (lf 11611185285) (lf 900827139535339566) (lf 11611185285) (lf 11611185285)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 891803996086911014) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490135177) (lf 3227975) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416805) (lf 1144037461594194016) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 7822284277342989189172) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1107993268392067099) (lf 15906676901) (lf 15906676901))) (node (node (lf 114358739894408) (lf 3408255) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466419) (lf 954873082366558280) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 7305703361494888349704) (lf 16040943791) (lf 16040943791))) (node (node (lf 6715326495144419672198) (lf 954852741669879836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 171528109367348) (lf 9371846795140289593372) (lf 171528109367348) (lf 171528109367348)) (node (lf 14430134423) (lf 1130493676355878932) (lf 14430134423) (lf 14430134423)) (node (lf 2023609) (lf 1153049058022850582) (lf 2023609) (lf 2023609)))) (node (node (node (lf 10000375941) (lf 3211553) (lf 1153035866970128452) (lf 10000375941)) (node (lf 11745419399) (lf 900827140072210486) (lf 11745419399) (lf 11745419399)) (node (lf 12819292335) (lf 7822284272944942678060) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 882802294390292528) (lf 2089183) (lf 2089183))) (node (node (lf 11610988683) (lf 3408215) (lf 11610988683) (lf 11610988683)) (node (lf 130304812884133) (lf 783713206781984798) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399367) (lf 9371846809433940754486) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465157) (lf 95667712540707) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 6641539521041959993372) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978771065159822) (lf 140747891343368) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657385143260479568) (lf 1153030365385375752) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 253979) (lf 878297595452440606) (lf 253979) (lf 253979)) (node (lf 12416622745) (lf 7822194193255813709854) (lf 12416622745) (lf 12416622745)) (node (lf 1761481) (lf 1130537656821645332) (lf 1761481) (lf 1761481)) (node (lf 208914994659388) (lf 8560226089090658467876) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 9076843033735778336848) (lf 4764917767)) (node (lf 12416589989) (lf 963875879145463872) (lf 12416589989) (lf 12416589989)) (node (lf 565315) (lf 7084360467899201519662) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1130538758212337712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603750411) (lf 3309923) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770711055) (lf 963864888458526764) (lf 34637770711055) (lf 34637770711055)) (node (lf 12175328511995280900106) (lf 9371900858127027437632) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 1130534363923857512) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 112163273506892) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 7895981168451274506268) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1062934733606715404) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 8707800029585975410702) (lf 16443662517) (lf 16443662517))) (node (node (lf 8117414155484147122316) (lf 954849988058832926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 7527082316872943042590) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 1062934734277804054) (lf 778267) (lf 778267)) (node (lf 17249067233) (lf 8707691961886615994416) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 9076861030542101807152) (lf 1106053)) (node (lf 417827) (lf 900827139401121836) (lf 417827) (lf 417827)) (node (lf 532541) (lf 8265060166213724373022) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004103) (lf 3506491) (lf 13490004103) (lf 13490004103)) (node (lf 3154468875) (lf 1008918473160097859) (lf 3154468875) (lf 3154468875)) (node (lf 8412634141899923931268) (lf 7896125293534955274286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 891820488761327684) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745353871) (lf 3449251) (lf 11745353871) (lf 11745353871)) (node (lf 4362477615) (lf 900819991233364022) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 1130484879457419272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 1130538762775740532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421443301511) (lf 878297595318222876) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 7527091322972686172188) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416725) (lf 1130517865209397262) (lf 16443416725) (lf 16443416725)) (node (lf 140204310323383) (lf 7305658333195195957270) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409359877) (lf 3293463) (lf 8707908139066776682552) (lf 1409359877)) (node (lf 15369281669) (lf 1008913530592428078) (lf 15369281669) (lf 15369281669)) (node (lf 4362592287) (lf 9371729710346070769708) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1044926383417786406) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3408201) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 774704908015599644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 7527172400960118521908) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 936857584546742342) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114361021595784) (lf 3539327) (lf 114361021595784) (lf 114361021595784)) (node (lf 3691405331) (lf 954875281389813836) (lf 3691405331) (lf 3691405331)) (node (lf 16040730823) (lf 1130517864806744072) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 7231952413996934955016) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026205551489900678) (lf 963877533110681628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 9371864809538799108124) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 1130504671472320532) (lf 14430036119) (lf 14430036119)) (node (lf 2007273) (lf 7674593222366639472676) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 1153051260133146692) (lf 13221666949)) (node (lf 127005875364007) (lf 1008906383028650038) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 7527172396562072010796) (lf 17114325167) (lf 17114325167)) (node (lf 6510338129) (lf 936845489918836784) (lf 6510338129) (lf 6510338129))) (node (node (lf 10537246853) (lf 3359067) (lf 10537246853) (lf 10537246853)) (node (lf 8707655931444491223180) (lf 900806797093830686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512009) (lf 9371954895824997842998) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 1044949473161969744) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981059645083369476) (lf 98966986489908) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325255864341) (lf 7526983236581629083676) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 738675560435449868) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 8707908112678497615880) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 819741998096760862) (lf 1302683) (lf 1302683)) (node (lf 1515673) (lf 6641611579735509680158) (lf 1515673) (lf 1515673)) (node (lf 14295834777) (lf 1130494776001740822) (lf 14295834777) (lf 14295834777)) (node (lf 1720444884563640414) (lf 9076734923155465437220) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 9076861048134287851600) (lf 11208302727)) (node (lf 15637880997) (lf 1008913531800387648) (lf 15637880997) (lf 15637880997)) (node (lf 1614019) (lf 8264952088618760306734) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1130511270958104632) (lf 1876163) (lf 1876163))) (node (node (lf 1215997189164187654) (lf 3260777) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 91277957943850287122169894) (lf 819750799894036526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 8265060189303468556360) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 1130538761970434152) (lf 15906726059) (lf 15906726059))) (node (node (lf 6641530511650192507012) (lf 117657945423939) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 6715398554930970476572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1098963530625744908) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 6789194534027151147028) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 1008895937332641822) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 7379517371482252951582) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130537656955863062) (lf 1810643) (lf 1810643)) (node (lf 141304291655872) (lf 8560172052492199690288) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 1153055656837546032) (lf 1138823)) (node (lf 1466531) (lf 954857684640227372) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 9371900839435329765406) (lf 4094009373) (lf 4094009373)) (node (lf 761941) (lf 1130538757407031332) (lf 761941) (lf 761941))) (node (node (lf 1122437) (lf 3408193) (lf 1122437) (lf 1122437)) (node (lf 15772000427) (lf 963886874261880899) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858498) (lf 8265105211006091182126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 1044942876092203076) (lf 7852564517) (lf 7852564517))) (node (node (lf 11879440521) (lf 3391869) (lf 11879440521) (lf 11879440521)) (node (lf 11879702701) (lf 1144014371111813174) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 1130493675550572552) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 1152998479547695112) (lf 7449960495) (lf 7449960495))) (node (node (lf 118207768879239) (lf 819740898585133084) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 7674728322658879438870) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 1153055657374416952) (lf 4630618117)) (node (lf 1368103) (lf 918833285130903604) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1071947981182058534) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217674763) (lf 3440973) (lf 42334217674763) (lf 42334217674763)) (node (lf 90673421238057828838834188) (lf 864776900563173404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 8265096207105371308084) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1062958374113345606) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 85772108062748) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 963886878691082324) (lf 16308936883) (lf 16308936883)) (node (lf 16040681671) (lf 1062934733338279944) (lf 16040681671) (lf 16040681671)) (node (lf 7449976881) (lf 1153022668803866632) (lf 7449976881) (lf 7449976881))) (node (node (lf 10268893321) (lf 1144003926019784732) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 8265105201110486532124) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 936833944576983060) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105529) (lf 7674638258362913259556) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 8560226107782356140102) (lf 1006706695)) (node (lf 11208532105) (lf 900827140743299136) (lf 11208532105) (lf 11208532105)) (node (lf 4362575929) (lf 7822338316140471222316) (lf 4362575929) (lf 4362575929)) (node (lf 17248821469) (lf 1062946276330831899) (lf 17248821469) (lf 17248821469))) (node (node (lf 13758603405) (lf 3490139) (lf 13758603405) (lf 13758603405)) (node (lf 1433647) (lf 1008893188150919198) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 8265042170506912530496) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 1071971070926241872) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235091) (lf 105563317338147) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 9371657643955939688476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513262256791060552) (lf 1130504670935449612) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9224480056519836713138) (lf 1153051256106614792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329101) (lf 878307491057238046) (lf 1946329101) (lf 1946329101)) (node (lf 499739) (lf 7527055295275178770462) (lf 499739) (lf 499739)) (node (lf 1843353) (lf 882790749182656534) (lf 1843353) (lf 1843353)) (node (lf 14093884494345342271550) (lf 1153051257985663012) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 9003074085033454960744) (lf 13355835527)) (node (lf 15637815433) (lf 918844288233209928) (lf 15637815433) (lf 15637815433)) (node (lf 1613893) (lf 7527091332868290822190) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1130517868027969592) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3285391) (lf 11745222795) (lf 11745222795)) (node (lf 131404458762415) (lf 954858788715397166) (lf 131404458762415) (lf 131404458762415)) (node (lf 42336231399437) (lf 9371954905720602493000) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 1099008061853302892) (lf 7315742797) (lf 7315742797))) (node (node (lf 7822230220957683957892) (lf 123158389784672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 7822203199355556839452) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 1130485979371716622) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086116386390070) (lf 8560117993903508357140) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 999903581552459918) (lf 1144001175226966046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056383) (lf 7379562407478526738462) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 792723697592205339) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 8560181059691454447664) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 8707746009480191049784) (lf 1204363)) (node (lf 10773132750418740527108) (lf 1008913530458210348) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 6641611587432091074604) (lf 12953559213) (lf 12953559213)) (node (lf 761885) (lf 1130500274633703462) (lf 761885) (lf 761885))) (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 1008923970718318659) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 1071964473856475204) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026907785) (lf 3506557) (lf 14026907785) (lf 14026907785)) (node (lf 12953460909) (lf 963875883574804544) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 1130500272620437512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 6493992579054663139336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782145171) (lf 878307490923020316) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 12617996332616565440534) (lf 1130538755930636302) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105591) (lf 8560181045397803286550) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9002902928456405270596) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 1008905283517022260) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575607) (lf 7896026213243641315372) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 1130538757541249062) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887652997285959254020) (lf 3375445) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 963856092365504540) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 7896071254737473241142) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 107212988153886) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1144031963297857622) (lf 1482805) (lf 1482805)) (node (lf 16040845455) (lf 1098963530357309448) (lf 16040845455) (lf 16040845455)) (node (lf 7315726417) (lf 8707745983091911983112) (lf 7315726417) (lf 7315726417))) (node (node (lf 12416393353) (lf 774706001822973982) (lf 12416393353) (lf 12416393353)) (node (lf 106115288703129) (lf 6641602572536254922782) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761493) (lf 1062934734143586324) (lf 1761493) (lf 1761493)) (node (lf 2056435) (lf 1153018272636338212) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1153051260267364422) (lf 1543626759)) (node (lf 15637815463) (lf 918841539252813888) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151800) (lf 9371900847131911159852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1130534360165761072) (lf 942181) (lf 942181))) (node (node (lf 112711552835717) (lf 3473761) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060943) (lf 864785696656195628) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 8265060184905422045248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353597059760200) (lf 140754334384208) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339658901) (lf 109961363914819) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 7084324429206577840156) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712329) (lf 936833944040112140) (lf 1712329) (lf 1712329)) (node (lf 7852564533) (lf 8707800028486463782924) (lf 7852564533) (lf 7852564533))) (node (node (lf 846763051944411276) (lf 918823944785068062) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 9371729702649489375262) (lf 417835) (lf 417835)) (node (lf 761931) (lf 936833944711200790) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 1153035864956862502) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1122313) (lf 3178809) (lf 1153052362329145452) (lf 1122313)) (node (lf 1044931881714614408) (lf 1008916280780783688) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734412128261) (lf 7822284274044454305838) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 1130533261190987832) (lf 1925283) (lf 1925283))) (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 819754098428919860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 9371909871923351961676) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130538762238869612) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371463) (lf 734173611149213724) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508519) (lf 6715425576528734748700) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879316) (lf 792718756098211854) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 9002902902068126203924) (lf 16577880247) (lf 16577880247))) (node (node (lf 6510092319) (lf 810742501865848876) (lf 6510092319) (lf 6510092319)) (node (lf 1400987) (lf 9371810767442782191646) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227a7e3d20f1f8d4836027920ca4271afc8c3521184161b0c121520f8f6a3f42906c4d7092145ce105837d22e6021a905c2db0481482645491f70481481e4099205912622ac8be520388a2192c0fa520191e21b7a8ffc37d069e44cc8e151fd801e007435491fb8b1612428fcc58d02e147ae8f58864a37f082c1be8183237e090a8fbc8d910c547d633d87308b571a2436f45a78b56169c30451f38dbe47c68a388eaa3df0b7412051ed8e763eda8f5c893115612628aac471098a45523a9c7530d521a128f4c6a90b16455a854c46f2151479e02c8185000602128f2c6b50e9e1de42cb859b1f8a11c403e86d70946129426091e1099e3f0c4788f2111b2016401988110109478e1c291c2a3c3129426086df0d1a3f0a8efc031005a3d6a8eec6bf0b36126a8edd1b700ba23c404291d991b220421cdc6d300e2128a1ccc39907e20e6a89ac2092269470e10591c2a3af040c0d551d584160b6c12080eb23a7217c8e8c9091041473e3408675239b16bc25151cb8022003c0d351c9801e06a28e3c20b048247168b88084a3871ae40328242a383082c099837d048606148dfc861237b23dc41643738f061e140d5436f86e60fa41b750eb8c76196a0d7c44f21d506ae0d7801903551c4627485428e1b04dc0b7466b8e2219ac38651bb856a46e648e886b91fe21aa8dbc6b70dbd46d614482f0a3671ab411a45878b0e18220fbc3ed07ce18fc0fb51b1820e00a2128c449089a09428d7cacd15920e8456551ad888e0e4a8d5c137035146a6334866b0e61466e352851d0e21428685082f090d3466c43451a78d4a435a8d2c6b900d2468e36f91a18fe623aa110c209006a0ab4110519f826e05d28cec3c506d5400632086089ffb3ffc80087331ff9454619483e522a224528cdc919124d430e0e790c30c11466636a82508a1f110428751978bda17c42a051958796118a8c9c92f11230f9444e8890a3230e2443dc929121e21ea876c44d21d945be8b788ea83cb07340f2518f879611728c6c51d0e0d462e2b58756a313085414a8028a2c712648b18086a30f01748b3518586fe090a8c1c0ff0259460602e803122cd45fe40487f38fe6229424c517d8d861266234849885ef0bdc3ee8730a2f717f42a1517987da0ffc1655177809e05c28bac2130da21a128b9c24322e34294404516f8fe6229424c516d81062146428916b9226202a8b4d0a511d5459e234849922cb020c8b1c8a5122220228b0c4b9095a34aa8afce850696371a8aec06b0a85456e2bd91599236230e48788c2a2af11bc26c9155808a12423aac6850f7e1d54304515381fe00a28a8c9251111453e216845aa29b103c3e2514b8c221f0a240c467090145264279147922222928a2c5f50c0e14828a1c2090441450603580710a8544fe03a913aa27b10543e2513b80fa150a89cc4670d1a12cc240513789d2148289ac34b0d1e00e41115133874644c642d891110fd44be09b8170a25b192c22887e2a1571124855512b8c4a1214290512988321c043e441f5839e07d2287c293062a0c0a284c5090bbe143a893c60d0ca1119630d86fb213105e627687c10c8e1c8c3f183f30de505ce0b9801102f1118e23283e708c51fde027848c8feb00343fb87f4a24b424c46d5123862a4342890c44f0fc9447e34f848aa23b1a3c110485988e2216288dc5ad0945197e3bc865f0dbd446619d8404a22f18942925115809e05d2889d1011101444648888ea8fcb1ef43f2488591ee2212887c46f04220144014510d8cee19a424985590921146e352851b0915442e31286089207441c36f48279226209a3fec7fd120544266cd8d990c11441e88088eca20b1ab4028848ea207236445051019226214242cc5af098e128a3ffc7ff10b102ce0e980b2a1ff1884274855b0a4143f61138028a1f714c42978302a1f31ef412886d10daa1f9287bc21304a143d609b81a6a1e7109c0f150f182d6056c014416582ae059401450ef9c9e14c472541e38c4e078a876c649039e043c0fb50df839a437a875c7bd0c8e1cbc3f150e984261b5c12850e78842118240cc909103143760e690dc905323dc41450e59226227a462c9251189438e48c8868a1c3245c46e48cb918a249448a48c991c6232a400c8011191437e31490dd8842079286dc8a111b2215a844c6292111002600480010d1a120436f90d9913e244c47650d78dd61c2286ac319219d23e647c874a924721d4487891a91fb0a4c17f48f99246249447c4803900623f285dc4172175434e8498914a1a3107c22e50cf87921172866c3bf2119432e10a82170809432614982d0a15b10ac8564835923220d2863d0b308b5431611284230595430e09d81f4a18311cc23a8608a17f159c2d05097a12e1d3285ec6fd056942ee30f90b98dfa1f2285bc333216b0a4c2118404a167245c44b50b1884a057c84350af83ca07842128174a15b0ca41c450ab839e06440fa50a98d521242853c84f214b244442d50a3925e226e22d8807900e226a850c7d5125621ce47f887290df2494437509f826e00a284ec1cf03ed426e1158280a1331d2c3e4909791f6245e48c8916907f249441f5095925a210e4718842a1272494491509187d20e52847c3bd211b107422e508b88460b32844c1cd01c2109c0f24805900a20ea0f1c1cd02c2078a843c1cd03c5421637983ff0c11) (ReplayFast.packedGroup 6 0x165c0d648e583d603b605480ec826324047e2813124c63f02098cfc70d6e45bc25284a91f8611bc2c687f7000647a47e691570ce21a947e48faf037649947c6804106fa48c442d891110fe0e8c19f8fd102ea1e7c09888e51f9d4996020806d24bd3f267e480031f8e09743a08fb6a4bf04dc897802901ae18a42758524a47713a429248318e9e166c1c288309203498c48051eb8d6e47aa8b7cfc70d6e11a494180031f8e1adc23491e91f861a348b7523384c2000a8dfc6b72341381e052800292033f047b68fc71f8a1adc00191bf09523f0c8f48fcd0ec606dc7c68133120223963a783810b3620c60c2877911ca20c23b1cf6d1f82000c7e38fc509523f0c8f48fcd069e0dbc022846f094a1b6c703876304fa04747ad81d7156648dc0f0862909191d8e3b18901a4de3f3a3b1c0031f8e3f142548fc304ba3edc7e091e91f9a1a2c3a78459074e2204489874112023f243b186a50aea455a8efd18522d345a436f51bf800646fc7c681b723be3f0c7e28fc723f71a3435b91a2a3bf000c8f484d92475473e3cf8462a37f3f1479091be84a3084c12881f0a37f000c7b68fc1237e3ebc12e80a51f823edc22c923b16321eac23151bf9f8e47dc8ff91bf1f9d473639d8fcaa37f1e647e64f218142000a704c0ef01523d6a486c4e90a81000e7908fc70cbe129425b84b11f863f14237800300aa016c02c8faf1f1a124636b91cc8007498c7908fc70cbe12dc7e1846f09623f1425291cf0b1a013c248866900063e342d7927080073c847e3865f096e3f0c23791cf0b1a129402784910d523f343fb84b11f8a3f047048e070006165c2d485ad0b4a3f3c35a83810e9e1de4483890d1222224c43f883109d20e8c0c28609067e04c4314817680073c847e08fc70cbe12dc7e1846f239e1634252804f092219a42588fc5094601dc03e8f651f5e1ae4918885b122220240f58081000646fa8e7c65f094a3c847e384b71f8612c47e28fc108de3db48ef85af00f6128c8e786690da61b5c7e78faf2266494c19f8fcd23c3162c3b651df9f823c847b6865f1f8e12c47e28f8d0266477c2cb85ad1f9e1ad41c081851062224c48687790e9e49a28efc65f094a3f1c79084b11f8a3f047b684b71f863e34936846f0db6128c36b828091e72374460c9191181204610982808b23236440880868b0f16442c3465fa4ca3edc7908fc723be23cc2cb85ad0b5e3f3c7c691fb1f82197c1c291e0a3f70e0432fc65f112649da32fc6b50cbd23ce9328fb71e4248cc479805b23c3096c7d748f3a4be477c9408f8d00f648cc0dc84711f8e204c408927d112623647d788f310c6082c35c824306ea06b400886df23c21a1c345868d1f9a47ec7e1448388ce120a940d25f24663f1c40888d910c649f47d791e30f4e3f3a93ed23324ca096c7db52339f8248cc92fc0871e4148ce8ef847124ca3edc7908fc71026497c449805500b6016402b88f31f5e3e347b286d705e6128c8cc9232a4bf477c23892651f6e3f1c409881111262364479886324be01ec93e8fcf0d6a46148f08faf0dae128a93ecfc70da6495c8f086b30d723f2c9408faea4f7082c121525f902223644318813112623cc8ef84711f8e3e349188faf00fa1b5c93784a32467497c7e7523184161ae491951df9f8a49f4790805d24f622a446c88f12462477c041527b9e42017493d52319f8e499c8db8fcd0d1a3f0c2c5804b246149f693e8fc4a5073f34345916fa2de46da940c2f523314826105922505d6482293fc6b722fd466603c821307224662918c46f1f8e1adc8db85ab0d0e48c47e4527d9e4201744098893115649ee7e392798d6e126232fc8f3121a197a93bc8131062479a93ac04f005149ce36d82848213042401451ef841647ba938c07b094549be3cf8fd0a4db3f1c03e91fd1f5e47fc7e6526b8d72482a057c0af0c1149a67e687ab1fa1499e34591b6a4cb3f1c18486db050a498e3db8fd0a4c300bc042525f8d6a478292ec6eb0e0d44863979120a4b745c4040525990ca199c44988e8a45701ec915525788e201ec2db84a2a38301948e05131a2620e9292ac04f0922123c2c88548a483016c920488791b2221a925c85f121220849255253869e44ca2a4c4e90c1115162a285f90a91494634a85790ec544ce1bf91332309493e077881f9222207a906c69f24192416432876311262412926c63d0cb5492e0f580f2a493191c860520d8b1a4832444c92511120f92905c20b2415491e0f58186a48b0df4908520580d248149085243a3a603ba920c6c1230a1d3c3bc88e510c948fe3c58398a47b01a48c29205a40a219291dcf6d1f823f341b7834f160548e62378490a3a31264453c0ef23a2229a91bc62703c148d67e08fb708b22c6422e908f08422ae438681d71ed920ae488882aa4670df412152318a3a124a913c46f0096489a903d207010948be2748546a30b082c8c2522d82660612915c6c908e213348e652298cee19e401451f788d20e148ee921123ee22a2913c51d091d446e23886c7099a446a912c6bb0931488e02e8498a4431dec342521f8c8e1f92472c8931219228648988e50ccd1ff63fe88a0a43b2444483521b8416016c8c2c6c123090226375870a810f021c0008088a433119c0198482a42f02d4097520d88de483290ac6c3230d483e14d8404a2d714f4096489fa2d6)) (q (ReplayFast.packedGroup 6 0x3ea2940d28720ba01c4267827720f2048c837873920fa44742d792811f514a1e93581171ed2048c8378063037609dc1398269011a41e48188fd5095a1a3c8e68fa9026e216a942c25f20f14a0e8808222a50305ec12e8273014202947f0839920620df4587527da3823ea293bd0a7246149c64148854a4130df4904526f82be1094936c629210d49ae12e8fe08a531a3c36f45238a4617c429452698d8601a416e8864a4cb17b42a0526385f61b4487b5257826e46c48d5525587661172929c86b1049229e03188a505be229a7dec7450e723ef22ffc33306d117de14d868481e717dc2ff854681e303cc00380f0a49717f43038542a48f112c20252458d4a1c1a920c3eb03c948de0329230a2231a34888523588a619343f7523391d6489e8a38858a44b192c84e52118d1a1b7a3a9c6eb0ea548263468242a3ef1a2c36f50f9806e43e28f9c7a3073147b634a8482a3bf1d1400151dd8b1a48e20c1c1330305476e16d8fc2a3ab1ed423151d38842421a8e6c37d240946ce19a813ca317084c014517d8c7e07ca8b4c6a5247542a62c990a889d713ac05951339c063814304512d8c9207ca891c4ff09014486030926aa23f1ae4120511d8d9e128a882c24123a603ca87cc4ff227143a60318fc090cb219442c50bd8d4a123a857c1371ec942b637187a30f5e42163ab86849f9f03140144fcb924e245c85d484b8c7e427240dc84b10353f1e31181e09f8b02a41758fc381de474c1204fc190b21b0c16d8865915621941204fb78c761c427d7c7b51f7d3e36324845121393db65908ad703f62b027b2c1a9035a1124324909c9eb71b5c2514f218d92128a704c0e70fe9381e2379254924b01848ea491980b6471a489c4b123b524460e690ae921f1ae48ef4251839e0942485c6bb2411242602d913291ff084c87c48f78f82421247ac4192179061e237818691d3015c93548e786fe4902471c05b24a5238602d920a8ea711bc3a948d980d247da46bc46923b92356034924491a7082488e421f8412087a111c2090445076e0e281da913b0e8485641ef838e07ba11ec20b0479126e234849a8483082c120423f841608fa43ec89d10f920f644e883c911b238c44648bb91c62382449c8e311752136449884c9047224c41148139126204a3fdc8d90ff522a646c88a8903b236440e48b991fe22e243ac90f10e9222e48c888a8ff324643fc4135923204d245ac91911691ba649286e8911f24944474879924a21e2468c8f71215212e47b884a89cf242427348bd921222f2424c9091091205e48988168fe324443f846e991ea1ba2333c8e90ccd233e47386668bd7234c2f548b191aa17aa447c8cf0bd5223646b85ea911723442f544e79162139a1f2c88f07c9209644683e48ff3222c1f24135904a04d2006c7f900191fc63f8800c8ff71fec00649078cf61c22480c1cd246d22960319224910f01a4908485f842246ca349c7bf23150886349822090b301a48be47f788de1fda417c4412245146e237851a905b11bc88f482180f6216209ec1d102791d5e3df8756853b085414e47df8f7a1f7a3f0c7bd0fc11f8e3de87e283bf07340ef41e1839a07820f3c1cd03cd08d61088234891b11bc246449388de124a379c7c10de5128e23884a2867b085c19e457388ea15ca0f9c1cf03e507e60e781f883e3073c0f8448f88de123a245c46f09151d8e3239120892f1b4c92b44918f7a44b21c7c07d21d10b562379104830f145c247413187f20fcc1ca40039c0e0e3c2cb82d51f8a04c40348faf0426018c7b28003030e01b47e388a5092212a47e1846f008a03e4014813704c23c8416a876289231adc23491f3092d0e3e0c382d51f8a04c40348faf1e42000c03680631eca475c1c6838f04ba025c08881031eb646ac3b192348737062401442d585aa11c4001818700da12440c385af05aa0e6c7e08003030e01b423884a30d9e3f2c7e3827323d90e6e001818705aa01b423884a30d9e3f2c1cd8fcf1f5e20847b280031f8e1cec41748219f8e0184175918510be2424410873b1f6e20b4001482f822e3eda416c11d1c110b56267800284871ae410591690485061e001882d1f1a3f1c0c3806700be3f147b2825d1ed9061e4838fc1000604c485b8fcf1f1a0e0441686d700de240425284710946165c12e8fb7239a3d940f58459030e0e94443882e859f0b3c1f582d4a3cb17c42a351cd905a000c7e3825d1f6e4734098490780060984416cf8d1f5e241c4164f6da39a3eda483c06502623f1c4838fb71eda3d948e6c53d23993db67e380650d72082c16d924b0481241e1398002905b3e347d78fc11f8e019448084a50262000c85b8399105a06ec7b691ff24d120b67d78fc11f8e000c36d827d105a045c7b2482d86fa3f1c00180650262470c43088f7105a01c423889071f961b3c2518597248d241e1be82eb06362bba480cf8d1202241a8b7c105025524060018131216e3f3c4528fc71202444635a916923c5241e7e38003026242dc7e786b5114a3e347e091df1f5e000c85b8fcf07023f1c35a88a50dbe23ac488890723ca49a285bc4cf08e216b41cd4fd18bda17c42a1485b8d6e216c88891b69f9b1a949134fc9888e42da41dc83b07ca238c4474901a4663eba452c0031f8e1a2c3468fcd23d23f0a432c89310c9216e105846910b62294121849b06ea) (q (ReplayFast.packedGroup 6 0x3f542ba858d104242040188f871f520d44099814f829e088a946c2511eaa4a3402b92aea51b0aac83c92bb1faa1a3c946907d0d6609447aa920101094af62788480a403476490052bba5764abe7b492af20ba0aac83c907d0a624ad295dd2bd2576403a95ed07d05561cec83c52bb84a23d5402b928d010609447aa8057055641e483e8809214a094c7f092b985d6447a946d2af20ba09447aa8033209a00c47ea86ad256e4a3483752b7897e49f2957d07d055641e435982511eaa461c95792b58e7241ba957c2511eaa00c40198fd5209a4ab635684d124f94a3683e82ab0e7241e2174c69f09a649f2155c2ab201e41f41288f5505d2417402e92ad251a12ac7b0904d005a48347c392b51016202488090a522ce3f8412c8fd5054a4a5c10f869706964aba95ac2511eaa3d84959c02d01014ab683e82e920ba0aac80792ad24d23f82956d07d05d2417435d82511eaa09648c08fd4a557013c854527d8096061a938c033230d47be28591c7917222c2174c2e90556403c83e85310e7a41ba8b3c6bd23dd0ba6155900f20fa09447aa8f6905d240c48b390a51052098c7f0516785d240c48b382511eaa015c4048080a2cf09447aa803104de3f52174c2511eaa0ba4019802f209a48347c342e984a23d54155900f20fa015c174880b1012440485288291fc20964703d0831faa1ea42da908090531af447045b5869a4aca2d9c7a921050ba612880811ea90aae83e927110523d84135827504be3f548188fe10d7a0aac1748fc51ed10ba625282511eaa0ba482e80771e4214c42cb906f096a4134906922b24fa3e1a174c2511eaa00b493884ab209a48347c3834b25690aae83e825f1fc209447aa88291ec200b493882ab20de0b8c7b4853105d2417229cc69909010ba683e86bd04a2459c7aa42e38d7a00b48e342aba0fa097c7f086bd04ea40c41358fd504a23d544148f61005a49c477d8eff1dfa4ab495392ab010645cc7b4905d101620247d4807721ca44048528f212562090493d85b50b6614e482682e305d20ddc304869f0c16381c7c3834b043e088c1558697112224843e552b581021ebc405908122024ace34b8222a55b12941288f5510523d84016927120fa020c40590e525624ab482652b18d32448a957d0810f6240c2956c4c320ba1aec955c02d230d4aa61998396a53b4a7482e5113a2260e8a938c2511eaa016c12f8fe0829f49c40a74829a0fa097c7f086bd04a23d5402d826b1faa00c441492a904820bac7b4853120ba4a3490352a984a23d54018925aa51b09447aa928d0956012c8264829a0fa09447aa906f04d609d412f8fd520623f8401886bd2552129425a84af209a4174025869f241a48e49158f870aea3ea4099834b0b4e053c4148860a55341f412f8fe104a23d541358fd500624a9c0898f68a54f1af402d91c785d6471a94ec5311ed1493e9278808a537130c247528d84a23d5425284af09564a32481c05722ca2292128d29b20ba0944818827920f2240c943d287201d4a6e128903125364a7412890311206403c130811f02223f848378f69095a43a294ecf6104a240c4481900f04da09e41308fd520f23f843479297109e4294890929ca54b07ac5f6528380c24692128c251250641e294bc035054a450a941c7b52105468e01d834b0445169e032837d24f50946481900f0b4e09447f091a3095a41bc03486b91206403c08c811f1ed23d848d2c0a923b5468e8d1904d23d242043458251234a3f828d1c2511fc2215603486b90d1a12a48d142519206403c132907904a2136c945425184ca41e494182571faa09441a6834b21023e1c8f480410376163c8268175026e3ea494b885520b94a5e254806723f54a5646185ea90ab240c807826525290946132907904ae3f54347928300de3bfc77e9297209a21547c381bb04a2163488a905d02e61fdc09c8f5b0c5213a42d4860890ab095c7ea826520f244d442a888525494a0e94192a70f5e41e2953d28323d2413419f929704ae3f52952c903201e11641d352978d1a240c807881d0b4d4a0e19f839f1206403c84082571faa0dbc34b826520f209442d3d28720b909460378fd51206403c1329079250606ec0208eff1dfa2074826858d22ae12343349297095a41bc08f81190aca14442898f61059e3da42ed85a7054a3ea412881eb15894a5e35b91b711da23ac8809147252d207601e84a9103a088a941c4a5099e136482e904d236e00f494188eca5470ccc2238396a5430364291529f831a04f294ecf6902324a2a800c441211d207688088ed236d20562b490008cc302a4152803500be082409981d7017e205440e87f110ae19848a1529b84f241e294cd227109d4a5e111800109314a569439078a5270d2c89a9291a2260e9a943c7450e764a1c837528f8a2e41ba946d06f209a1a7c0c3528b8e8a41ba944c41f08ba4a061f982d0a4d7464c3e84903920649aa93bd12d17dd240e1399031250249dc7c3827704d241e47ea86b9226a1a3c4815281a502048c83752878a5e41f2940d2771f0e045c7b4827704e609a483c90311faa44d401c8853103204747b081d7015215440605277822e3da402081bb250e41742388071099e048c08e827704ba09cc134906f1ec241e47f090311faa01843478035250212cc82690a90b1a42048ab848d069a19c492f822324ee) (ReplayFast.packedGroup 6 0x88c88f8411051220927d4c4b11ed31adc8c04efb806245b494e48258d72016c88f927b065210cc17888731049381e29e905c91c315e48f645a98066244a288c6b90dbd05462d482511eaa3da402b88e1209a00cc04191d911e214440a8921120f105463dc81508a2305442888fe10d721ee483c4151a0623da42888fe11df6381c0a88fa906fa07ac8968aca82a316a41288f5511c2413401985111fc2054490a905c82a33bec7038151026e01ec2d781ac9c0f09447aa85a91ed2015c470904d0066020c40490a50a223f841ba839924f6221c7034efba06216a41288f551ed2015c470904d0066020c40490a50a223f8477d8fa9073223541be923120ba41e40f584cd24ed3bee0da81508b530aac1288f5511c24134255905d096a16a2470c1510a223f841288f551ed2015c77d88e11ec248342c6907920fa3f5401882e70106129425c928f0fed0b9e34780310d72015c405880922024294469822311d2447c93d832908220b8417392019112219c15a507d8a223f840a8804f0b1a09447aa86ad23ba48e482e84a510b222ac409808691c341f483c8151009e238485490810d1609447aa8f69015200b402b82ab0b1a48e424686ad09e23f54961880b2402020a961c2511eaa00b440b9101018216d411181d520620cfc0de817291c314447f082511eaa41f483c86b91ed2129495a8809214a015c93d91d911e24b0c4709030a58714447f086b902a2013c1be8fa90dbe04dc343868f0d163f5484083670b2608d4946908902ed23862888fe104a23d547b4907d20f21ae495a8809214a2384961900ea0fb48340a84e098a5e14920a8c5111fc209447aa8f6900ae3e1c017907d206202040c18fa902a21b0c703c6b920ba48ac83c41518a223f841288f5520fa40c47c3802f1ed2015c0408809214a482c807815120f2202c880826b1c0d05462888fe120fa40c41288f551ed2015c7c3802f01022024852927b2416403c40788851016440489a8fd51c12413402886ad02a241bc96583a7067e4b1411a52cb84a23d547b48f8720fa40c42888fe100ae00bc0408809214a49ec905900f1016440489a8fd51c1241340a8906f09720ddc12082e705c247644788efb0dbe1a2c22b92c7911224543e241518d5a01441288f55005e015c040880f110a202c413881702423d840eb80a9017e030414f84f1258e124c1d081509c1309447aa8f87005e3da402b808123b223c49644183901220ac852880b0416169c1be81330cca08f47048182a59312dc90852c780a24b1c42f41518aea0542963c33f074d4b161288f551f0e00bc2888fe11ed2015c0408809228e202c40b829f057e3d8405480c309e213fc82682d5094a2164260905ca50f0d2c10f507d9f0e1ee483c9287201e14447f086b904a23d540178f6900ae41f404192c3a3b223c436f868f04ce3f52957c6ad255d4a1e2888fe104a23d540178f6900ae496c89045b38d2e0d440408851044514462889079250e4b0c7ea8f690a2216cc83c52c38a22096483c52b9809204a2943c263206116ce1288f550062015c040880b220216d42d99080a0fb09447aa84b120fa4172938c8c70b391446938905d0a224a1a945c04b0919477626091dca4e309447aa8511201e12c435b9271209a4b0c018802d1faa3d8495c851725154b0e35b82511eaa12c48c352718d6e09447aa84b124e14aee345802f12254ae61288f55251a16347c3802f230d41f6155825120fa3d5294ec68f252d4a36356805109254a1621f90cca2ff1bc414e4511a50a0aac7b482511eaa14448bf9201897212c4837852f20b945fe1288f5500ae094c7ea80310105420e01980848a2314441298fd4a0fb12e42d4c52f20dd14461288f550062202c880825b206216d484087ab21050aae15585111ed10aae8bf907d055641e439c906f04a23d5402b805d2539144615590790b523f543478511251a3d8483e86b304a23d5490092b5805a015c04145a98a2241f415590790d6616a48ec88f1256a484482652b5a0fa0aac83c873920de16a48ec88f10a221acc356805109a248e42c591f7210145fe2d48809228e0aac83c907d0e7245fc83745a98b523ea483e82ab20f209447aa92b900b601747f0905d25764ad2960c5af09823d6a95dc6d710414ae628882511eaa4a344728f60a55f014491c517f8a2241f415590790d6614c424c905c8b5309447aa80590a2241f415590790d661ce483785a920ba45fc28882511eaa4a347b0924380b2239601680848b5309447aa80590a224a347b0802d0106202440f853111ca3da2288c2ab20f2490c7d485111faa1a3c2d4451184a23d5425282ab20f212e483784b120ba12dc8268eff1dfa1ab416a80510a22144c91c85850a5a1822921d28d1ec20aac83c82511eaa12e483784b120ba41f441086d70a623f847b4805b05d602a492192b88b534a347b082511eaa00b402c808104a23d541559079096e4134258905d097241bc252928d1ec200b477f8efd1016202488090a5044616a495792bb257f14ac2d252bb8a26162424587f70d523e1c1a890808b530aac83c907d00fa01dc2d452af84a23d5415590790962417425c906f094a41f47ad85310b533f8495c8f688b4b16a42d28608a51b0aac83c82511eaa4a3425284b9096212dc837905d209a012c28b92b705aa123434386690d52)))) (q (q (ReplayFast.packedGroup 6 0x18f498f435586aa0f4456752dd918615fa8a9c4ef2625277612691ac93b31fec467487788621f4a1e8c32106aa27744ec83d1169a109c06a81df02ba054c050812501f2454a1e8c3d106aa08042eb8c0687a30d545fb841f07a22d3498d8c0910ee301c3098631159e0c8c92a8bef086e0f344178bd50e3a106c96e87d4a4ab10fc92a487786aa0f445a68bf7083e187c19187ed25aa118c2308bef073e0f041f98be5065221dc2e58c02a5bb249c48b87c90dea4b74993c0d925114c9608282fca6370d545fb92e3888a107c19192e287a30d545fb841f21124c6c30586230c4e301c601832325ba0f449728c0887a342246008553083e03540ef83230c624c9432888dd122e4c8c3e48be507a21f541e0871d105e2f52992c63113ba2764493892d122e22ec328854d025e04ac020806b01f200a40ac8be5264710543b087c6a637107c82552ff8762117297ac71d08c90d5e112833506d10d561aa835716324c6c84490f319a2334c30a85d725fe328c20a876125ea172466a85670afe230c48d93218df61f2a98fc5610cb54c560689314a63b0a4c18b81050e5e113c181531b8bae32221abc35706aa32242eb92e0a63308941b453178e3a1f5298ac0c700514c4e07c80b2a61f0c84112827aa5fb0ccc1b652d18d4a48e25c1c88d123d0d5e9878355195e0d5a1acd0c70f8d0d5e21381ff085e07ec0e38b8325fa2cac0f281df21e617cc305813f02be05740a98cf3081e32c43b087c7122a246c41f909310de21d41ac8459074233140508321024a0394989888906ae0a1c9685313884e07341ef832726261014223844b191633dc17686390fa608dc0f7876f02f60e621acc40f0f8e2484403891b10ea248c1ac845b064e0ca410c8309198a0b2c989c3f3231206541248392a61f4c3c0ff9313079e2caa989c355079e32bc970531188b642cc3e4530f86aa0f3c58c530ba09a1412982c87b0fa54c0606c812ea5ff108c644815f25fd4bde37d8504a5eb04fc0a48b9725d3109c97f4cf58652248e20a89230f8d32be2138cae996715b409e4caf8c46412a644d2df172e07fc5d24b8394ae07fc53f4355883e4ba41918355088a433a1aacb8325d20d5497a8cf686ab0c8c20f81fd0c222e9c0f180d519ea077c09f815f196610543b087c7123621d41aa845d07e610fc1658cc704320ca41ab4355873e0ecc1aa8329198d31a684b87c297074ba497b9305064620bc20f845d07e610fc5c18c75191607f43088b7303c6422406a8c89190e077c16586fb027e057c10c8c69065210543b093010f912e0e20f845d07e218e421e871d0faa249c496891711764c2c0fe930f170632bc37a80d5251132be985841f08ba0fc4308914b0f921d6420a9309195e2e8e2a9865097071c743ea8927122e2e8c30886fb0f92452c20a8759260e2e0a987c1fd083e11741f9908901b2184494486f50f9210548628b82a617107c22e83f1261633bc84480d9174a4a2420d861f261b1bd43e4530b8c361bec3e487c3083610543ac8ba519624c260af836ca60f08941b55305879a4ba2981c49f0d094c0648d887506ad4bfe06a81dea5fb03545d252fb879a118a97cc56121d54bde97492f58fda0f3418f8462a5e7059c1b652f1827e0db2977c71d11f14ba6191841f25d22cac0fe8ab9209603548448627164a2c9c37d92ef25ca2cb2977c633083e10f497787d5124e245c8a5876116060f0422e83f321894bbe389871d25ce2bca976c91f25d722ec32852e98fda4652973c1050a1d4b9622292e38fd2118247cc8f90fa94b8655c8b1903f62b3a96fc1fd03f6335a96ec6fb18014b6e37e90bb25b346e415852d790e60bba93bc773065249da96ac43f076a117a969c43b087a2f5283cc44d20f14b4610c82ca90ef10543b0814906aa21dc43a88051236076c3e580b50dea0b42491c92306a94b3e1fc82cca59b11143f58460a59705b484352c591921f5a961c88d12594a3e461857aa4ef464c3eb51ed863a110423051c788820c0a889c7730fa542f60e390a98652222284fd1c70a0942362088615017a42060a481daa0f30404425506f87920c94231505d82020c0a464c8c912594136449891ea09703540f250318596403e14b87069fc3013c85e4fd5887e0ea48464f8f887a07bc3e9817b0ede0e5a7c3c24505f93d8631190dc9e47188c0f24f1b887e0ecc22f4f199ec23c6c03480671e313c6e7b08f2300ca3c6a7b0c05900b601747c74f558d324a5a77fc1b32355381e2da834d222514fe34e869f209514ee02b80808557468c128c851010d0776039909e82a347b483c8151055609447aa8eff1dfa14fc29d81dd005600c4019802f1faa41347c386a10b0e48e20eec1dd0556054429e905d04a23d5429a906f095e381c04141dd855605448f6853d20ba09447aa853520de12bc29d853f1c0e41e477f8efd101620248729101228e216424c8fe10cba084c03a825f04b2098c8078fd520624a5c01885b52286088c7b09081053e0d2c0568f87008e42a4826848109e2038c0ee90c10c1204e401452318d8609028f6c6e520f146068b692969c0f0aac0a882511c0e3d5283cc151055609447aa90791c0f0174703507982a20aac70390790d6e09447aa84b1093209447aa9079096222ac4098251010e3d5283ec07524c5209634780311016202488090a511a6) (ReplayFast.packedGroup 6 0x4b8610a821305f93d260ce81a3005133ce31881c50c26222a1b3c36726e933be23784730a3d06962248645034a07d2643c62f0c6233aa594c449032207c2593c645032607ca1eac645032607d215cc449034207c2159c2b907aa0aca567c6310c662ffa2c1d0431e9212ac82b43a783fe24fa1aacacf074e160c6128b2b0b96160c56783a725c23094595862325f2160c5678cef074e4b845948c2516563f1c06b8b2506aa2b842058b270c46421c2128b030ec24cac4908807123a21ac38080b5085e19ac188845b05721eac1a58f8496532b3c2c18b27074e4b846128b2b027e321c59280d71e46109430b8b030ec24c8c48d88c30b8a310c5944c87959e33bc2c18b2726d2159c31b8c8719e61854278813f06aa2b8420583a7184a2cac0e3863b0ac21f9c596866b0f920c449af89151236138484988c319e215f49b7871309ee3ffc2a381131ebd4da65678583074e309459585c516514d8607f84a10a8933ce2c183550e022b82677c3a70b062c62668c31b025932262d28542990f2b3c1d38583184a2cac99a92e09887159c2bf4c2583fe2c622c1c3a7159e071c1aa85d71912160c21781ff184a1d64629840b0622321c05a80d719de1bfc335932b123a21ac6518c42990f314c188875908164dac37e87c5122a2474490886b100e116c9ab8cb126ee321c1448c4399160c6c3d59010984b160c0ff8c53085e32246688c4308160c4421786fd26d633cc30b87c91242201c22d839f123a21ac48a81c70ec20e8466280a1184a405c643828919160c6c12287b50505405e3c2844b19a7191c3f04c258dfa33dc3f78c25202e0c6c64543998f3e0e62668cc5301ae33bc37f80b50622102c30d866b0f922474490886b100e328c15c845b191608641cf8cd119620d3418d900c99a3057c1b74ca388160c2c9b04c43a6ae32c22c1cc4326d233446448cd701ae18a40f08ca30c224dac669815d027e106431986fd0f92246c48f88c31176160c968937b8aba44da2c1ccd70c224dec23b8582a6f7148c9bcc54d0ca14dde35187090cf61db29bac6ab04694dce123827aa6e30edc124827aa6df17a4279857ca6db1904250854a860b1e0c32187e086030c141f98300a6d705844804ca382be0584669876119454d5e2129356a6d3335c3198c4326cf154c62a53658f061d8a9b1c0a1050931563078c54a6c30a2415a535f97061f227e9c7911fa54d7631190b0a6b724a43e95359837a3f1a9a8c0d703c14d3e22287eb25b9435622090d4a69b1284388533f879a4ce284ac639087a1dcc84a52dd883a0efc22f5217861a0a2437f80bd0569454696e891aa2531c746784fd383320e5a678c43d0c721f52643c2b106822222612c289061a10e431c92ef0e3a15343ea89271256438c439932d05e202d407280a1024d2bce1a58fd2874f2bcc5678355269a0f345fb87e9074e30949a7935126b21064220831d101e0fac6788927122e321a678c639087a4cfa643c6fd0f9242ec3088ba4984b0f3421090df101e322c64386330c22154c6128c55a5da44a2628c4ef0165203e220831d08b90e9e5fb87e9079a4d6c86f842103c610e4050832524aa11741f883a718a631546288c4f0c66184438e86fb0faa249c48b87c326461d649848c32874f437c335843908a6071c1868289242e33dc6788cc70c223f9c7958087101e22141d3841922a21f2290bc289061a10e431c871d0faa1bf449392ef21c6153490b88f4a6b710e45fb87e9079a4d3c9a886390e3a0c3414487d5124e24ac871887305de0bc411b80e508320284192827b024a086405a82aea6b3322c0fe8b72a6af057c0ef53558df64d4e2a988f8a6a3314c0fe8b60a69f2e9c0fe8cf6a69b175c579532f88824cba9a5c417211a1d8441e8921265547d633a91f4a69310fc22e53478c361f229a0c289240133c662a90df0dfe33c287ac38d00f243d2977c30d25dd4cee20e845ea49b07ac7d5487b90f61f5a84ac1810fae42540f74bc38fd64932579cacf06aa2f0c5fb87ed0fd22bca99bc88910ce0ac2579c42115c22cac59684190c221bf4319843d07961f2448a8325212611743ea84410e3a2bca99ac62325f14cce1e0845e97872b3c5e193318fda2fde192919497872ae40fe8b2a959f2b3c5fb83cb178530263f481ae97df142c2f2865097870d545e186fd08322b3c5fb933308c62fbc22e8429088211146049331124e245c3e490bb266e2d32998cbd50e3a1f543189334a5a715740954befa67630245678bf726660d545e18421169a42ec48a886f21260fac1f383e926822fbc99883950ede4b4c9a2c1051f0d4b4e5ea92d30e3a1f42998c237048a2f549698289061a4cc29a1c24505fd4d0699d8c09159e2fdc999846306aa2f0c2108b4d2176245484981c5083a2f941f583e7083210dc194888905122f543f68c070c624cfe3ea8713267b0414181533b959e2fdc99987e908c54ce6210845ea66f182c30d81e501ae300299ac7ed180d4cce567832517ed437e06b90dea6631c74177532f863a4332996c289061a0ad2995c7010c361f2a994c61b22514c6e274851e980b0ca4601c76112452b3e98d8c0704022d3456783551786102c2e485d1180a300c31785670c1a1bf43e4891b123e230c45d86510a9a154c600862901ae44dc0f08477263f04fc2be531b8bae2b3a1e8c6230fce)) (q (ReplayFast.packedGroup 6 0x2e430385f508ee1a442818527141e0ab46fc80431a3a00ac70484811146204c02180871a3938261ff83f507f612dc25584b51ca6392c727852f223648ac298826f04b243ec72e8e65073a35fc7218e1d05d60dfc63b4a0f8bea181c23b85270f62354c72c850301720fb41ff82d1141e010c0268d1d15c638241158c349c1336ac0e68b631c1205246278c57096e12ac2e08e531e42392a507c5f50c0e11dc29387b11aa6396428180b900560fb41ff82d1141e440c3db8e68a20734746fc85030d220ffc1fa83fb0442215c142827b22061b2c24084ab096a392c7278821223643ec1cb90f6941f07345b1804103ae36aa3d8c0b907da0ffc1688a0f1ace1ec469b804326ee01046df81cd03ae0254557524f839e0d523d8ca0f01721ec474d8d6700564a1c707804d249e3b849c593871d6e4e4e29e873b1de54e2e50780b90f623a6c0158d67250e383c026924f1dc212dc6ca92b51016202487290a521f244847698e330e763bcc9c5852f230e3ada9c5c6b50d6e3bf475b85ad098e3d6a927ce9b271612ac25a8eb71da61b24297853110423bcc6ca8de701520b7c02b924f27114e2e74d8dbf2716202c87288e127231ebc77b538ba712020c6f3805d24563ada943cf5510ae4764043853b095612d494347b180560144022804f26ee383c69b8dbf0f624e246f3938b1dc2021c04084b100b63adc9608e32a71700ac9c48de724563adc02e8080a713016404052879b2a3adc2988ed28f63359c405910122864a7494386971dc239f43d88ef6a7070f0c1b453818152030a9bfd37f025d283e05c8097025e02e4507809726ff14d409251cb8a0612dc240518b897214f47594f0b8f6a3b2a704c1cd16c6052462b85cf15c528a6240889f0105283e3a087371dca27f63da8f0a93130e348e548a98a623b5a3f9c6070bfa17d4301853b0102442402e85311d750aa61fa83fb094a12c425c8e8f1d260e3c7ad86d7104216b41cb40b983a2074c3f980b90422443c4548029131227f4154937e93fb17d4303852707fe07341fa8d671de627f417f8e3305ba28a405e898e93fb096439d8ee093130fb41ff82d10172074c0e88211005219bc11a81cd07ea073c4e08989211e07ec50540b98fe60fb41ff82d103a20fd40e98e0927164ddc9c689fd05fe084c01480b926fe140c9c440b9a6ee07344c48d671c1e02e450749fda6ee07440e989fd2702462c7798e0f05ba00d47198213141e00a28c5c9fd271a181c0e885fd03a6140428193831dae150416e8471231638aa9c7c4710a954e0e0e881d30abe4e240148671091e4e0a9c4c46f27071cdc74f53819ace4dfe39b8d6aa6ef4dfc9bb8d66a6ff0a941548e0e9f833f0416f82db1c6d3f0630385fd0bea180c6bd82dd221138261f683ff05a2181c2fa8e591c12354a3f9c3ed07fe0b4430385f50fe639646a988a91c134e246fc82ad03a2074c9c685010a06393c723846f0052084c338848f09aa134c13f48a99aa6396430381d10bea074c108910f0052149c72384710a061a4401b8e4b115229dc24080a5114634744099382915312a42558e5304e234723f9c3ed07fe0b4430381d107ea17d40e9937f11521fcc17e8e090422443c014852708e24e046a88d4b1ab235740308fc1095212ac6b182711a0d4e06154938f13f938261fa83ed07fe0b449bf87f305fa22a430381d10bea074c9c082a91c1227f4014846f0a4e4e3e9c685031c460b6c6c253819aa2352c6a782db054e27f2704c3f507da0ffc168937f0fe60bf445482a91c120aa44fe867f0cf219c4398830f140e15742af938d091e140c3f48eaa9c130fb41ff82d111521fcc9bf86710c0e17f42fa85250a864e3470493808fe722a41f683ff05a24dfc30385f50a6a149429e853503a2074c9c782a9271a4e04280846f221e38ac757802900061b0c03486710442123c42784a50fe54e3e29a87431abd4e360e881d3142228540145381a702140427e8d58a703357c2818e9291530fb41ff82d126fe07440e98e33115200a4108867127023a6c7048eb70d86359c1088e0f006a19c49c5848f094a461c0528d36a717181c2fa93898aba1492704c6070bea4e24704848ea7131314261827ea7030fb41ff82d11c6608447078d67054a181c2fa84771eaa149c4278a11214a13fc76993810a5e3ada9c0c6c300d24e02454c3ed07fe0b449bf8e331ace181c2fa846f08e2149c74d8eb7006e1b0c03488a91c1e0a9434c8a15228613fc4278ed3214a4e0690585351b2922a671984711d6e1b0c2378e9b006e19bc11a88a91dc209c469b84ab230d22a671984711d6e01a4361846f1d3612a49c09389115212629c4c86322421d146ca81191da54e062378e9b08e23adc25486db1c6601a401b8d3705060d841b180831b7e3bdc40590e511c14dfe0e881d3042600a4237847126fe359c74d8eb7006e4e04707825704b234dc7709387896e4e1635b9186a70311bc74d8037054a283e5078ee108de3a6c34c803708e23adc1328d3709564e02507c4711d6e11bc74d84a911a6283c42b80a523b234dc9c1c05d01054dfe2fa860708de149c9bf85f50c0e11bc29382a70df628529c0c05d23014dfe237937f055228542818dff04b21d0474b537f9a9e09643a08d62a6fb35ac39d8d5293fb07440e989fd13f600a29bbc2a71a9d4da612283b70505) (q (ReplayFast.packedGroup 6 0xb2c10880070d36157411380290cfa1c1a7f0c02d00663562785cc4b16be07f45e04e8988b23a226bac6bb230d35be003855d0cd5352e1d7836c8113001c3758d4b26ee02226a7c031005a353a044c0071a963c1c05f80371ac634c474b802d0112382c7aa869910ae47641549181256a01746ba42a989563c2a044c2a90d4e35bc0444d759d6614f46c84367809a0d9a6b7c1cf0ab20d526a5c007017e0ffc1f682cb1a9635bc6b182a91ae93c2e2978eb29aeb074c0e8910f1d2e1a9c2978eb3005a35d49098eec9aeb14bc759805d005a1bac3cc8ee90d2a1c1c2788a289adf0fb41ff82cb0f46001c37585fd07ea35bc3da87e09adf1b1412c83ff07ea1cc429a82fc9a9702fc1f683ff05960aa469886e5249d0aa60e981d1221e14bc1548d3110331ed46a342a9855212ac7858eb285533a5c3da8eaa817f001c1ff81d107da074c05f82a91032341c88782cb1e0d341e2978853096e12c492148539a5212a46924819800e0aa437580bf006e0ffc0e883ed03a61fcc352910f0596352c6838d151a5a0a9401a929d095a214c69488190a7a34249c084f10e1d352e05f82a9097212c4757853d02511fce3f984b709723a4a3f9cd2d09663492154c2a9017e00dc9c584b923bd0aa605f84a5006e001c154939f096e12c43f98d4f1ab2357401886a50a2a3f8424585311a9a162c6a58d6f00ae16ca3f9c02d0e76384494e885723b21fca154c0bf006e4e2c0e981d1221e00dc1ff83f5096e12c46ac8e9f1d1e1acc29883031b0a02a402b91db1c46095415442519016020205fc03722ca0944931939d005a02fc6ba8deba70a050a6bac0bf22ca00dc128926303a607441088471005201341ff83f50a6243ec0438809214a20ac263873b1b32015c4748e370dae3d6c4108597030b36646e18deb11d204cc71b818506ea43da499c05700b220846ba41438e763aea05fd16504a2498c9ce802d03a6074488780070d4e08440e686eb2742490c233868d0a6a14bc6c480a900ae4ad440590e5102e120c240857509e21c2c14f8227044a02fc01481771b66050c0a489330fe94e868b2825124c64e849cec1d303a2443c6ac939d1ad600cc9d2526384a200dc8b2873b24c6353c6b58031274b14bc9c28d5c9e0f1a947835263806e09448b2802d24c6073c2638354a747162c2454251806e094492ec7451abd094630385f503a60744128910f0a42001c353925d006e1d148efc73b1dad094601b916504a2477c01b5263a70a1b6c30385fd0bea180c8998efb0e76016c02b80591d76389c6c48ddb24c60e34142425184a24a729d0c02d27094e7e69d939d8e7600da9cac6070bfa15028b2c03722ca4e2e39d8d3aa583157c1aa48a78152229a8b2d1651a4a00dc96087451a59474603191d0a58314bc694853523f6018c68451659a0e00dc0e881d3221e345494e873b220234ec47681d303a2443c68a868f236e4592921c52f1d1d3c1e28a80889c7b3c1c36886cd1c793c1e78386d51c6d459669487450a5e34b2881c6eb22e93b167628ecb0f2a3afa592c211042609f2489c1cd039e1ffe49c893f03f625720b2c55f025d02e624e8354813f1a949cb4053a2ca235a01bd2871ca600dc87a80530056354c00383ff07da027c25280b91a3a12dc25c84b11c8e393c72580510a2a0b2c6fc848b272a088c42b91d9141e440a05cc0450082391c6d584a90966392c0eb90ef1afe026c0e681cf017237440f58aac817307440e785af0351027e9438e53006e354c30385f50172011402180412736391c6fc8dab1c9e148487c84ff11461ffc89a8e43037e027c59240b9a50e394c01b90f50056354c68e80b9010605944898e42a1eb1a343478e4700a237e2489c9130f4e3992489d1d911e21ec635a86de82cb4764478880b220243940b28e470d1a43e472786df0d661adc72e852f1c950596028804f1bf244d46d540b983a2073c02e805b00b2392c70e8dd10dae4b0441085af03620e447238e4f1cca13fc35a800880a700dc0158013002a4a1c7298d53000e074c0e786870d4a1a9c3518e471bf2398404b8d1d00a612dc05c857502ca120c45188130ffe16d4721808300b601643d840b99ca6347425b8d1d1bf207340e7828504fe06f487a81731ba20cfc111885723b2490a01bd38b250e001c0e981d1017200dc01440b9800e4e2c9cc8e471f8a4a1c7298d530426387448984a91c96208429785311ba239746bf80650171244e1088213273609fa01bce532732391c3468d53006e11c472584a92736244c68e539b839e136c1aa53998d4a13449cbc515091d4e562c6858b1b560d44730538b800e4a1c72981d303a24e1c01486710cfe0fb41ff821105964e2c7278fc5272a129425692391c9616fc25153958422084c13f81cf09b20d529c5c6070bea14843855387800e181c2fa846f0cde19f42908706a6ef1a6c3844a3186fe28c2914c9ef03f629aa7e2c1d103a648a2507c6730e1d1ec66e890f51c391a4602c808284431bac85640c38d8612bc8c340b98d7a3f12003c0b90f6239646a986911c8e01446fc82ad008a3474015822110a6215c40c91d9250e394c5078e4f0a0212e406180070105440e4109102941f394c68e8a0f0962392c29787331cb9283e6fc8a0f1a394a1e3da8e68a2074e246e84e0990a20202507c25104411a463d88d531cb2) (ReplayFast.packedGroup 6 0x164c69b80b91b2a153405a85291dc220941358006904b016c11b807700e609bc93145298b2634dc016805b0106202c87280bf0a9a181c2fa80b50a4a43e474d82d50b9a4a3205fc5931a6e00b405c81c31c1e02fc77084b90a5238cc02d873901063bec41245299c1e164c69b80bf1dc212e405c8d95016a07440e9821300ea001c12d8e7d010e202c872910121f244d474d8dbf08de49d205fc0b91b2a02d405f8e3304be01d401b40bf9c1e02fc74d8a750d3e11bc2c98d370a9a181c2fa80b50a4a17f41fd8603094a12bc294848f105a3adc47b800f00261b2488d858b210929d62c98d3700b600b40e780831012451c1aa88a38986216475b40bf8b2634dc01684b5017e4ac472c88a304be204c719866580b6020a2c9c0b91b2a02d49d4453f83a2074c9d640b98a7e153430380b91a6e17f407284cf0a8514fe2a686070bea02d429280b91a6e17f407285430a7e3a6c27f8071000e11c40e881d3276229d413b84b31dc114fe038804527661314338848e817303942a68607016a17f405c853f227600da29fc0e50a9a181c2fe85470a7e39f405c802d016a07440e6852904a6097c95a8e0f1dc2202c34790e52202088c95885b5226a0cfc74d8ef71b7e013c2c981768a7f096c05cce3300ae02a405a817d1de614a495a9171017114a62a686070bea149425284af097212d475b8ee11d361a7c94d882d001e16fc88e40b98152015c71980b91bce082c01692b5101620248ec90e52202451c07588f110b20b6c75b8e590a5249ec8e186650d823b843fa815102661e946df8e7d0a7e09ac707453f8a9a181c2fa80b50a4a4ac42da8e9b0a7e013c94d452986fa08ec1c28e7d02a21e9477082670a52383a05cce33005a015c7e192b510162024872914710b23adc89190a524f60dd405c51238cba1ae43608ee11dfa125c26191231d353f0e25784b91d6e48ac77040b99012451c0e881cf10b23adc03d80b9036105f617586bd1f8503ae105881f214a090411e80eb0cca05f43f853a980d6045c003518b895e462a9d2c1fd17f14e5e30f841b0f914e1e72984b11c954a0e26a80711b0a12a46c451f983a207348fc52639c66379c75b8e7d1da61b0c25791728443006c00e83fb0c061b141104089806e022407f8d088113039409240378112029401b4d51931e07f44e340379aa2157401b4d599ab2358c2548d5c806f001c1f683ff011200dc0219262806f07440e98037234b19bc3388028806f001c04483ff03a20fb40e99397005219f401b8271275100de0e981d1272e00a433e80070e164e940e981d1272e00a423880070112354426a80370c0e0ffc1f685fd0596095c13693ab25063a3c71186b700d24e1c26a8e230a6a46946c253ab88e238bc75986c300d24eac29a91a51b214eae23886070bfa4e1a941c47107fe0fd494182ff02323f0451384a902854a0e23883ff07ea14d417e93ab0952389c6c486b925054eae1f683f5144e0c3c22e8a56a74b074c0e89397005219f423880070112354426a83ff07da073c6ac8d5d0e160b2c13893a51ac54e5e00383ff07da084433f93a889ab1a9402284d5272d4e1e08c854a9aa302246a882132766001c9c386eb0c0e17d429083ff03a20fb40e982570596025c014866f0e154e9e25684b31d1d4e1e0448d510c0e17f42a0821303a2074c23893b0a6ef0eec0cc925a9aa302241ff83f51aa24ddc17f939508e207440e98097005202844a45377825600dc9d3938726ee4eea9c6c6070bfa17d43018d5d054a44ca6a8c12b270e4e9c01b93bf26ee00dc04493a727560fb41ff82cb1aa2181c2fa93c305ba37d415293bd0a424e3471153c38c0e17d470882a5277a148474f938d89fe025c9c653bfa7764efc9e0ce2f0e7638da9dfc2dd0e8a3b926a8cd5105ba35aa9ded3b3014225029ddc53d0e8a3aca9dccd9105b638ba9dacdf505b635e29d9c1d103a611bc0228028a763025c0145387a70e12541f683ff27560b2c9d38089006e001c9d8939526ee4ecc9da84ad276f129c74b53b383a2074c022802927664ed6052924ea7670fb41fd84a5095a4b44705858b0b1a0a947748dbb06e20d444ff5377800e1bac1f683ff27560b2c9bb53b1892a181c2fe87451ac63b142a053af8cfe1c3a9d5c1d303a2443c30385f50a42022400381d303a2084402180290cfa1a9c38353a7811207440e993a71d5e11c49d593ad8422010c01453a7811207440e993ab221e3a4c0e793a6a757357c044803707fe07441f681d30596000c1528097014225044a28028a7530b2c38553a784e2029476793a589520d529d1c49527294e860e881d31a9e443c7f0539f820a04a29cec3c304f53b1634d90d68d2b020c405880921ca429424091850d2a3b129c0c2591c4d02fe25a80bea4c70b2c335525b8f160e5a909c3f507f6446c915839693fb1cf44fe51df9a5a1cf469d5165810645c48b34089811204ba6b7c05b24b6459a05fcf5521b64ac2044c0890a620492044c0bf1ade3acc05f8d6f1a62073c044821322ca3a5c25592c0a2cb358c00381d103a611bc352910f0a2a00a4027916523b713449d151659b76382c02e802d0b663ba2044c089017e35bc77286bb1a62017401b8d63005a07440e98e2f05ba090443191d9010612ac74b910f04fd35ee6a88e371c4e229c6bd4d6f83a607441f683ff1ade))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec69b8eb709623b8417491fd1ace00b40c387b9017d061e90682e907fe0fb41fd826b04de0b441b6885e81db02e474d8007001e02ac76980ed038634dc018802d1c1e359c35681868387023400340ed830602e474d8007001e02ac769808d01da0ba40c381210d5a09fa076c00700aa023469b80811012207c0f580ed1acd060e92780b91d36001c02a80ab1da601f40378eb71a6e12c477082e9241a47f46b38dbf1dee00b412c85b31c1d05f601692b50152030e07588088173073c1aa8007001e007405c8d37096e12ac0198ee11d6e13cc03d8e331bce030c70787b90f5e39f477b837d1c0d030e003807b1bce007400784f31c6601dc6ca805504d6396406187b91cf9030e16d837d0a7645c411e40b9800e003c035807100da365475b84a91dc209c46f380ab1da602e408f8d668173383c0e883ed039a0fec05c8dbf037605c40b7858f0f720daa05cc0ab1da619840918e58800f030c0038d6701723b840558ed303a2074c0e78123023634dc6ca93a106aa02a402b84b1096e3adc74d910f1c1e1a3c0be804f1b7e075c040880b102e4404060822309e20d4477b86a923b505f623881d103a600a4338855d091d030e05c8ee101563b4c1ff81d107da07340e981cf023e048469b8355096e3a6c887804b0a2e14a205cc0ab1da6060c0558ed301720ba474d8033018636fc0be8e0f0d32070c71982631cfa468c4278857228e476429d8d950a6214d475b8ef300ba1aec17341c38172030c6df817d1c1e02ac76982e91d3607b40558ed305d23a6c01981c324564e246f342e7895612620f6c6990066202c880822306a24e420bec0ab1da60ba474d803303a2074c108804903d9030e06180ab1da60ba474d803307fe07441f681d3008e05f4166821103db09640148e3308e2070e02d8eb70956481a0bec1cd03a6157407140c38156048476940b981563b4c6b3800701863adc298852f1b2a3bcc05480b91a6e015c12f817d1c65030e0e78355000e097c7198069038634dc9d084ab1d361ee406141c3815602e47694183817234da061c1d303a2443c05fce0f1cfa02044058809220242942da91851dee1e6477e40b984ee047c01b40ab8c0e17f42a680c30a8602fc05c8d670156012c23780c31b2a0ffc0e881cd07ea074c0e784f300e2131471980291f8a128c33892390306396417e82db1316270c2dd80a103fa2bea0c1c0b91ace047405fc0b91ace02ac025846f0186365405f8e0f038634dc018805703da13cc71984fb1cfa060c041880b10120b9c88090a51dc216d48c28ef70f2e3bf20c1c4fb1cfa02ac23780b91ace012c0f684f31c6634dc0618d9500ae02fc707803109723f0c7708de70d3e47746df8183010113ee69b84fb09721ee477044fb815611bc05c8d67009607b42798e331a6e13ec0618d9500ae02fc70780310386020c17382751dc107b606181ec89f7030c2a6812c89e707440e9821300fa00a20f6c5fd0c0e15342a140ab817e383c74d8699007a119c2a685f50c0e147c0618d95041202e46b381c3039a074c29f8d37096a015c04184c31016203414f90e52202212407185390906088c02384fb09e610446df8577068e05240a287f5015604b41849201056a07b443382030c9e223a29fc3ff07da07340e9803f023a14a616680e289871a6401e916d2285030e05c8d670b2602fc70780b91ace15341ff81d107da074c18482cd0986044469b8031018601dc2948029042638cc29e8d6f1de514a606180b91ace044469b81cf00963a6c25a8355099a4e4c77040c3817e383c05c8d670a9a0ffc1f68309059a044469b84c303a2074c0e78eb7095e0d540618e33042601d4014804b008e3a6c26f8dbf0d320aac1318e7c818702fc70780b91ace044469b80310185130e0e685f503a6005467780e2817f02e46b381d103a6084402480bf1c6614a4261910f00523a6c2388eb70a7e044469b8033242914fe05c8d6703a601242a6860703a2130c108802908e245ea261c4c30a9a181c2fe85430172359c29f85938226396229fc06b1a6e14a40e7808706aa02fc71985290a7e20248a388a30e8a3b8229fc4c300aa14a405f80b91ace01242a68607039a17d40e981cf0a3e038c15f8e590a7e023469b926306aa09bc26f453f89863adc29480bf1c6601cc8748d948987015429480bf1c6602e46b380490a9a181c0e685f503a601c403b807b1a6e36546f384c31d36147c01980e3057e396416d874501063b8440490a5048208f4360837d1dfa1e9473e44c380f601dc0388d3700aa379c29480bf1c66130c77086b922e639f413387451cb1130e6f38d951c660ffc1fa83fb098609ac1378e5905fa39f41c982db06fa31d2294c0bf1c6614a402a853f1a6e12bc25c84b51f863adc7708e9b1bce01dc9068d951b7e00bc1379389030639f229fc52900e23adc25682711dc114a605c8d67009208440e881d3221e164c01440bf83a2074c05f85291a6e01bc29f910f0b2711c474d84a71d6d14a605f81d103a612bc25a8eb71d3601f488740bf8a9a181c2fe913f0172359c02482110a9a181c0e885fd03a600a423885430172359c0e980490a9a07448878211005211c40e7811106aa096426f40b9816a02e46ca80bf0b2614a4719807504a6001a2c9c0bf0b2634dc2a686070bea02d429284a5096a0b5474d4529817e) (ReplayFast.packedGroup 6 0x229c279804b1c8e22a639d8e9e914f03ac41288a3030a001c45388e91dae1cec72748a79c8e388c454805b114e020a474c6a5256d229e7238fc112650616451882501d6001c0e681d3030a229c007805500ee23a428c852f01c60a7c1648083098637e49da893291d3393c4748e2a914f06144518825114e0e362978e2b00b60e34297853d11d336348e288e8914f0614451882508e203ac03f88a71c3a393c02d8d53009209fa6a9c0070a3207440e681d30052038c108829f098637e2453c8a91f82229c02b808312672024852911f278122a607288a78e76229a0c2c0eb104a11c42798047114606146d58db70e7614bc6e14185904a03ac34688a300fe021c405880921ca4404852882b0906061429e852f02590e362978e4e830b11c427980490d1a011c03f83ff039a0fd44998303071e0a141db838d030a37e47278223098e052455c41858dae22a403e873b1dae061426385971eb524ce24a80e5114e1cec87748a980ae24cc6c648a78c0e17f42fa860311524422451c745114e43d407580491bf2012c72388a3008e36ac1558e43010e202c87288e10f663982453c8a3104a11c4075800703a2074c2798d5f09e214746bc8d7b0106202c40490e5214a354c89c8dff1c460844474802900ee229a6bdc1d103a6015402d8029042237d26bcc82508e213cc03f821904fd357e412847109e603ac03f8007039a074c6a7c0e3059209fa451c0eb000e1d1445148d39bfe36c435382c9046a0d84141482581d601fc00381cf104a353c469802b006600c40178d5f0a9a35e428e8d669af307340e980e3059237fc6d286a50b1a124a6afc07f000e07340e98d3701c60b2432f93991bfd234e3a28d5f270a001c0e681d31d5e146408a80e31b120a7c16480571c06020c42888d29acf137c1aa4d5f800e1bac06880d30092011c0258d5f1016021a6afc0072202357c6d88dff0d1e088c38583510d463a8a6afd0e50d1a4e146d98e030556238473887b31d7d353e00381cd03a6392c02e88a30106202c8ec90e5220223c46a78d5301c643d48db4d5389e2146428e8e4f2272391a6a7c007053e0b244698df8914707340e988a2933f234c8a48498904b03ac412899f1bd534de28c851d1d25267e003802b006600c439d899e90af181c0e685fd0bea180c0e9913310ae3a3a4cfc1cd03a63a7c42b8e10914f07340e98d8510ae35e2412c0eb000e07340e98825114700ac01980311c8e37e442bc51d04970b2407141438056461a075c037049601d445180eb27823872075c037049601d4451800701d6050c42b88a7005a4df2453c6b9006e01540418809214a447c45382dd230e392a453c6b9230e3aea42bc03700aa394c6b18e2f1dca00b48b24143806e003c0a188a710ae3aca453c4b1133d228e1258535006e092c03a80eb1146229c7598d631c5e00b490a48a781d6092c45188a70d6e461c016925d1aa5229e0758e4b0e8a3aba451d18b1d9e12c4757424b81d600dc02a800704961a9c4538eb31c9636246ae80a9133e4ad4404881f01de0b7c4518eba94eb1574383499f89723abc25284b70f4a3a3a453c03700aa229c35b84b122c5229e0038e531b22358c01b800f10ae229c772824b0d4e03ac451c6eb0c0e17f4383855d0a85092e075803700aa001c6a781430106202c880824b114523de12382fc91473acc725938d11a6380a125cd4f000e03ac0a19385006e01fc13f824b00f201546a7800701d6050c0418809228e202c880801b1ca6382c6b18d911bc63d548c088a711ae3a5c34b8ee51dda1d4e3a98ee8828745e401b800f270e050c258885790ae12bc76741439d6612e425b8eaf1d1e3c1c0a14857896212ac9cc8e96905335e44528e10904b4e1c7258e531cba1acc8c340eb806e01fc03e80eb04fd205e25f809e85c7394c25b8e4682fb1af48b3824105d635fa075c03700ee01f403d8055000e03ac29787fd02fa39747238e1d1afe394c6a984b705c505f60be88171b321cec6c84817810e202485293c111d220a477247fd897e1e920bec007094a1e947f0817d0ffa12dc7118dd711d2218c8ec93888ffb05f47f08d631bc638bc9dc881682fb364425b8d8481d700dc03e807700f601543fe817d01d6364425c8d8c81d7209425c8ddf1abe38ac01680a905b603aa412cd631bc638bc9dc802d102f02a4075c0eb10124e220bec07700f601f402a88171ac6378c6c88e2f277205f240bc05500fa01ec03b8745018736346ef8d5f1c56021c01680a905b6030a3fec3f5006e01dc1ff807d05fa01ec0038e1d1afe394c6a98dd11c9e00b425c92a7256a397440486eb0d9e42948f18e650e621f6473447a58a2a0b52330ce2b05b636322ddc7070ab2150a2c9cd7b1c3915de02791f88a7f011c09345398ffa4942294c1eb1bc5061e0c38ece85e70bcc2a544fb89f607ec0ff89b489f7267c0fe8a6e83db275c4c1820113e5070e0888117006d061e9db8eb2830707440e991a4829f07440e9867d0cfe00a2076c06b249502fe30385fd228200da055c6730e11001e00380ab0abe3b4a05cc4a50105001e0558ed3000e003c05c8e9b249e02fc6ca807700d601cc75b8d371bce12c477082e90d3e48348fe8d67247236fc77b8187005a15d40998e0f0d2e0d440a740bf830638cc92780b91d36001c02a800f01563b4c0768de700da)) (q (ReplayFast.packedGroup 6 0x214430385fd00d6152a075c82501d6392c7278e5d1c3a391c6bf8069094e242a075c82507fe0fd417f803703a20fb40e980df1f8200fc23082791d12288c512802881bf34a46968d3b1a4a346425392688187001c06f80c3025203ac0a1824b0d36181c2fe817d00ea152a0bec4a5006e053c0be424b894a1a6c37584d3006e05f63838fcd0a3220aa0a1c00701d604a403f817d09a63b140a1803682fb04a49ca800701be030c09482a90b6603ac04f824b02fa12ac6b78e2685533aec25584af1d3e4e6476b4129825200dc03b807f024904a623880df09e603ac03f81d103a604a403b802904220aa2094c00708e2037c27980eb0d920ffc2fe83f505fa0aac37581290e621ed488d87e08557181c2fe8547000e11c406f84f301d601fc0e681d3071905f67118d6f1d3d030e07581cf018605f4264835482fb001c07580df0186092c04f84c30b663a3c155803700aa020c40490a502fa01d471391670a6a3aea0bec5fd098617d43038603000e03ac06f80c3013e3a3c1558d5d0b66092c01b80550106202c8808f552266202485284d71d7605f49c042ab800e07340e98519022a038c6c482c900ae197c70140c38c0e17f4171854105c6130c00380eb01861a5412c8e030b66037c34d86eb0b26084c0e883ed07ea074c34c865f00aa01640148ddb04c611747388459055625740da8db28d2b130c17180c301be001c07581cd03a6389c02d86bb04320b2442b826f01c600cc73884f10d291aee17184c31c4e016c2d980c301be001c075869b1c0600c40418809214a459c75d86eb0cbe164e8c68e8e8253006c36484710d36164a061c0df0b66130c01b81290185135e26980368187015400e8eaf09e601ec03b80c2825300dc03f84d700ee04a22c9c6eb0e62228c34244d7806e130c2d980eb000e134c39e8eba898703ac261802d005e135c7f0920d1a99135e00380eb098600c401985931bfe135c7e64593800e03ac06f84c3005e00cc02e85b30d3607440e683f503a60844164823504b209bc071851d1b62388c73686c321d245cc6c28dd700e6423c01481b51225092e0188033039a074c04f8fe11bfe146412544c380ba037c0758007039a074c2c986bb114e027c28c811501c60a7c16480831012451c41484c31b0a229474f48a7a7461aee2c9800701d61a6c37587070b7703643844593800e03ac24a924f0b2616ec34d86eb0e0e14d426b91448b771a6c37586070bfa16ea2c9c05d010620248a390a50b6603ac4538593230e197435d8d6b2302096441448a7806e01d44534593892a164c7e09230914f485445344d38036007434d83ff07ea1bac362868511461cc4269853511ed228e2fe83f507f6180c3bd87e10f521d5a269c6070bfa134c39847538902436c8a145b3a50e03aa269c10d0a85027e269809e871b146407181438f720b2413d40df801e00dc0248047009600ac07580070286228c06f88a90ea6098c2d9805d126626244818085071a20248a3882892073a7c4818d849313003c01b8047005635d46e149339aea3a021c6d16d071916ce7478db31c0616cc7384753801e00dc0a180df0ea523a610081ff1559234e0fe8ab69153003c01b804b10561464068866a81bf001c06f80ea914f35d471b40df801e037c01b48a3914603aa432c6c310c9228e0078037009201fc1544851904a152a415c82b095612d4757482b9d1e12bc7494825806e1d4e08a939481bf1a6c375870701be1c222d9c69905550e3634c91a28287050c171c0eb039e13341aa4185801e00dc02482a8828703ac0078037009201fc0a1818505531ee413d418581d6003c01b8049008e00ac1ff83f5030a43ec1c782632425061625a8db7000648ac3dc86991bbe39d49c488512345050e00780370092012c6ff80471b6203ac015922b1bae01642d987af1d4503ae03f800701d6050c2528fcd05c6061425b87f31a0e22a20c2c14301d6001c2528fcd05c601fc0e681d31d2e12ac25a8eb31d9e11c428c818509e6353a0c2c4b51d9e12ac7598033094a0ffc1fa800f008e0aa46dd8ee50a6236441818057010235bc4048e2f10561b5c7ad838f1042165c1ba922d1bc5050e0c288251c5e228c759838d0d86050a1c6c185104a38bc02d80eb071a3a5c019807f000e1d4c0418e0b10161a9c164823521ca0a0c1b083631b76238477448a381d620940c28e2f1ca6016c1c68e970066020c40490a522ce3b94297807f22d520960c280eb071a3a5c0e788a308e213cc02380491b76382c34c82ab104a39e402c8de303722622412c18501d60e3474b88a308e213cc0248e0b0d32011c4128dba91470e3403f8007039a074c0e78eb31146382c164804901c614646b348a380ba0e3474b8753008e36ec34c805d104b00cc04182ab101639e487288e10f663ba23a9c38d1d2e197e34c8033039a074c04184c310160a7c87292bd01c50e3600381d1039a074c23786a50096147424980e3053e0b247058031071a38bc10984f300523acc02a807500f2020c6c88de31016202488091472286229446b86971dca3bb471e8752871b00c402d8083101644048a186970b163ba20c2c0eb00fe001c0e681d3104a11c44518185005600cc018802f09e634dc46980e311d20b2432f4185914620940758185114e0e34238849509e6012c9218e92914f03ac412818508e2) (q (ReplayFast.packedGroup 6 0xe5271bc6e5050108ce11984c89c670c7c8474e2f894a1b7a715c04106dd389e3c284d69c4718d43d84e1d8e260bc2280c61b0a021f22708c629247537d61998db11f921efc6fa48ff8c96114447f4e0f866a04dc1b44e0b881e1f1a701c7910fc937fe206840b16d137d61998fc9088e1f041274deb8ed6059c1b74de78d9a1e4a6f1c18902151bce3b4822d06dd0a6e14d86f29bbf08641b54ddb82f607026ebc0e505d937460b183689b871d9c4814dbf88f214226ddc2171a9936de0c986c29b67245c9864db1884608cc3b4836a87070e0c177439b831e0e6a6d5c6fd05120ac20f3c0e103cd369622880e5244936660c48cb28217042c8d84d95922e1f22086c713243d042608681089b23074419a90b49b1b08641b44d898c9642aa6c2c62b0c1135fe0ac81690051121631284849af710b42178bdc9af33d240fa43f988460fe41ae82ca9aeb02d465148ff91fe01d49124d6b844a0dba2fbc3f907d60ffc2fb4d67967a060456b4d6387f20fac1b54d5f82aa00a26aec473271d1d5e19b87568a7314e401d4d599436287c3424d538dfa31626a7c61b0c3e2eb2379c4ed0de5353619a80288f1f1da43dd41e78c52079a3c6c78f0f1917de86585f70809352e217842b17e9350e216842b18f134fe19b84049a77186c5464d079a0e0dc269bc01f03591216242851e86b70d6c2024d318c9611443f24d2d8c2e42e2694c361059d1cae39586848f1b1e3434248198c4e2062692c7850ec534862ac912a9a3b11242024d1990d6328a451c4251145345637d93469a2308b41424d0d866634261228394849f1a143bf824f0729341e1fc82d28eff1dfc3c48684944b224c43649fd844a0a124cfc6410a8d262621d92ee9267106c96d45df8bbe4dba40ec6991039249625491fa82db1dac0b647b188764c5a35dc4e90d751a5e31790be830f1a2c3d840eb8d2e03aa076c0ed030d0b9e02e82e69227112c7e9490b81224dc2481c425261123de211930691c301849054135839204d2273c46b09cd205631c88148fa310dc3e847538c761d4a261c64709850e36310838c91af185c991403b80762382454c06d1dfd229e20c932a914b109c82548a38c4e4b2a432c04f23b9217e03388d690af110c4254853a18e44f2428c42103c51b0e32486c2830b1a9c0c2482b80fa3d6a414c05110bd209622183d49033421c0f280ad21e105b6199816d1a95205621e87d28fe709148d647d18c6a444a3c0c63d08961f823a9c4e90ab6151a361c44d021e07e235dd1690a411a5606a93568cc3035c9b5465f8f0a0e5a1c1d0930faa1f442f383831111181e1f983e706420b32301c35508a213322fec42503c516ce08181268b2719242c3c103213914a62238f8689e710c438e830f11f1135e32584510fc1134e0c884490725133684e83548993108c967930689871ca43c087de871b13a42ad852485c71e0c3ef42a9809e161c96842218c5207920e1c7812441061602482c9046905f631284e91029053e0368137036606b2075c3510445037e133836c8187156438840bf86fa090a054c5150e0d02260fd8cde80bf01ac0e1403f8d320aa201bc05f015201c42678471007e13cc0e981d1005200dc0038fcd023e3f1425185af0112053c0c186070bfa04442a380c31b2214a405f40c381d63b1205fc1cf014224ea044c03707fe0fd40e7811105fa02fc7238d851c46375c16d8088817f02fc0e784b306a902fe1fa83ff05fa073c0be8ddf1b1a02260f589c280bf02a40618d1d00be131c2668d2d0e8a34c202fc0c31a3a022400381cd03a602fc698805f1a2a012416480e31d8a14648ef405f8152030c05f8d31000e347406f8d2d00be14f44fe4129872e0e3a02fc0c3000e02a405f8d3101be347404486070bfa342402f8ec50a8d017e9158d1100be001c7e68d25007a1a64238829f01a2450c279884f1a32429490591670d8234ec6a182212235037e9158d111a3a02241f683f507f6073c29885190f5e34243da87b90cd64c1c69f81eb08c23484744834d17c502fe0618089000e3f3492787f31a3a02a4297938a8153030c00381cf017e04a405480891f9a214c1aa40a9825202fc00381cf0152037c01b8fcd06aa03b69d38eaf09523a4a06fc0ed015304a405f80df000e135408f803705c602a47258e4709524e6a054c06d00de06147138d5d1bb61ae405442e380d6073c9418354830b01b403786b7039e0d542548d591c4602a46eb412981be030c7298d311d6604a408f80371ac601bc035806d1c5e36446f186c3015302a40f589248253037c0618d31017e001c30385fd22ba073c01b8fcd030e0d5205fc12909b602fa01fc00f007e00da05fc185017d0aae0348864855300f43a9424b80d2242a0c2c6070bfa0612094c0df0186001c0e681d30112157c26f8129009614746a741858222150a0bec6611c9d04a66988d290d6e084c252800703a207340e984df08de1a94025851d0052124c07180550b1a0a7c1648d0d1a2a00e44cf40df8dca030c06f82651031037e003869b01be1bac2698ec5006e03ae06c870681bf030c09480eb001e015404680c3000e07340e980891a7634647e691671a4a037c42e85192202038c14f82c91a2a050e01e8699228503ae01b80eb007e0612075c007006e3f3434d80c3029e1ed4383851901d504a630385fd1a3a) (ReplayFast.packedGroup 6 0x245c9cb530d8c4a149a41cc4431071214e20483110dfa214a984c31f083e4952983c31108b547761d0845aa3270a248c987b0a2a3235c3b091509fdf10f40f74feb9fde12dc2588fea9c7b0ebc71e4d99886a477217cc3b705f1353e0ab8d988e4f18446a7416d884a05b2075c03901d50a6e393829a87ff0ffc01b86f507da0b4242dc06910b53e3e31c8f8ea60b103c9af4c898c82322292bc07324ad42b637090ac906301a4418493f927e07f449c42338d3a08ca981c5af203931ee218842d085631ea97fc66f0cfa1c3a979c1ff12b14b6e32692daa48f2d243e88b5697ff2fb43e88bfea487490c92352ef82c608c41b452e591ba36562078d94a5c317642e484a29bd70f1c6f5525182aa494296dc4fb13ae08044c152cf8c6218cc3178c1aa597162c1b650258bf618142a3501d80f6128a7fbc6d70d093cc641592af05013cbe79784a91e613fbe7f784ab1fed3ca680e84ab2049341e683848c9e4f225c22d4f259e523c942548f26a58f19a425152bd87e20f9c1b5529f84224a7a95ac471256317ec30285409a3b073c68e52a782e20dba94fc21505994a6e307860d19b54a1e307860d19194a0e02e8924a4a315c492852778d3a1a841b552758d3e48e2935c225078a0a12931c437260a0e2a723c6130c1e18345d44d0780a2341a543c60f0c1a2a1a19ac33507fa0cdc723525d884a36ec1b6836b042235fa408c211102148b6108922ca4b32f243808c0c81a7034c01452538ce24eba928c335253d283e3348a0ea49f191c6988451092e07d2923c9d303fa266a921c1ff040225fa918c3e70fc9357e0238d5ea45b084c13d52258c5e2f22474c8e9274a2e62474c1ff04022d3a469c8e911a623a45664c4f8d4a122a1afc503189d0d6e1af835aa4431ef419992469a0f108c025804f1a0d39d603980751ce948562a78c549a9b10940e690cb1a9a1012909c2252739088606b8220a41f245c99449c193c64ca44e0520b8bde04f2903c62f18a934de317859c802f005c69b51fd95be4ca458d51fb8c4e22928fcc32101424dfa8f2c103164d477e00c800f02ed477631b818103dd476e27480d90aba445a434d32d10d21ec2668c0a119a1448e21686390622102414487b1124e24bc8719123100e1cac1a0845aa38b11242c951c3886210bc60e51b182063e328d6c7b1234b434c68a45878c92110c2c351a3a1a61f228c8c3292245359e6b38b149dff111477f518f877209140988528a31b1a9c11a518b88424b92379c3c50de5461e06d917f82ba077a713c4511c4e0c140d64461888a118219ec33d080945ee1e1822b013609ea840c4130c3242028bcc1c5038e2d528b9c5d906a9248e0ef8761027e248a8a0c62902ba450217cc18b05f1428e85187d0a2e3103c1d088d722db42cc8a7516b8ed64bca8b4d1b9056545961448f06a2bb0f04584510f83021d9277fc3bd267535e677f910f206520e63228d78855f071441c82af03b5079e21381e68faf10dc3eb514988220a8c1a68341258d450e8768bcaa28303740f0513f8416496411f513d98de0e8463c513b881e1f22747c10b1d1e00a23aac6d30ea9448e14484110ff11f2e20a87caa23f19a435389d8a237245c3e28349a1c61fe41a482b0a2131bf420c89172212444e2f087c8a21f435c375904aa2130a2420c90e30ff20d046d54d538df6354a3c6c44b0c8e1e3439187e4a1f31e143f250f58fd24b52854c43321511e3632386850f1a1ca43f2435386520d4a877c5ed23c921ee21b887b0715436e226810f25c1433e1e7827aa173110420f8313231d42d621f92fe8faf18d43eb50858772107c18f9348a09b105468a4f4387be0c9c7a1504b8cd21cc281ac443219d3f8619c839688c3107c2304fd38c6e3412701c44b1c053f1625b86de9f871b243424fc187d20e5a1a1c5670af90abe1a5834324a60aba41cc41110713e1e37282829eb708dc07282fc99a7112c3c287e919a50be619c87f281630be40584f0788661c7431a9276907320cc41c888910d63c1a7a1c395046e0bba783c3df06820aba3b2c4370ee646443e8424d849a0bf2349c7650d253bfe38e90349dfb1cd43e44c038c3e052460140498092011c1b4449f893e1b62395c40b0561037e06f83708e4b1c943954efb8d1e088a77bc40b05693bce376854a9ddb0db4026836a9ba308ac6e84ee98a1241349944ee5a3721f12770c6a70e111f5e3b987d69daf0ccc3b48767049d3b4e3e0920e8e5b1c9c3968684834306840cd80289a7f1efc69f40b1816245fa767c5710c1113b62a3854509da4c0a75fca8d152200a275dc1cd218218a45484ddf8eb2377a75bc07b035934761998d1c9d670dac2028219050e0ac2757c61b26410f9642183e48bd317a428249d984fa0a1403790f687071a9c86b423b887621bc1c14239847608e44ec4ea388761c741784e9f8c9242aa74dc37711113a5e0e085c903611b1e36286c69d271b6c1404e8f831e44b2744c5710b7127760ca89dc9d031b44398477d8ade1df473ec7670ead39e62548f429ceb0ccc1c94e7183ea01cc84e4e6d884605a406d81de9ccb2454730d0930fa139762f685f10a95396635182ce8d8f1b1c3f24e4386ee390a729c49d1c9f19042a04e4b924e1f42723c5730c110d761ae84049c8710cc1bf82e124d5378e32481f51bc6427271ec3330f0a)))) (q (q (ReplayFast.packedGroup 6 0x12cc7484cd59d6212a474a48ef8bf60fdc08c909c8b4f4e24252804308020fbc1fe86ad255e123c8f4857506da08d406c82d10dea135447784ad1dba169c9b78d7d1c5a36e476d837f0e9e49ec1a7890491df3934470c7451d611e263c488598f3e3b323c4c4a5095212b43c4913f102f1e7c75647898f121b34334804308020fbc1fe814f0f3e1e641b68235047e392472884d524fa0b422d3c6890d16429c76d84d51df108fe39d8f0c847b09b4134825704e239ec718823d047e0dfc265ceef074b1e7c778423f9cf638c475a888710c2221472a8459074908f613482711caa095c718826d047e08f47188e7b1bca0df41fe83f7072610042d3853d05fe132a2d3ce311cf637941be83fd07ee0e4c2008816847f09c412b8e3104da39ec03384a504d210041fb83fd092e3bbc1ca837f047e169c40bc2fd0997395473d83ef07ee132a2d3c23f04e2095c718826d1cf6019c25284971dde0dfc1fe83f7072a09a472a840107de14f417f84cb88ba1164639423f84d209c472a82571c6208f616e84ca80cf09c4033823f047a3ad211fc06704e243a412b92271c6108f6033827121d242941368e7b04ae38c41348e550b4e37943df87bd047e364c16d806111c208f48c286b106ea366c777423f84e2095c134826d00ce395423890e9214a39ec71887c10c0a100c2fd85f3042214f477386bd05ba08fc40b837f0eaa3bba40bcee71caa1a9c39b8ee28b4f019446a837d22ce3ad411e84cba71e3b9a033d0e9228e4294136826904ae3604265806722421ae42d38dd51aee205c6f8837f110e08fc6ee82dd0a7a37b240bd0b710b237722d3c6b90b4e478c74390b710b239ca033c257099643a48a38dcf102e4e2471480670931205e26585fb07ee133c99544cb84ae09a413690e91b02205c47690e509961ac435c88ef2711132e12b826904da43a46c090a50f7e1ef42658cd5224249ec1ba8cd91b06367e3698d9b8b6e1e4a6c1d147214a459c93d83750f7e1ef42d887930d9a216475e4cd9a1d242948b3826d19b2360c741853d244e39ca66cd0e9214a459c8a391851b3e3c2429e88591d8d3356265825721d2451c66a84991c51335612b826d04d243a46c0881711da439447786cf270123be1fe83f704ae09b485b839508e21f043df8211227e1a1471286ab1c7600ec6d485af029d132e26588ef014a125a477c25704da09a48748d81008608446cd83ef07ee117422c88ef014a2c62477c3f7014e0d5452b8de28997095c134826d21d2360440b88ef110a132c6cd83f707de1ef422e8459271a38fc1d28cd5014e2c8c3b985c7163d33561aa8cd916321dcc0c98cd4a71b01a4763837f0749366e73980691c4135f671680691d61132e12b826d04d243a46c08d7d1b36132a9c0c73b1c71374e3ac86f50f85366e29893810a62366c3a28e769b370dfc6cbc7451db9132e6be825704d209b48748d81214a132c8908d9f06fe360a265c5fb07ee1d1471684cb099935f623883fd07ee095c136839504d243a46c090a50f8210043df82111ba60bf49c68d7d22420b746cd86cf227e1a146c386a70a5e00246cb84fd1b1d35f623887c10f7e08446be82df1c721b3c89f86851c4a1a9c29780091c6a13f4716538d814a31d26e9c25704da0ff41fb839523ad360685283f707fa387c72292371ba64e341ca8e6706fe461444380611c9a36048ebc5af036e475a9c6d147216e216472650e984d2095c13888eb21d239549c68e1ea7231ce4728538d8d7247dc73186df0d1a47a4724537f8e7239343678e5ea1d323ac136826904ae09c41fb83fd102e39ec71890e91d6a4dfc3b788d906fe0e546f281b71cf60fbc1fb845d270b1164586537f84e2095c134826d11d6205c8748eb526fe0aac718537f84e23bbc12b8e310f821ef416b82dd270a3b9a89fc7c10f7e084423786ad0d0943a613890e9216e3bba874c27104ae09a413690e91d32119c2388e311cf61f043df83f707fa08443b786c106fe0e549bf86850d0e1a9c3558ee31dd61d3c89f8ee7271a4e3e16d853d1b254e36718837f0d8201c411f886111a21de42cb84cf223944fe16e86e7227d4dfe718837f08020fdc36782ff1dce0b742678c74a1d311c47188e7b0f82100430287bf080617ec1fb85f307fa084435684c50eaa1a1477783950d9e0dfc17f8ee705ba31d240bc0430f821efc10890e908e24dfc35686850d9e1d0439d87451dea205c76c537f88e21f043df821126fe1a1435886cf24224e2e39d8ea0a6ff1a9c35592050d724df63a08e34a40b1d048fb8ef8a1d310041fb937d26fe4e2487482d705fa48143a285351c5948168fb82ab1d821eac76650e9a71248147398e210e8a39dc29a90e91b054e2635b86b91c5148163e087bd240a4e163668730a40b47dc9c292051e1e4e1e3d58f14a40b0dfc288868d240a3a429c2ce29269238929bfc0430f821efc108846f0d5a1a14358937ea7031d14716537f8e8247dc26c91e9091e3be428a87451db54df69be873b1d794df639d87411dea4d2475084d526e31d1476c536f9cfe135473b535f9d6a3a642558d32a14f1a343458ea48287429c0a152dd82e24b740bb53498d1a12a48db53478842077a99dc34f0a7114fe020853ea65707d41aa53238c7e110c0fa510b89d2442a721c71d1c85382670485b4a643429c46a5317924e) (q (ReplayFast.packedGroup 6 0x17cc3de84970b6e1b4c3aa84a50f261a1c3718375048639ea015c067026609ac0158d231c4239ec35c81191d0e08f41b38e6f2422016c24dc8f123b209b21b3d13f0d9a3a0c028826b1cf61ce473b8733273239fa11ec4b7096239bc73986d3227d0466033802b1a46388402d8dd5026609ac73d83ef07fa478c43190a523b223ac08c823d094a12dc2588e6f1ce6127c41492cb255d08f60c38e8506ce49846d74119826609ac0158e7b0582046439f8e7e823304cc135802b1cf638846ea91e310ba43940338d2305820afc73f8d57023208f4258849b1ce508f63b7823d09371e1c3998e82823300b434491ca805704cc135802b09360464718805b2436218c8ec88d51d3200cc04048d584d638c490d886323b22354473c829067e242246ac26b1c62016c442c2bf2566359208cc133005604643bc88850e6638d2442c7790936016c90d886323b21ccc484833f110a09b474e48858ef220a415f92b31ad1217e7168e251c521ff471a4119805604cc24d83fd07ee0e4c35a8779023238d46e78e390d121cfc02c88d50dbe23ac478914723b2217c136888491ab12dc25888858f0e38a208cc7790d6a016c8c290a511d604646f68de90b561cfc25b84b10f0e37723bcc7c10ef1046602d918510c647640438909067e016c8c2886323b209b425284b9096204643c38ea1255e127c2c58dc523fe3c123c3c6cf227e336208cc76f0bf618042dc8e91255e15d42c6858b0231126e13580671a66346c68986b90936205c69e86cf1a5623642cd8786902f1f043998d390ef30b04770449ba3c6429447580670f821efc108913f1a4e44449a484b31a5634bc23886850d4e34e439980bf8a5e34f2015c13304d60ff41fb839300ce1efc3de802b017e08fc6a240bf8f7e1ef405f8e3f047f1b4c11f40bf80b602fc3698eef1be248dc43191d904da3aa404384a5255e16342c5877884db12dc84140bf80b611c43e087bf0f7a084489f86850d0e09b424d823f017e37c224dc7bf0f7a126a136c7bf0f7a09b424dc23f1ddd09b63df87bd096e3aa411fc5ad0f2500ae099826b07fa0fdc1c980670f7e1ef4015913f093609b411f935f0f264e242cb881710b312c425b8e90902f019c3c38d2a89373c6424d88171a66346c9048d26902f126c42c881689371efc3de8de51be237746ec93890f26165c24d8861a3e24d2242cc37d10b2235491b8eb490b31efc3de886110c646f48ec91e7010a165c01987931d51205e7188e2925063892015c067026609ac358802b1c62346c7148e3f0962205c8ec88f123ee1e6471d48178962021a015c067026609ac01586cd1dde35146f88ec7096248dc2c8886280571ac40338f19026609ac1fe83f707261b64015837d1a2637946ee84b1237e205a418d14724f11e1e25280671a66344c25491c11a4e343c2c692ae80571ac493d90a511d62184442866904d6019c3e088590f0e0b5c1898709005620c46998d3d0e6634e2015c6b100ce00ac69985ab1a7100ae33486b1123200ac1d147878d6249ec85288eb04d6019c3c388169063019c25883a326be0cfc414402b867e00ac11a48179a26379425891f71be61e546f747878f0e12948e647878bf60fdc40b87871a7a3b9c258932a8f0f1ef438e8787198d205e63a87878f3e3bc42588d488267019c14186e10265169e75684ab1a9104ce10883fd07ee0e4c03382830d421e8c3e087bf0bf6180489f868508e216e43d787b50dca04cc11f826d1d9a169c2558dd91cde3a942cd88e68b4f348c689837f0b362932136cd451d8e12ac754426986fe0e146ea423f9a3638a42558e24847b38846ea8e7311b23a1a099c5fb0c0211c42dc83fd07ee0e4c3de8a4714f62a0c3b98e871c7e03361be8df080cf095c134826d00ce08f42d380cd216e08fc89f83fd07ee0e4c3cf8787026639aa11fc8590952205a099c7bf0f7a1e4c3cf86cd047d03362d3823d00ce1294136826904ae0fbc1fb87bd019a04cc66a88311d9a23be32c88d188ba1fba418c4a91af904ce2fd86010b724abc8f485750b1a04cc7438e3f1be21de66e491ff1e1d04ce1f783fd06da4e241fb8393023238846ea8e731b5e3a14099883082334e2408c8dcf1c5236a471d83810b360d3c64e411986fe04646f78da31bba1a2c1a7874f120a221a08cd23710c2234408c859b1d8247fc6da411986fe470464e87790eba371a066c07108e2169c11e8067094a09b413482570086100430283ef07fa1804108811911de12cc6be86ad091e47a424f836d027a08d401480cd262523be6f08e511c5a23bc73b4d7d9bb238947378e4911df48dc1be84592261127e3568864823301c4297847107fa0fdc13685a700ce129413482710086100430283ef0c0208440508119023e11740598029027a127c4774d7791a63db224fc3ef04d20fdc136845d04ae09c43e087bf0f7a084424f85610d0a1fbc35587ba91df1ef42b085db0fde163c3dd45a780ce1294136825707ee0ff403685a7092e0e540db85af23ae44740d588ef204933662978e948f131cec76c45a784d2095c1368067047a12943c48cd9255e16c42c685a699b30fbc1fb83fd036e16c41ca845d1aee12a47398e4d1c5233647634d7787de0fdc22e83fd072a3aa47128e6f1c9233661bf93848f130fdc1fe8789072a053c0db81ab0b4e23bc66accd5095a) (ReplayFast.packedGroup 6 0xac133820b097212dc25883c5026639240288e50826744848b3813300a23a442978ea080a3014441441339db23ac429e8d8e80a3014420083ef0265082e08c802b0416090c3d68ead006608f2121c1190416092c47891d904860aae01986648487016c01582670232082c12188eb22ce44847508d870a7a489c748424ba14e1442121c6b900b63924346849b0dbd08f634687bf06c61aac3b6857509064364288420b823200ac13387c10c0a100c2fd85f3042211bc356820b047a090c3aa8e67030e398c3d68e6a848708f472692671cc61ab43df836323c108f689f805b11d6451c11e8e5f0d9e49e4726423da72223c48ec805b010600b49568d548417016c08c916704164dc41058119227e016c01586cd047a49fc4728d9704861d040c3824b055606143a28d6085571d1476a424b8d5a1f041b182251df235c428e870e8487046402d820b237e08f689f86cf11c1082e02d91670232448489f820b11d623c48ec88e5047a1b3c12185351b15090e08c805b237e082a11ec6ad1ada4adc9138ebc8417016c8b3913f00a20464015826f0e82082c36693991de9082e3a0805b22ce448489f86ad0f8208f4367820b0152054211ed13f0db21ff477a420b830e44fc02886d9221a14d42c58d9c82674ab49cc82d0823300ac13787b71de1037e39e8ed08057019c1fb83fd0056046406f824302660a0c71883a5072a3bbc1058eb5057e014411e82ab049636f211ec7bd063e1304957858b0b9608f215fc471074a3bbc1bf87c10c0a1efc2f987bd04223a6424f822905820afc18986851dc6149c6b286cf0a0631dc773871d1995127e03d8eef0f7e0aac6de88e304963bac008822b045e1db42e885bf03590aae09b85af036a3ada125c8e312123bac19f93748417046406f81331c62090c03383a51dde486c43191d900b612541058e9926be420a105c13301be090c08c8067050638c41d28eef2436218c8ec805b110a239c77741338dc20844350820b04d6090c08c87c10f7e44fc34281330f6a3b32099c3f707fa092c25587a3072a04cc3728a4706fe1ed472041339c7e399c20083f70dca04cc17f8f0905ba289a125c7b51d59090e06f80671a661ed46a4420b8f821efc2388fc281bf046401580670db60a0c06f820b1a36349c42a8d2b0486018468588170a7a34f2121c06710aa34ac35c87bf0f7a090c47590a5230a49ec6a283751b3d090e03388551a5601ec34686b90b5e090c6a2890f094a205c88e8d3c848738bc24b420b81be019c36d82830416017449284b10d6e0aac258805d237d082e06f80670db60a0c08c802b0422092c7128e9100b6082c90d90a511d6127c25c8e950a5e3a843998242893f1ae4155c5ab04871de474e420b9d221efc3de8ea9041616dc36984970d0e1e4c25283750485092e03386db05061a3425b824b21ca23b436f85110d664e243bc8e391c6a14bc39f8e2c849700ac08c82ab093e12dc34692190aea092c8ec88f10dbe14443318e3b097e4cec6d4424b855612dc2c8824b1c7600ec6d445918d1a12dc90c857500560464155849f049612fe09b804d0f82181420185fb0be608447148e3f08e2125c3aa85d9045a05d224fc4b70d1a0fdc1fe876f0d6a0e5436f88ed11d64394852921b1c5238ec03d803b1b5216bc09b81b503590aae25b868d05561ad436f83678b2223c2155c6ab096e1a343e086050f7e100c2fd85f304220d9c23886850eaa1ac436f88f123b20aaa1b3c7991d8d0aae71f824b80b609b2105c7c10c0a100c2fd85f31d523a44238875481bf082c15584b100ba037c1258e3b0f563902125d13f0d6246848fb40df8556082c89f80670db60a0c01583670d9a1e6489f86b107de0ff412580df10520b0424f8f052576371224fc4b1093e1ccc77c424b896244fc3588137036a163495784d1097e3b6476d824b0d16363c039885a897f12c491388eb23ee1ce4782436784160aac258913f0d6204641b393871e1e127e91991f686cf12c491e42ab8416019c36d82830232346c15587ab1a910aae034913f00ce35043458367255e15d42c68d0f069e0aac6a291850e9e24121b3c069094a13444878d2f1a8a1ce43668d3c85571b34155420ba27e019c36d8283041634ac36782ab902e34f2105c0670db60a0c1058118847b1fbc3dd420ba27e1de41058e291d72016c34487331d7a1b34763890f094a4abc2c6858b1b6a238c760420ba27e1ab423787c10c0a100c2fd85f304221d54367820b1e121ccc0a8420ba27e1b3c1058ef51c721a2402d890f094a4abc24f858b1b8a238c782420b88ee1ccc39c885f1daa12fc957849f0b1637044718ef88233019c08c8e6f227e08f473986c90d9e0a0c1058e7a847b0464737913f047a1b8473d423d823239bc89f80671a46388402d86db09620a0c35887791cfe46fc2d541199c420464739823d1cf6019c691805b124908f60338d23023239cc2558e2104d6391415586c504790aae7228e21026608f69348e8282671f043de873105ae0aaa08cc7c10f7e084423881191cf61a847e141199c42084401580671a46016c08c8e8708e21b6c14181330d9e082e74187330ef239fa099c68d0d82019c691846700b6082c3e087bf0f7a084434286a70d5639fc74292c90e9e23b447588a1214a1b9c1208e8305ae1cc208cc4710f8218143df84030bf6))) (q (ReplayFast.packedGroup 6 0xd8e2a98a76825304a48608363039a073c24085cb08de3aac0e68027002a05c46e5857912d90d8e237812921823aac2388ecb07da07341fa81cf06c60dc40dd81bd1a8e117c25581ed0baa0d521b8c46f1d560fb40e683fb039e11d41b68dcb0b2a0efc2bc89a914ca07ec4f44363825243042378eab039a073c23a83631b9616542bc89a913d207f42eb8a9a86c711bc75584711d9607341fa8027002a06ec0da81771a8e173c255932a825311c423783fd07ee0fbc0048ecd02520dc41b181bb036a169c2ec932a86c7002470c846f1d5a11d46e6859506c50dc61b881bd06d504a62378ead00120fbc1fe8027002a04a42ba85791b9a46740ba412988de009c00a84750b5616542e685b102de25842388ecd08de3ab41f784a70b4e04a476f45b180120fbc1fe919c8b5700241f783fd0b56467451d45ab801238640138015067e0d440ba8dcc8b2311cc23a8f111e2618222c5c67d0cde11cc237851f0a420b14384451d889638f2288c63110ed140e8928650897f424c48b84bf19e2270227dc9bb130626bc84a899889970734311823e897f2a549948a20893f3b8c77a873b1cb5126e37d86fd1429120e98490f6890324fc4bb4143854e050a1d2c6fb15210e4619287ee86cf0c6c082918e86c715e41a88a3a86c31bec545431f889a4272173c62119dd0b0625b8e78857f187c985939685570c8411282ce84cf18e44f982558abe092a129c6570ca64302125c47108e619240818542847f1ef431e90c0810712e434680330902227c02b84b90105014e02c8052847b3fac792422f88321bf430887c883db13ec0f6420b8dd6412c38341338ee60542094c11f03c9046602e9278820f01a448740a9a28e0b9a03ec8591a5612a46934067a2c234bc2588eb0805b335401640519d6a00b674c84a71da100ae3df87bd047d002620083f707fa019c015825904a6095401684a500121b5c415913f00fa02a469984b500a23b42054c4a510561b5c20083f707fa12dc25980511a5d01f6252882b0dae10041fb83fd1a4e3a6425c8e9500a343ec98185ad025100260168009005609640338d2b1d6a12e425b8eb100a23a42016c02d001201f4758802b04a6393412c8eb50f821d0475c86a714e901f6108802b01be1a9c016825304b201f472a8e5b1ca21ccc2978e5e80fb00ac12c802d0422037c35386d7015201f42fd83f7098e4caa054c82100fb3b4402dc7411da900b6004802b04a60964108802d0d56037c08c8eb4805b00b4015825504a6096410880a900b61b5c06f913f0d0e08bc03e873f1d32379401984fd00b228a203ec07d020e00ec099873f1cf504ce3a18e491cce398c6d6874f2675041e2388137005217ec1fb85af036a46ac083909c80b702a437a805b005a0024015825304b23ad41058e4c815302a402d802d0056094c09986a71cb6082e1b39204826702a4004802b04a6084406f81198e8a393206fc7c10f7e11c47fb40a9801200ac12c87c10f7e084475a8ee308e21b5c353868480b700ac12c825300b6002401582530f82181420185fb0be6084405487450d6a39347338e5b08e21a9c3aa40a9801200ac12982590f7e395475a8ee30e7a11c435391031dcd016e3a1873f1ca900b6004802b04a6096403387c10f7e08446998d1f1a5611c436b86850d4e1d0469c400980ce00b401582591a66094c68f805b01be23ac8a386b70f821d0469c86a70e0e02a42788d27001249e206fd1b726921a1c0548d26807716c401d40518056095412983ef07fa1344028405b80560964033802d1a66125412a825307de0ff425284a922c2349c697805180a24aba016c49500560954129825900ce0fbc1fe805b005a1294257935f255e3b44028c58b0b1a0db4028402d8056094c12c805b1caa01743e087bf023211bc35691751dce04cc4558813010200b46b292ad01bd04ce08c913f0d62488a08cc02b04b2016c02e8e9900660204404914700ba126435f84ca817f1d1439c8e5e80b712c435b805d22c500ee3df87bd0daa0e443c9402b80ce00ac08c805b1a3602fc71284b700661ecc71d87a71c7e061c47688f121ca476411e803b0aea36a40268361037a05d409b86911b9d02fe02d802b0232099c70f87451c5a13443d2937c80b70464015826700ce016c1e2820b0266349c05f916100a234ba05fc05b00ce046405f88eb041634ac03488308267016c033802b04ce347c08c80bf11d642948908d0b041634ac03491671a7a092c3668d4523c6344c03983cf11da439434684a910b604dc3d98d0f02663502125c067227e2494693420b80b6019c01582671a3e046405f88eb214a4484685853d00b6019c69e802b04ce347c39d8118826712a401d40a98f821d143a08d2f015234e205fc05b00ce02fc69386ad0056099c68f81190d721f0409985ab1a721d1438385151a5d04ce02d8067017e349c01582671a3e046425287450e8234bc3d28d38817f019c015826700b6347c08c86b90d1a4d2436f8d2b09661cec05f8d2e80b70464099820b0962016c8f5423d8d1a12dc90c420b823200ac133820b227e08f41e28050847b08f43a2937e847b394475886cf0f11082e015813310c6476408c8267041608f425c8243896e3a5211ec2ab1c921d1474a420b80561ecc09990a511d6046435c8267214e3f147248e910a5e4e2a099c05b0232) (q (ReplayFast.packedGroup 6 0xc748738355127e06c6051812c828700bc238846f06aa173c14e40ed854219f433b8731005a00bc08787ef0f6e110418e835508be176449f402d805e19f43378707054215540a183ed0fde0a8433e86770e6211bc3cf87b7005a410c237867d0cde1c1c82283190e823fb2016c453054219f433787070cee1cc4238802d20ae416418c87411fe900b62378471054203b401684a920ce40ac33e866f0e0e0a8483186770e62043c16b8471004e007423982411fb60bec1228fd119120d840d8859b1f41090635f806904820dfc89843ed88e211bc823905b095241a20a1c2a10cee19f439882d708e211bc3d187b5208e416c839907109561afc7a6826504ee09c47ef9003000601a40a1824080fb01f49af42a18cfa19dc398866f0ac200bc2af855d21da0fb43f7870706aa0d0c14e86fb05410fb633e86770e6212fc1f685b6897f19dc33e87310e2614cc876855d0ac2153401786110b6e0fbc20f8421218212fc3158651127e170496745b7a3da1edc40745958c6218cc4fc44bf91b612fc46e410f88e211cc324810f0a85117e210845c874f07b4017433d82023e32133c40f1a2907b68d881ed04ce0a761d3895c84cf07b401387e9088a334c3de867d0d02008c0d7893f039a1084873845f06460f0414e833c83db099c8d885d90ba217241aa81ed037a0d0c2aa860f0df60e944f689e913ae18bc9729126874b183c31981ff0ca2315453288dd1416245c34a88d714690d0e52f81ff13c50a86238846f209e417c25580a11ead06f622281bc83db099c8d885d10f7a19340f684450fd20f3422f83ed0c564922133d1b10c9a1aac0f6823d8fd241ba0ecc4b11e7506f63f4933e82ef22e446f4167840224e2017c02f14de0a844da897710a22a6c2108027003a005401182211d7e18540bb89151236424c4618167079a0d0c3f4880f14fe2aac51782670f6105de00a8027004600740178a6f054226d421082211d7e16dc0178a6f054226d44bb885115361a5446b8a4282cf1ab4017c977047a11640bb8a43004e007400a8023074a165475f85d9005e29fc0b383c70f6a3dea0b3c46f02ce06f454d847903b10e9622c8177148600bc238846f0bb229fc1d28663037a1992331c02f074a0f1c238846f0d810e96238846f037e06ec7b98f7709523dd211ec9770bb225dc11e8595152108f61d28977047a287c53f861b2652246c4618343805e17442e48a9b154211e41a1423d864229fc238846f014208f21d2c3a512ee16560bb8a4308a649bc34381ec874b0e9400a80270046007475f86db0c36103c3e4891d100605dc521845308e21d343a4854d0e26092c8cb81ed216225da0bbc97702ee1d842ca417792ee05dc2cac5d1153505de2ca897708a607b419f802f0cde11c401380150d0211bc2ba876d02ee3dfc7be86630bb23de453f87b909523e0a2cac33f005e19f43378027003a005434080230da62a6c3b687610daa05d435986890e1e3afc2ca8f848dab1b4c54d8617005e1724550856722a11b4e2e889768d9343041fb85928cc70e7c1d086628ccb19947948f328d8319947bb46b3804e005421380d523f605d40ef46b19a524a22356cbf714dd1aae33e866f08e611bc31480d70a4e229438442a187960a8451786ab03aa0c94356866f002a287c017867d004e1c2418686fd1ee205dc2e8816e8d5b187c3558a43082600bc35680b503b620f449080d91a2a2a42356c32508c6107c19282a1145e1fa4555871d08ba4a2422186f513e64e5c8698cf08547157409742a18542302455542a185420c748ca42a18d56290c20981c5005e19f4337801506321ab45298329086e0f2c4178709143e08d430f90bb0dfa245448f8889100a076c15182a11f751ab618c84410cde00541d8824508ba20bc1f48235072a1e7413e46ab883a0ef44078a2f064a0ef433b801d1faa43dc4bb80a1242609ec50f82190d1b0a241868932805f00bc4bb45ab883a16aa331c66314a5173e05184de805f173c537813f0b9217642e88aa114fe2a6c2b3802f0d1a1a24548861708f21aac52187610af6230c48d8e0a8d57174454d85d914fe1a245488479077619f4337846f06661a5448185950e1e1eac827468d805e0eec2e7813f03da198e0c88690805f174454d85d914fe172455085cf14de04fc337868114a600bc5218149136a1db4331847915221a2631493508cc71d842e8847108de198c81f81b90f4e3e6c2cd905283b31ed4811402f94a61aac0db85c9004e00740d881e9005e26d40eb81d90ba22a6c2ec8a7f0d1a1a2453f85510af3345437d891d11721422017c3c70cfa19bc238846f03aa49bc34a857904062a443878a1f10921c044068f3f207a017401780808d570f1c09f869181420702346c4790d132a44343c55d0495197e199844b0cbd199679784b1096e406a331c66f0d0211bc19f83a10ec21db481045798ba22a6c2ec8a7f0b9e29bc33784710d0211e42bc8a9124de290c3b683a11e6a12ac81345cf8b9e26d40e2813f0836174454d814914860efc20e932f20de28bc2e487e90f562a84555836d0c6a10ec19383f1232611741918a1e8b9f04fc21090870c520e942f685f31d764d1c05a88511536176453f84790aa2142445c80d5123a16de9948a1e86b3103c1ac45b1882a431c46b45ab86660ea41b645958e02287a1b8c3c51ad5) (ReplayFast.packedGroup 6 0xaa489b4343802a0b4416680ad21f9093600a844705260ccc7e48d9103a60ffc02480291cea0932016c02d1e162da417dc1fb1795034e33586a50a41032600a80c901a50a7600a80cf1f9d09be00a853f005203140b741ed802a1a9c881408980224722017c8e9181e02245d6402d805a07f40ff8b5e805b2d0c1008bc080472b140fe8aae803b0eb4951401584de00bc01183a503fe00744f685c90029007601783a503fe008c0f689f905f60a7431786ab150e0074016849f0ca2236c84987d10b162744082844704a60d0a034c29300d10e9600a85d9003a295c00a85d70ba200bc17d802313ae1aac52f854f07490bee00e80150bae00bc01192da85bb040459442db918622da14ec5d1002909be2eb801484ab1dbc34b425385260c5c18140238c92008a034c44d20b9008e016847108e6040c2a54015803a01a42528015005e07b401185db0c220a74013897d129a18c4120c55502cf140c3d840278c8a0902011c015005e07b403485bf04de19f4337802323f6009c06b870905f5009e4b3854f05b9008e00a8023005d005625f80150c7e073c364401580d2172c00e867d0cde009c00a87ff039a188c657891101ae1c3c237896712da251423c87011d3a094c8274069803a01a4017829d04aa2582034c5d312c1008e00e816712b90076265802f03da008c265802f003a161c2ca40238046132c016850f0936040424182db0901007600e83a90b0e01a4265802f0a66147c27d88db2126162c3d881fd137501a6265802f0a66008c20f832324aa00b4239854d0aaa0d540518e53025e01a406c81fd093d13ee265802f09f619421d4c4cb005e0ea416dc0230cfa19bc06a90df0d661c1c155401d80460c8c2658677003a0b6c87b8483087e0ec42c3845f09010b6e07284fb099600bc01684710a3e0b6c0f481fd0b7614cc4dd87b10a8a24b42a692ea8a6714cc01145bb8046132c01684710902397445242db8a3e0b6c2c385bb11b6424c2c545bb89f6132c017848121be127c32842db80460c8c2c389f925f61e7c01183230e3a107c92a89d1005a0b6c3b985c913d9164620d81da8a3f147c2c389c68a3f008c265802f0cfa19bc0f48d51129a035486f87070a3d162e4fc87b1138d147e01183230a3d14ce191867d0cde035486f87070a3f0f3494444fb899618440174363887e0d8a26ec6310f61120e011841f21aa008c33b801d0905126e220831511f911d620f90d485b7404c16d8fe484d703541654023804609ac265802f0753161c49f436387524aa2094c31908bd008e19284cb025210841358023005a11c4013801d002a11cc23a90b506c6161c0d3849b0a9604549a381750bb60f048e785b8893719042ed43638abe008a094c1cd0252189c86090df099600bc316826b0046153416ec96718aa2512137c6310c5e2a92135c325005a09ac22090d507d64cf2135d06f0f6a0f2405083250cee19bc00e8015050a0a0c11a928521ed043e976822e80d326ec4c7871d09f5008e011867d0cde11cc237810f005a11c48cb4023899600bc26e80230aaa0d8a011c3cb08de126c97f904504d6000c01e869908e2416429984dd002a008c034826504be3d2c7ff84ab00ba46047af80e308421174221835480d3126c97f846f208a09ac0018699005a41ac23890590a663f74034826f04ee3ffc8b3885d22024a5c28f8f5e84df09ac192827a84d700b424d92ff20d611c482c846f208a14cc26e866f002a09ac11a826f04b209c47ff841d1fba3d2c16e84ab101e289a299c67d0cde1c3c24d802d20d6418c192853289bb11c423784dd014a137a299c73b1ffd147e088854489bb1ed433e866f0e16137424d907089bb132c01785d90aa6259a24fc55313c504a62fd85f3093e1ed43d78128893f19f4337870909ba127c016851f1dce1cdc72a451f805a1d043998e5e893f00b424f44dd8a3e046c26e451f8bf600b46ae44dd805a4ad2265c02d08e211cc5fb86530cb21502076c40101d912fe016847308e2195493243ed895a12e479c43a7a1a64ca21b0c44903e904a60948590863f0ecc41742e78ec23e2a120c101063d08fe20c8143a34633c2016c241005a1ef4013801d028618f411f81cf08a207d412984be847f153411f85d70a9a0b9c4b382a18aa21372125c7e70cb508fe33e866f0dea1c1c310858b006e08fa120c02d0496090415083a68687184432888dd122e0d0c4e08c5503fe282a150c4cb0541090601684510c960904013801d03ea12fc1d3424186c2090401687db07da195c1d343ed8f7a4304003849b08e611bc28f8659074d0d861208360849700b412583a686c319f433787088497161c1f68361049600b422282410cfa19bc013801508de008c96e870925f2188432a80e309363d7c7c0904503ae26944d4847909bb174c1aa44bf8bae389a1f6c7e900590d8601681ed0b9600ba17dc47308de4c32125c24b0059090601682410497132c1d34241805a0e9c016856104960904150c5d70ffd0906191841f2599050e01781ed0059043e384851e805b00b433b867d0e620a84337847108e611bc0828fd10a4216ec28f402d8cee19f439882a108e211cc016863b020a150a076c009059900b615086770cfa1cc401680ed005e043c082835509ba04b418e85d9053903b6016802f0cee19f439882a1021e041407681430882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfdc1fe8d93099a4274028882b0b5a16bc77783971bca0e0495240659caa39ec22c83f707de11740048e0d07fa034c955836b186201941538274810b00247068e7b007a2c9413e806f069636f41f783f708ba06ec72a8459001238341a58dbd067e17ec1fb80650222047c6c9909d04de04dc6f281eb1599019672a84590012383420083ef00b3359416582a515bd00f6004828480730024041803f00720a042fd83f700ca4cac73d8d3300ca1ef401e80591d3212d476886590721016610980df1cf6379402c80091c1a00c43548e091dd5019625f80091c1a34cc0188e7b1d6a017401e8085101644042da87ab1dd500f60048e0d1a6600c43de80eb0cb21eac3f78eeb08a60d3494885b48073020c01f8039007a09742fd83f70f7a0ff408b8325213a1fbc2e281ab0f3e0e5201ec0091c1a020c73d803f07de0ff46f281f9067e0dac1b492ab1d32097434c803d1c620194111884f214a46143ca8eee83f337940048e0d010639ec30285fb07ee17cc1fe835f069a0d2c7758dbd25563a6412e83931c620df40918117023a3b446c981f91aca14840f584ff17e10d7e01c808304ba379473d83f707fa0e4c71882cd86fa2bfa01cc1b70106048c2fd83f703ea4cac1668e991bca3b440048e0d1cf60fbc2f983fd037647a41b48dbd210e3bac01c834b06be3ad40048e0d04ba38c499085b486bf379403f8e7b07ee1ef41fe8495216e12f47778397115a22bc1c09093122e2f846508b7f19e21cd49cb42cd9bca00247068e7b07de0fdc1fe847700a242dc0dd8eef072e0da46de838106962f840f581171b2509d67e68ee284c3008c574425f87ee164c1aa425b8bf60fdc2664243851a1be48898888836706cc25c84b31a4d06ce1218d2e820f0024347868b1c2903b6907889680a3335402840eb80ce3b4469984af1d6902fe72a8e51095a393202dc309017e016a069c00908020fbc1658fcd01d9020e3db803f8106041c3d3803f1d9a034c6a484b100123da470c40d39e2a041c06981b304c203aa0d9c273020d03ae01f8ecd1c82041c0048e191cd606cc0758ead0e8a3b7c08f8d7325323d52075c06d037e002470c868f23d23c4c0c3885b11da04dc88080eb1b9906ce01f8ecd095212b47568edf09aa1d0478140d39e2a00fc76681070012386420083ef0bf60fdc1fe86011be616e42cd80d31c820e7446c8385095212b47568edf04e6135473582cd1e060a9c61f40d384c2041a01fc107007e1ee4778403f820e034c01f8edf0972120c6a4403f807e14bc78681b30f821ccc9228f02836714540d940d38bf60fdc069932a81d7002470c80eb0f663c4a069c03f04be3c5408380091c324c0c33487b310ca3c4c6e68187220e03aa01fc5fb07ee120401f8531099900fe01f808387523bc201fcedf007e1d14735403f9dbe12040698d73074a3524756810704ea3bc401f84f10106368439c853d1e1900fe12f8f15020e096c72082751de21204756803f09fa3c0c1628a0f260644446f9403f8012386401f829f0dfa19ac78140d39dbe3ab40048e190f8218142f980b509fe0d7c290803f053e034c38743a5820e0e9477884731dbe120e3a282731cd511ce239810689033ab408383a91de212dc2598d491dbe11ce2978f0d04e61cec73543a98f72041a1d2c279020d097e3d381079d16041c6a4825f07523bc41d28481001238643478031096246dc476910108e50e960048e1907523bc40838d4909060e947d48ecc89070ea4004810705010e961d487bb1de2097c08380090426037c1c786a3050a0bd41d243a98752005474580091c32041c6a480310f820ff430087af1e2616d442790a52436390410990ac84bf120c12f8ecd10561b5c1fb83fd2606496a12fc0150906084c0838e8b001238643e084010f7e0fbc1fe849b1de21b2c342869d0d3e1a6c93b825f1e26169c7818e6b059a0d341538c3288e711cc111449b801238640838fa91a91120e1ba8e8b001238640838d4900620fdc1fe8e41072a0e4c24b8ecd110e217488085b51e261e5c2398efb1de112060158ecc820f3a2c1fb83fd020e120c24087a304ca0e52241c0091c320d343d78f128903041c0048e8b07de0ff43d7836b002a1e8c78a87c107fa180413290ad14623902239c0091c320d343cc8f12820f3bc424090b71d9a041c73584730905120677880091c323a2c08383f707fa3c543dd91e91d5a120424d8397093e207476684bf8dae4c0a24fc1b70012386419f834b1b9a01042c7919e893747a475680091c3239ac20087bf07de127c6e680410376163c24d833f0eda05d435181371e060b346f982a707022b7224dc0091c3239ac20083f70935127e0048e191cd610041fb834b09372074766838f21f6120e3a28ede89030024083827c88e711cc88088ed26921d0475684d51e0511ce0048e19253a047c6b944718bf60fdc995446f801209f21d2cf0d03671ccc781410782463a2c0048e1907ee0ff41d282771de21a3c0d98f150d6a1b7c47590a504ba39041ca8107121e478c76680611be6475c6d041b38366097472041b38012386434786b90dbe23b44759101214a44d491b8dcd1be604dc03684970366216c76643a98f463c521d2cedf04ee3bc425684b31d9a3ab485b91e90f750d7e7568f0300123864200860507de17cc6b982d30a4e0ab41af42a98a4a) (ReplayFast.packedGroup 6 0x19fc33887090999147e24d816f073e0ee43d6851f01ae494c266c9410dfa133228fc6710d061db43ac8901027e25cc4a789530c2233d228bc6111c1514560bd859e89ff102420589fe89fb18c43ea44fb851213b638e823a89ab25641888940869b40347dd834d1fcd05c60b88952899b0c4480844cb897e27ec1888a22897f0c341878a06897b20ec846449f8dfa1bec508449b879647545924497a48648a44d8448787420ca43b242cd8c420b321edd33102dd0b9e48e892110d6201c77b83db08b505be2eb867f0cf2004c012895905ce1f9c4bc848702de24d40fd893b20f22524398871d0b96253c33886830eda25a40a487611f11121e21885d7129e19fc3388013004a1a0c1088caf12821c2437e83110b961db40ba89690ec216c45798f8485cf4cd42eb894f0ce2004c012868302de24d42e5876d12d2052417344838cfe19c484484270e0e4a7a240c6fd130911de1848473879e02849164199833248fa0b8c94f0742256204dc013004a085c108836b06d21dac0b8407b8136089c13d407380e601ec7e840c38c82127406142e38c7e0b8a238c55d247511be081912c849718f412544058616453a1fec61508f2143218cc4410632423a094c44102510ea62a690ea859b18ec16640158842188c7918015210d0e96324839da13a39c40694129879604a200ad323002a215a1cdc3490f9507b614982fd219207b416543938c7a1fac22287e08723041466842c788f21412162c6430fbd0b0e394872300a50af615e82c7080902762f982c281270274049802885871c1c38482c5226d02b616190ca802b02b40238014870b42741bec3e703c902fe33983af066619d433480be86bf1e143c043518dd61b3c029434f886218d496285a285eb1ef422890c281bb121c06e852085e7159c317859e85c71884166c5650cb507760c581950191005600a81dc854f005441c426f802a4972134c0151b75097e00a8d4c84b700546af424f802a35fa0d0c015034107e600a8e8e838700541cd41b3802a1e320c3c0151dad05ce00a872c823f00543924119802a13b2084c0150211042e00a810a820f00542fb40eb802a37d2069c0151031033600a81c2817f005412740a9802a1dfa042c0151e91020e00a90f080cf005498a4065802a495a02dc01524bd016600a918880a700543424029802a00a201fc0330956014a01ec64305c500ee0228071098a128c8aa817d091d00e60548808805700fc04180390076097c01586db001200f4091827c807b0024041803900763a4a015c6db001218142fd83f707fa00f4015849726060e54367854723ae0a02015c7ab007a0fdc1fe839300561b6c02d8e211c7e38b46e784b90702016468d405b807a0fdc1fe839300561b6c02d81b300b209a40668e8680b3028400483fd07de0dac2fd83f703ea0e4c2f98aff00b209f408e832503ca35dc2e5817280b700241fe83ef06d60fdc1c9802b00ca016c1348aff00b216343fb822102e5016e00483fd07de0dac7438df100b60b32032c00900a20a0202dc0091d0e385c1a68f0e80a301c42e892e10cd2455201ec03d00ce1b6c02880450c0a17cc3de811d064a1fbc2e592d10a4a123201ec6db08dd00ee01c86db0106002401d8285007600f40fc803f010600e43e087bd1d02047c004825b0222016c6aa8dfb1c9a00d434791b711da440411187ab00c9016e12d873b00123af4709868f236e23b4880929d022235b201dc25d0106016c01e803f0072047c3d58471007600240428e731c0a3b047638db501d6061a042c107001246dc47688eb2202451c08c8d171a4644d4687405b807e020c00483ef07fa097402d807d8f560daa02dc03d00b600fc041803903f200f403e87ab023e041c00486050bf617cc30080851c0244cc2d48d16810b2c0c0698085017e4a0c69140bf820e0d342d48d4080fb0fdc1fe804f0b1a48e4334805b222a006409b90f70f3e0e5a02dc5fb07ee06d4995403d83f200fc0418039023e1b6c00483ef0bf60fdc2f987bd07fa180401e825d00ce01f43d5865906d61fbc3cf845300b6013c137858d036a48e424683970cd2145c87b81e523bd016e004805b096239cc70292931b69016e0048d171a464a4c687403d807a07e401f80830072047c36d87c10f7a0a9c32c85cb017e014474091570d4a016a153c3ef01060fdc22e803f0f7a1fba01ec083007a00e20fcc03f0106047c30285fb03f20bd417942a58ace09d630b915084df163488a85db026e16e20fcc03f010607e4137803f0106047c958426f87de0fdc3de88ee83f3020c122803f023e41f4041803f0c0a0fbc2fd83f70f7a23bc2a1411f87de0fdc3de83fd0dae20ac98185ad072e0e3c08f82f50b8a23420f5c0450919047e1fe882b0b5a0fdc36b9303072e0e3c20083f70f7a171499e83190fdd00f636d803c81d7441c89a40dfa1a62052069cec1069a39ca042ce6f069a3a9201cc0390f6a00fa032c0091c8a37ec1a68e6280b3002402c8dfd1c2a0d3c6d34059a2be0d341a88dae8073020c01c803d010a016400483fd07de0da472a8e7b07ee117422c80a116010166042803d001209f40508e551cf611641fb83ef08ba0024706840100ca034c08f805881a73a6472a8e7b08b20fdc1f7845d0012383420086050be63b4406981111aca0b2c29082a509fe3112069ce7b0bf6)) (q (ReplayFast.packedGroup 6 0x26c21184bf0d321352076c01308a605bc26640ad884a088200dc2891d45004e00d8013064a19fc338832106361c2409182cd0aba19e43418207092e479474f810323621e4c26b409d81ae18a4324806182060e12009c325003602b4030933506360c2433f867104261c1c0b8849f1fc6004c05a811309aa3dac207869f0d160b8415a866f004b21ac48e913a8027006c19280ad00c2004c20383e70ce219fc3838171266a0c2410a86470fc600943898a5b0d561192012c309064a006c05680610ce219fc3838171093e3c041088fd71ec6004c2038425004a4cd434e81ff013a1a2c2e78a3e813b02b4338867f0e0e05c424f801b00c240cc34381c8804b274c4de868113921a7449085cf1135004e338867f0e0e084c0b8849f1fc63c0435181cd0612432c79181e50852182c313831b042a19d4009869f01da27344f789e5013a45c49ab89c88027004c3388493209e084c1088a5b14c2009423c80a1079e38dc1aa40ed881e1a7c34581ff22760a240768659149d085624f86710cfe1c1c33c873120fe0d3434f871d154e07fc4fa4171842a084406a865680c319fc33c86710426085410881e9020643b48d885930e620f9c3838061093e035416940619fc63dac83f80610d7a0bac88240ad864a006c33f86790ce2084c05681032362164c226873106421c2424f85251fc63dac175907e815b0c9405641238aba035c708401b80361ed43db8810815b0c84056816f092d02b618486990636135204ed2f3127500964e992f314d5006e33f867100361c1c192802500360c9408e8117024619fc33c8671042e05c404e913721de1c2417b80ac842f1c44323863b0fdd05c633c8671007700ec262802a8037047408b81230cf219c400d923b0a4617cc2fa803b1fa1006e192801b004b073c0e686b280370c84192849f004a0f9c2c986b307ce045c0918679003610942658647014a05c42a287e50f06128a0b8c0a104e6048c10982170fb20e540b8902d0b2619c41098013042e1f64052827304ee02841ca848f06aa05c480f84b3205d009608e8117024619fc33c802503ca43bc17b8664804b0c9408b81230cfe19e435690cb05ee1acc7c680250fdd1ace05084768d5b0fdc0158593014611da355ca6b0aa6296a26bc67f0cf2192426b8731245d1a8e338867f0e16127c781469f938607fc515469d885a10bc4e14699940e266c05e8a5a81db10bc0ff845b01da2a32345c9bd03fe286a26aca23140e296c14484190e0246ec994402588de006c012854509aa16bc7b246878cfe19e4338868303fe07ec3438d59130a4d644a041c993be07fc0fd8a8d03924d644b1468788160c2421780ed08b51a1620c93290e024b62156cf17055a3d5a340c9df265226f233ec649245d19de84984dc8ceb1ef422590ca8cdf184469d46658be617d4865409b81360f6a331c61125da235a32fc3290ff1196674d89148caf109c16946558506010c13e46538c3205242bf456b8ad6442a31ec7011dd10df60f981f10bda0df20d6c011001e06b2302c3212601180637d8479057d17ee18b82930a51061e1d78186857b002415e42f58c960bd206ec62901b90b0625982c08b4f111c2d3458f861a163a0ccc3bb033117de1d7865e8bb718e47f7410787e6041a1afc7e706bd17560048dfa869310441a445cf855a4522157c417055d0f661ec8f428b770c3488445b9838e448a2d6c41122c9061e22381868233190408c45a9989e341a19ac3fb0669169e18d93448b2b1a6c88f458f883236aa075c3af01d508ce34d823286b700241ad458b878e45aa29fc3c31ba1041e200810683a715740be924b03a6074425080c9005212248a2453389d215744cf4527888a1fa418245259316288c100816f1455147e30d8d95112d09ae213826a89ff0f141ed44d58cf2006c08191e50ac21754251854489a70ca488744cd88e6081a240d11d0e2111de4ac84771269081e1038958869b288c38e8a7084731d7c3ae866682df114c0b7834d08a608e223bc1fb12750d661d58d0c869b175c04d83e7039207ec2c9893a8393072449a42438026009410882e30f6e172c3d592a684730f140b741c9847207244ca87a304860d344d383c70f361e842668990869b1dbc215840f08a608446f5816f132226c41d0832908ee116c44a909310f214441c489b702f61e0c4d58181240625fa11cc1c9132a10ac2078453042208e46f5816f132226c41d0861108ee116c44b8917227611cc190848084730d344db81c9132a103c4d3861704721d643e3891521261f442e489aa8473269c0e4899508a6084411c84cd13220f1c95e85d706b226c2266c3a10ec20f3c81b44cb82de1fba11cc239069a48d21acc59324850d36229834d0fce26c48d89242869b135c2eb92431361090e05088108393072411cc5d71361072610983bb042e134c0ff897e804311cc010849b039205bc103c935040225ca0e4c021078a2c940e487b50cfe19c438490110dfa25020e4c09b07ce126c1098215264a132a010c013003600840e483c5164a1ebc13741c9899a126c0b784ff129e072424d867f0ce2084438489410dfa13541a641c9873e0ee410982070422254c4a0893112e610ac19481ff0c2224ec86d894906160a248a78359112a225c3af875d1112245c0e481cb1c3637dc121821b0471133628f8b250f52) (q (ReplayFast.packedGroup 6 0x18bc23684691a6e0d4440083dd26b5145626085a28a0f1c0428644bf86c23e3225dc08312010ea630d8a8e872717e41a1436181f61492126c4210886093216dc071258e45520b8c981132e19241b0407f888605c48e940618c1a119c2369347027e15f44798650802b01fc00a83a900c21a1c33c83931372188c7b091d3016a04fc33f846708da11ac16d439387521a1c1c9844509761e9c99c44bb8d0e018403f83a90cf20b344d186fb097e1d844c9934f126d01fe03f85c50d0e005455186790c320ea4030846708da11ac1668a890df6141445b8eff118628f40a4857c80ff005403f84bb12f61a1c00a807f097618dc283818114aa10fc0bd86790c3207141d483b31e360fa432b83968a0f19e430c81c5092d12ee31b86790c3207143438657072501fe33c801507520184343807f13ee0b344f086fb097e1d844e5934f127901fe2c38686802b1a1c33c846708da141c31a8015038a186434188bf00fe19c41a8857d0af605ec3b9813f02921d6499189cf0b56272a03fc5d303d20d5400a85070c6a19e430c81c50d0622fc45681d500c21a1c233846d08d212ec33883510afa01fc0bd81810ede04fc34e83cd038100561d482cd0bd6141c31a83a90d0e14544d18623002a16744b245158bd6141c31a86870cf2119c2368659038e196c45988b7118a230c28a8623263e474a28ac68708da11a44c085152645196e030846708d64bda32cc5070c6a018432c45eb8752182c97c450787521a1c33c85c50bd626b433a85070c2a196a283c5c50d0e00544f581c71ec202d41d4806108ce11b423588b11172141c32dc2cd151117ae2f581c5075201842e282cd0cb22a222f5c5c50d321a1a1d4c7ed0d0d018634387ed00c2182c1d440618d0e1fb42a685c50ba6018453c869f1502196c2e285d314f218d431189a10bae17aa34fc5c50ba6018453c854d0d0e0e4c5e1876f0c4626840e283510c6e161c4ed40618a9a0184875459d8d0e19e4233846d08d2474c210813f1e36167232dc65b0c7e18b4343867908ce11b423485d70bd624dc8e98421027e4b542cec57d117e2314341859d038e1dcc4e745eb8d0e07142f58351092e10fc1da92d50ede05ec7e045eb838a0d443b9895480c317ac030469d8d0e19e449b895502920d8c4a846578ede0d42030c6210d3a018431186570d0e154454983930ede0d4431b866e8d3b17142a88a888bd7018431186570d0e17142f586350d3318e42c389ea8bd717ac2eb89368bd719e4236846708d617ac461857b0eb215f409f868702921a641a887730bae25442d589548d3317142eb896e8d1710dc3b9859d10024d6a343c0610bae256a341c46d08d618d444746818c2e15f233cc5cb0cf119fe1668a9286a311b423483508cf3175c4b546758b8a18d431c89ad002a27aa338c635092d19be2c389e085b7185428382db0af91966233846d08d6186c32c4665950a21444b246598df6427a32bc1c5038e17d64ce85871301125e2368469092d168e7c6853d249d149607a80830d1101862eb806112ca1594310824b12f6149449b85cb12d6186403089650c4217144b781c508ce11b4234846b0c6a17ac44683a51186200449689550afa167c2ce8e2325f205240bd876f12961edc95189508a4b018423689650d12088409f842512a2172c13a896a8a47088427f8425147913fe233846d11ae1d848ad435186a249c226bc17b08dd135631c888e899b1234245800f258d132e94a857c80c3018424f44bf88ce11b423586150a0a0b6c2bd449f88ce11ac24f406180c207a415042bf8476219a030c4bf0c7e0afc2e9846708d61bec30d840f1a2a247445c85050a1a154405a89a10c46018225fc5d308ce11ac4ed8551093d0afe27885d303aa0afc25f43a588da11ac26642bf874a174c15f84cb1501133631a92c30fa10afe30e81c50ba611b4235846f0df64c1415f863512be064c53c43a5874a174c2a891b113b50e96233846b0749132e37d82bf88ce11ac2a882be897f119c23589db13c226042a883a4893f103c30d86fb2616345224dc333075a244a24bc351118e167a249d3290e02123e48e88b90a19120e23684690ee6168a23bc46708da11ac30d888f11661bec28644738146049a1edc6fb272d0e9637d82be873b4a3c2f5435188d611b4445434d8ab63eda03bc0771e410d0e10a924101650bde3708225211608cc26482970ece014a175c40b260d0b0e3188633182d0a9e21381e4853b18ec2ad890c84ef1bac779401380260e920e9c01303a5024e009809283bb004c0ee425b80260d42127c013058502fe00980be849b004c1ce401580260052121c0130499085e0098342842b004c14e40c980260322109c013054d0846009825a840f004c12741a1802606820fcc01303f1070e00981c28367004c0d941878026061a0b9c01302e5047e009811e8233004c08c410980260422085c013021503ae00980ea81a7004c06940cd80260332054c0130151075e00993b2810b004c04240838026020a033c01300cd0196009806480b7004c02d40538026014a014c013005107260ef81e107ce05c62f681f481db075c7ae409b8f0634c2010c43b2141004e009809b090603b4010847312b105be2b1812e8137004c04d80ed08e611da076c0130935026e009849b0026436c0768a2308e6081c1ed824309fe) (ReplayFast.packedGroup 6 0x11ac86f8047038e223c1ee88db17461992023c61108ce11ac86f8047268e02d406a80cf0299011e86f861108ce11ac03080b5008e03540a6c0c504260e72030d0df0cde4374313813f0c6211a42c389e700c20ecc1ee854f11860f5c1aa891b093a14046ad400b80162a240f18a3d06862a5c4b7861121e605349b541e380162a24308896f26ae1a540a6c0b508ee2862005c96f24de28f41a185d1152d001603f801512ea00145368015072e2a3c1c4800b029a16749b58a98829b005405a80d5075207c2005c01502be05840f14005802a01fc1b18013153e25d4005800508a6209442889f11532071c31c820521be211c13a8827049a0532247c58713e109d600a846708da11ac54c827509950f76236846b0c2e4a541d9c46708da1a021d4c70114390e4e062808483c3189c30891fb03c202d41f0436380fe004c00a836307260ea454f852714d90ea61d48a67037a25ba1d4c5270c2211b423591b113aa071c319888f11b62454328822f0aa628248448a5c872700541c98a9f07522a3c24f85510b8e29f21d4c01512ea0e5e00a866124de078a1c9c3930aa6127a1c9c1ff0c220e4c8d889e10b7e279c27f80ad13950e4e54489eb097e148c54b436380262a8c2e4897a86a34ca4185916c83cb15c40ce8159236501fe00a89b30c2201fa0b8c713020a14ca03fc015136601fc318846d08d605c44ce81e51302071c21e888d111e24b448f88db0faa24dc3288351131a4cbc4c984151df90d4600a84dd136507960f485f482e300544d981ff1302004c4d691e5126d01fe00989ad137201fc293899c80ff26e48d88981002a07fc4d9401388d201fc0b8899d06a2260400989b924063e340bd83930fd23b2429e8490802701fc1a889810026079474f899686a301fc0b8899d06c600544d9862f0026071c1d489b90d0619c41a883cd122a05ec0c0876f132e10fc1cb83e9002a26cc92a8323045e261a1d4c07f02e2267422281c706c600544d9862f00260e4c0bd8181132e0ecc1a8876f072e0fa43f48f1a872701fc1b18015136618bc24b417180fe00544d981ff00fe26048d8807f002626e40f28981132e06440b8436380fe005430889b283e3119c235848f2275079631a846d08d21a2a0f1c507153101fe0f2801300fe214487981e326d60fa41f380cf018a07c41b18389802a18441d44363816a0054233846d08d60d8c54789f1143a071c31b8701111e22cc2864363816a11b4235862f0926071c0ff888f11660e4a17ac18b032a08520f8cd4f0216070c0f8407f802607941b1807e84eb00541c48a990c2a2a3a03fc07f0c1617742f0861121620bd203fc07f02a6057409f846708da0f742be88bf118a124c0af801504ea141e1a18a4084eb057c0a9815d027e11a4179817b04ea0df6085837c87bb005454c89e702160f747c68a4b153a1dcc292407f802a11b4234807f1532279c542862f0926077c0e4842702f6285c2cf88cb265101fe00a8507151e27c42ce80cf018a145403f8a6c8b3b0054233846d26ae077c52084270ec228742bd9159114d145600a846708d602d406780c501aa070c50e86c30e0228b42868a251945141e317846d08d2124c9ab81df084e141c463859f02f607241a189ca8a0f119c23688c1122e15ec3b08a3726522802249c0b5019e031406a83e1038611ba23bc46708d6124a1f0c46708d60e764df849313c101fe0e1807e86c7004c0f28362871318343078a8486c718dc0e3801508ce11b4235838921624d5c34a860b016a223c1a88497116624543b7817b03020d8c1c981ff143a141c547439388ce11ac504850714b90d8e1b18a492652280a1c4c637038e119c236846b05ea18441c4888f084222fc48a83930afa093409f8a3703be02d423b43939472413433242f5802a2a641268a4083cb004c00a86290cc2437c06b90b10d1245040a981e5072627c417a8a991482071c1264393827e0e7413a41e583ca0f9c08581f1070a063c1c981c287bb2ca40b680f5005109d623689e704ea272a1cec62f0713071c0ff8a63049a28ca1a1c61709fd0bd631480150c6a18dc55489f11f1a13a48a082f502150936233846d08d6185c3b0839c802700544ba89370c2200544ba862f0b2e11b423480130ede34dc1a1897b08d611b4463888b038e24f4228864b07c20f5c1ee88cd10fa245c3b785a302f639c41c4896b114609344a8895b113a47144aa43898f8e1d640bd876f09fe25443c28955002e06b41c4839f04dd0d0e00a897500261dbc2924013802a25d400983430a4a25ea1a1c01512ea11a423680131a6e231c317846708d6222c0e38ec31d4e145449e4013802625ec2d589550b3a05ec1a1459d802a25d4317846d08d2168c2cf81810b3916ae009897b002a25d41a185ab127a07fc4ad842121e916ae0bd920312f5168e236846b118e222c0e3859da40624f21a1c01512ea18bc24b81c7236224f2009c01512ea119c23684690ee62554009896b09fe254421283af068605ec17988c7118215f42bd813f0eb24bf21a1c333002a25d41cb83630892256c0ff893c802700544ba801312b607fc8e2893c857305b4224862703e242740cd85f9042a0d0c25d416d81f60ae2009c01512ea05b44a884150c5e11b4235843f002624f40e3843d111a1a0c496891f11b61f543e487350ca1004e21080128a4b)))) (q (q (ReplayFast.packedGroup 6 0xb4e307860d165d021614484bc80fb0f6c55840418bd207fc02088d315a22b1c207807d0a4a2b6203ec40f085a19043c1830f1a2a119448e89210e2621ac403803d1c061f9422d83f107ce0fcc1cf91af00fa2b1406a8321218901f62c7821900f901062f481a50d3a010457a8aef0c1e040c2c9846f03ca002c1f3819d03462bb457b821507420136194892280831a742f481a52362040c2c9846f03ca002c1f383f3033a068c10a8c5103be02140268041024a0c2434f8631081e13cc8d686f50dfa0b4c571417582ea449a34fcb17161645c459d469d8bd2080455d8ab123622b0c34cc6310d17103c8d646798e2605aa202c40b08090d4620783508bd319e446985e916351a1e1678e590bf117a656686330c1e16fc58e86fb18aa2b7c21380d503be04fc32888dd116a23042e38b1908f217a42be468388320c34232468180ce431233cd1b1164618c45788b1b0cf20794580867f882a46b233ccb1b15e246c45918631156e19de20d91ac8c8b1c4c27085468017189c322800b019e0e120f2c64503ca19dc06780c5021602140f946778c8a07940b4837d010a042c0c644bd882e071419484bc8ceb46c46bb467181fe4db20b4c42502d2077a0c6d09d07e606341c2466f8efa1da4029466d8f6e1ed413e425ba352096a333c6eb0d8a1cc21adc3c905050b2e1ad82ca8ccb190c701465b893a3f4210bc059042d19668d48e5c80d701d403582828caf3ff430c90630e7641aa30cc7370e824192167d031059d17e61128d63218917d696891368bc30b4435382ca819747d439885830bc102ce01480cb016516a624586a90b5116963be86f3049d14de29b85a48bd7074476745e1852e0b42070c0e103cd177637d913a81c3073431480e109d20aa22c1c7050e06014a1b6c7ab0f6e0db21aec7950f420db2189c00906b907662c182c103b240e20cbcb1707422c2a0c6c5f1016502461e18313044a02449b940db832e0632065c0cb01b516ae66d88d71949168e306860f181516763b08c0a8b030d542aa91268ae3153c893418d831a00a22b4c7592579156616582cf0d36403a292d1a509b9148e2a986628a2b19dc48a450d89ba141e2a9850282eb449426e40198032003c0ba40db81b600a210ec21b043a121227fc44726851356336890689971c74144823b12290e5e2188396897f109c8c3449f97d21d846094497a176124e8dc88f4891f137486988d6890b0f74234448385021ea41b7448182ba036c9a341398272445223bc617227511b63df9118847312043a94005800a08e2006c005001911ae00287f088d300144674467800a22821f0c0050ccd0f7600287fa87af00143fa43d58b0a442a1d9c6170ec21f2a1d4c4191a590e963fb8fc6873b245c89d914d0bc20d221cbc42d19310e4e21d9190867711143f49332857b432416581ed06760af21c4c63126a90d8e85d90b305d50d0e05e8ca2863f0c3c8b68d1484eb1fa497d424d8782117a11ec43f0762117a109c7ed059907263f381ae83270c54800416b881e0c3c2324161842a45fa00ac1c900a500160028015040211b4235816102d6064c4ad8a730c6233cc463846f02062ca48f2817b14ce120c522419382c2161c0b5c005002a08040fe8613038a11b423589d513ee24f41e6863119e62234493891f0f62271441790bb137d05860028015040207f48d889d5047a24f20a6c649020602be2ae922e802b00544ba80050c3e00540b0800503262aa40e2846d08d62234496814d002a02bc4f88193155200140e2844d07aa2a7c16e8212815f0054057816a82c300540c98aa90c7218d44f891e5153d02be002861f002a064c5548975049a20944f88639000a0714236846b015e223448a892d079a1ec485d8160849b00544ba8193155200140e2846d08d62a7c31a824d015e223448a892d0f6242ec1d28a2d143a0c7c528424d8c3e0012109c3a514a102be00a8193155202bc24741f186364da20f1c4e91a41078605e932c839315bc3ab4193a36200544f8807f02d729b40fd800482c328744178a2c82b7127427485591c9d037631480dc829b1ec451640dd8ac6073427486410186037430480f901fe15c401440af838e11b423584d480ff1fa45fb40618ab21212023d1590b01004e050855f0b65002e32285690c4e07340f9909d070a02141fb80ae800b004c03f8363000a002c0238061029a4ba44a1414d808e1a2403089650c2218c4233846d08d211ac994870118aa245448e854d0a9e223c45c895f038e143424e814d016a3a3408184d9024d018634486110c6211b42358061029a071c0ff888f122a056c203842708421f24504870114b9056e030814d0c2211ac2368631038e222c4938cf10e26223c46d8651122a1a2484381df0be203540ad822f1425056e2a693290a9e394c506414d8d1218440a681df016a03541f0414d8d1210940f089cb0686279a030c19307aa2c9c0e483f107ce03ec843920b0429011e318813f008e05ac027815b029a0d0c1ee81c702c2057c0a98061139505864a8893d03ca191408581f3213a068c04283f3042a31420adc62702b605840f8416b827e078c0a686270b82056c0b581f192b607fc49e8645021607cc1c9838483c7119c23483dd038e3a342d785c908de24f20a6ca6312d607fc0ae815313ce01860858b26808f04fc308863108da) (ReplayFast.packedGroup 6 0x1bec30d840f02d646b40a185510c6a0d542e18ad483c319ac37d81e115be2c8c20c83d1156e02f499682a190d6247485d41e18df6186c20785dd123a21ac1a381e103f62b0c3f38561054241c21a3c6fb033b188c2b085d30496172c1aa819d0aa215e482280b50749078656281e11559097e1a4889684af0c3c1868ade833708941de8e330c0e374c95e417983563e4a046c0ff011900160bc80051666066c0948ac10b0e4c740828ad71682143c389825f19e1066e57d8179000a0c8c599858715ae066c5a086390df6186c8d687b1082a106c4938b091582245c06a87c30eb20f042fc419b82f24b8c002cae91666001456080bd082e18740e282571682066c0bc831d08821bfc2c3810515ae10f468a8143122a247448f871310d6201418181db050e0fac44482b7101e0d1c8ae400582f2114c0ea8205109a066c0d0831d0882117c12b8b4116662ba437f89710b0e2b5c335861b0832050c25d83c10f5a1c6438a8b09000a403212bc19b181205e20cdcae915f62ccc37f817900fe2d0438e861b0832050c1ae4179833605e48768d7682f3066c12b817883372c8457d81791666066c5a0871d06e62b0420691ad02d618d42a88b3d0b8e2caa1b9c71d114a182c37d840f235a05ac0a186350a9a154456b8b3d1656040c32d419b95f619d4590840f061e2ccc0cd8921100e453c48a886f085a05e40e6842701aa22942f6846d08961e141b987e507c6071c38982f11b4a2b5a236c39f02f22c8458a83a106422c242fc82250ed20b3a1b9c39f081e10b4187844b0f0a1f9438983d911220a1c391872908da014c19085e082f32c845998ae90dfe0c440bc83730cd61c3e3f7870b863640421b9c17916422ba41888b330dfe0cf49b2876306e61e143358d6706363e420bccb2115d2102c1888b3315f60a24385909302f22d0438e912904762b5c8e28b1482f305e48d88ad68e1724540cd417995f62c84574840b166607a40e38d7702f21c245a0417995d22bec1448b21085a102c1888b330dfe066c335868506a224544448219073e0d041938b09084a0dac3b4876703662c541bd81510f2a05e406641b38f0a06ca384c63923591c16577877315f11be655a8773157d1b9e3b083528a530c6c29446df8ac2040c09544bb861a04a457d445187964a221aec58715ad09a61ae87d104d22c521aecb3d20f22be2134d07915dd097e86983da8337099c59040b1835a44ba032c4250f7a11443258065240639c47c68017035a09a412f8207016212441ae8d3082d3480c0b68f8d033608540b4810a8573184489d41a1884247b2069c16d057203d406984bb01060fa40678215034232ca36cc3111779019621380d500c90ffe19083fe8dab154c90346c18aa64bb22f9c55308fb4bb48264065a4063e340d6806503bd0a9e2f6815902160c84360405981aa109c73682a703be05b42f9815900b234721d3c3a70a2104d609a847c8da7398446d46c9864a08f22f4c4210bd11b060f9814f02491af68768b708d5b03fc360404184c21ab458d804103fe009c568424381d6100c12146ad8d5a04a402046ad84c2010401386ac88ff43841174261808243b435e826108fe2b6456686310d8b183c35cc55325da177223fc52704c211fc562855315b218c462a447fa1720102130c04126ca07fc319804104c2234c23f825718aa2b7a12bc31701aa109c35a86b921921bac082830104ae04922dbc55f184909860208129063a110432686a3217209841178915212633c4389810506060fac2db46c1811e04b235ed36500811ae621380d5062e43243838427052603542f046b5852609aa1fec3fd06a90af60828447039a109c14980d5062e0af412946b187720c6c12280a51f0d15a646e891707b5090e1d782428083010429385688d5b2b440fe8aba8ce31bfc2a986b310da4cb22b4c5690d5a19c457a46ad8ad22cd2338c0410b0e15a456881fd1576010426e8927122e08bc57191fb165e235c3388b048ad315a457e80410b0e15a42a986310d5a315456d46ad8ad2010456381fd1562154c31891fb15ee19c43318aec8ad301042c386ad0aa62b64319856918aa2baa2b4c6ad0aa62b6431980410ad247ec59d86710cc62c2a338c0d5268e22942f883231cda0f04358815908be082c1f991530ce200a2359c60f1176224c5f746ad8c62183c28645698082161c32686a30c6210ec3558aad0aa61bec894871d071246b44c48927061210541308917156608948a583bd0ad2423a355c6310ced1aa638e830d07111a9e55981fd15911a8e56181fd15b11a762a786508d0f18c428187ce8c33383c1ff45e9864642d22b5c3252169121620d8484834f01e40d3408d811a04b2242c415168d0ffe11280670d0d068e192908e833b2cb423c8b3a808301041ff84850a9a07fc1008af515a22aec8e2810303ca11bc588800b160a06740d18b2f22e20854184812a898b155460040b380b202ca0b0c01102c10bde1e282f687ff13c42f4425ba3ea096a1b2c7430c310c4e1b2831286af108c1ab401b861a006a1acc7bf0ad50b6e26282da8677107419d4315888e0d6205fc447017d0b2e417829308820c541ff841f05950b9e20582e68487108c121402181ca0082306c42d086210bc5ef45e98aa60102242c04108ff154c58d42ab8dea0aaa23ec47f08fa121225ed3291879)) (q (ReplayFast.packedGroup 6 0x2f2a134c30f081e186c89d8921100e453c48e886b265a163c05e80bb0406211c4249101101a088c2da868f18d2154404380a11ea61ea47a742098c3644ec48e88b903f608245b48c390bfa4d5c62e80b506be0f42104c30f0c3607ec0e3840f22762484403914f123a21ac48a826910de0a24996858f111202d405d80b7041210341bd832f06620ddc0a882ef05da1e743ca871b01d211ac1ee884f08d216d43479076881b327c9ab8b9287fb02d49ab431f861e350c204861b22762474490886b100e453c1d08c41265a163c8d885cf038e2fd2012d017000a36246a9831f03aa187401681fb017a2f740128ca2863f354c335878502a20dd4002831f0c3644ec48a891d10d6119c206842d06a20e8c440887f1106440490e884907fa071c101440d96f61034637446796d230e4206c15f084a0ccc1b643fd881e0a24651858f111202ec11187510cba1dda1f1c2eb08b60f5e1878c2c877b4d5c17a85f6863f00140508d890f0a112c204831f17ba2f2c216830f0512186c89d83510b761a14101891510e20d0410d88490c8e222440687e51a6a14ec70e431f881200143c2844b063e0ef46168311021a186c84c85510bb2322a1dec0050f0a0544225810d061e10241dd83bd0c3642642a883d18bb2314a1dec30f085e071c2048289077a21c447d91b505de0f643a5874901d24cdc2a8868f121d0ef620490e30ff20d04395431f885e0c7c616851f05d50c7e204831e874b03f407b807b80f600a2048c317052602421c2c55f0d590dce050831b02490d7e2a88dbe84a30f5c128435d81ca03e407f81ef069f376c1a5c15502c600a21a4c55f08e502460488680868f0a548a942e78a7e00a2148c32107861322134c4e30e2e1bdc14886e8841f312c05e8b9e841b08341078888806f105420d8ab2800b00dc9988004847f140427a8b8280e711bc081807321de44747e8419d8e0201f499440f39cca4ca203ecd19123900de002819d006e01f458d8caf1576071483c8af50c7e46c423781030ac247142e28b3502f6172c5888b310e3a2cbc3b987d70c3e18d42b38927069e222c24a84e10a8501f603e8005033a00dc8d88b23195e2adc83c8af10b8a2c7c075c41b0c6a46b203ec19d000a00dc8d880eb000a41e457e8caf238a171403e90d304d103ae65780370ac247142e580eb0b8a164c1f383f1238a11bc18780f3047e2afc59b840d22e20c7c1cf81ad160e44bc98c423f82f618d48d683d308ae1d92079c30f15861a7c20683db1242201c8a7839f06420894046861881d72c5c55a871d081a46b40b586350aa22c4c2e18b0e806f32bc01b8b1b159a2adc30d86fb083603ac591863902864e5c8d68713123e2bc44028317020a1584095812d04a603cc2a28301016a034406383f100e21b5c26781db00524c0c09f813c81d700dc58d86fb0fce172c58e835f161a2b3458d856125f217142e98b1f03560d540c0855108f23e8c28d8f96806f32bc1a4840f195e186c37d8d15122a247c8498805069615842e58347155a2b64569837305ce0c5c0828037025602d48408ac901d608fc3e8835c86e7103c68a89152126388c1aec5c515a90d1e0fd8ac3068e44a4173434b995e1f9c2b0931d0ba60b9c1aa830f0aa20c84801434995a207ec55d42e7958e07ec558423f959607ec55a41c98fce12420cec005033a41e40e48b1b15be2bc420c825723622c8c8d692f50c6a154458f85c316310726002819d20f207a4207823f15c62bd418886fd051246c459a871d03922c4411d8867112a2454651858f080a42ec3e28035040616d48808846847f00140ce840f20f246c411f8aeb15b61c7412b84650aa2174c570423f881e34544908807123e201448e886b122a1bec30d9079062208fc8e2859318f60fc41f382eb073e0b9c5588aef017a076c1d082b3027e363457642e786220a2465180bd156a13b4561423f881e345448e886b122a424c37d862320f218fc8e281030b8a0e1405a932d04d22bf20e4d07915ea06942248b31109618d4010419d800a067458d8ae315a2103c37e81fb1576188c11f8af5038e18ec2b081c9020a172c2e28b35165e2cc431c86170ace050c3229304847f1bf42b085cb04962cbc59a861703c31c740a1419d800a078437d823f15be2bc40ce8ab7017a1064566861b0c7615840e481050b962c8c58e814326521c4c48e85471172174c27083fc833b07845788adf0df619ac20c9329123a22e4566861b0c7615840ce81050ba6172c0a18355163a1c4c2a884790a8e1384282423f8df600140f0861b081e177448e891f10d6201411f8349158a2b1c5568311017a076c17382b3027e0e7c10c834b0ac20414564836f0ece1da40b990ef0f564be21a4c61b0df607ec5588347838e103c31d8561039204142e58ac3157a18e40a187130a8e17142708349157d08fe37d800503c219ac0ea823f068e2b1c1018105108a15842e9881f06aa03c42a88f66868f186c20786fb038e18e40a18713068e2b6c082863b0ac2151c2e585c509c22b9457383498ace4c121a3c4310c361774490880705d60c4420781430e2a1c6448a9093102a24744018561266a174c2e285cb0f560d542a88fff0e9a41b436e831b0e9e251c3828af708ce0dd43b08881074508fe20786fb0cd606720f0c1e10c361bec38e834715be08fc56643478e3a) (q (ReplayFast.packedGroup 6 0x1bec2ee8915123a424c45c810507fe0e94248837317ea301c05a87d106be30642e08c1481e319ac6a9870b0622450a043c0a106a5013603d80250f9a1fbc002808701420c8437d828f0f9a0c3c026820b202102ce06a810b06fa063c059408780f600943e687ef000a19ac6a980a11eae021c20781990c36177448a90931d3e11ac3e8846701e20afc23440f1a3ca3182043cd530cd610c40ea8203108a212440f880d010e1544838840f0c361774490880707c6116480892f5023603c47b5407b804a001403d8269099202461e180908993146c1d285c90991146e21384bf01aa077c1b98153021109a63e687ef0cd6354c1ee407b804a001431c826900f607ec28d4457864204941a3837981fe00a2134c6390f9a1fbc3358d5306f20f3c81984570c3617748d6891d227a22e413443798c7207ec28d80a1038e10c41db903306f2115c80881550a3e17248d68c970a76044c17a924d1ed514ee616861b1ec64dac2e78c951fae159c414930509ee413a28fd1ad18dd05569ab815f05ea0702048c09102aa0d5a28dc68b16f5143e2af812c8a0b18e421d81810ee61f5c43d892b07be4b5a280c63523ca33a20d8c54d0aa203940d88cd689eb157c0d844ed8b2611bc1f98189031e070c033915288d731e4711846a868710c4851419983320d0a264c1fb17262e245db84bb86520e848874491820a157c668446d85661d3410c9272868737fc5ee8bcb16aa2fd415fc30f0e3a0afa0ccd1c51bfe10c45ee8bcb16aa0c3c38e86ff051202f41a1886910ce18d44378c1905de08dc0cc42bf85120afc1a1446ba3ca3332234d1e5192d0d0e37f834288cf47945db4353864208a2147cbdd045311bc0818189031e019c0924141a4a20242026c71d061e4052012c005004a33b41a9804d263a191c19080a1079e08a40a0816b261e27f4383838f0dc211a20a0c005004a0d4c19080a119da4c748d88bfd009a33046418cab08d641340a081478b9233a20a0c4150df6186c5348467016a03545cf83290872071c48a891f107e22244028d99051e076c07482d90282051c1288f2a84531b8c114828488d7191c98e91b117fa01341e780a1064233042ca87070ce617246748467059209ec1c78469a1ee03fc13b4467882a04940728d990ba2210467289170ec23aba026c44b0c8e1bec3c2833123f211cc05a8b9f07b6247445c85d919ae1744026412182260484877435399da0d4c206c209035d0d4e6418353198210cc62582890832186c37f87c9122a2474435932d016a083c8d8935717fa42f465543539896320c144830d0832186c37f844b1b122ff40e384390c8e1e141dd83310e261f2448a886f042f0f64444404d86be3392012c005004a1bec026416b878e0c840508216809b01340b58353183a0ffe36181010312063c033837286a7103c68a891b10ea0e94667835303f62eea1a9c317081e47ec34a86b51a0632e410c876107420d4a1d2c317048a0be42fd83b7074905ae207861b193610b41879311073e01ec5dd81fb183a47142c9846f199e0f9c0c4818f07420ffc65c407b884e028425f80d503be0d1c0a9802901fe0c84092406ba3f20cc2026d31d01420c84026807b079e01ac5ee842d061e103c30d8647262205ac1988bf50742085c5f5416b8e2605ac2a885d9180d01ee1e7806b17ba103c30d8d15123a200c1878647079e01ac2078bdd085a0284190931100f60cc45fa859507421c1c5f586730dda4c3c87b838f08d50cc622590f880f70284190840c80d70c847c692031b1223fc07d80f5031201ea026c46700d60c3c30d833108da31e48fd84270d2a035464a913d009a31ba035c1e901420c840fd83cf1fce115c68a891d100612440358b9307422e2410bc2f713f901ae0508321114a109c25f80d50bda0b4409281df08d20fcc0a986c700d6085a248c44b0f0a11cc5bd86470fca1c4c0b5855122e511ce45280d50bda47e43f244678642103c68a891b10ea119c18783cf06621654383829708da31e420791fb0d2a09ac64a913d18de0864373433181420c842258785066211b60fd8b7a88cf103c68a891d1006186c21780a106424c441cf84670b2a1c1c33986eb0dda11a4164827b21ee0e3c323846b81fe152a234c125025e15343a686db050601ac87b4467881e345448e880301420c8422587850c8e1f94206c71323f21d2416492728663229406a85ed024a04bc29a87e4804b00143358d53004a1fbc6318f0106224044198831b19350cc62078d15123a21ac48a842d05120d44996858f111202d405e834117764d5c65c4025804a0cc40d743dd86360f3c1e8d01106f3116481943318412009218fc08b005108263cf8762804b354c3358005004a082418f861b227624741e788b9206644f413491b117b90c7e10480251a8600143358d53081e186c89d831f123a24841e7886b20660f44198932d017a0de21e8c3cf2066028418790111a8607a40fd8379005a30e40af90b126ae191c26185d9038217c498181130242150a1bccf0105124cb444880b5081a0de41bd83771f5605448cc8fe2841300946a180051aa60824616840b0c3644ec48e89211172201c1f1839f227a02841348bdd1f1a480c47f80f503861ed484d426983d207ec5bd85fd26ae176464a80b506be0d52104c0251a8600143358d53063e08241348331a362) (ReplayFast.packedGroup 6 0x3ec100859323ca3a7c23783f107ce05ec17783410b160bfa1a0c4dd124e24a448b880126521a5c3b98b8e85ff2ea40798b9085df46b45d542c784760ac68f281030c9211bc0c4818f058d08ee100823b15d62b0c0f280ad167e1b5459a423b840208ec55781e511462b9c57291c508de0abc56e423b84760bfc45191c508de05ec38e804105120c2c205842d09fa249c494892b125e245c4008873100e4ca4177914f16222cc41588b2e85ff01041008abb265224548498511238a1be211dc2890616102c100809d020619242ae922f238a1c4c55a823b122a08ba07dd0b126ae033c06280fa858f157438880c9245e0d2488e42b186fe1a5a157c17b05431dcc3e8827391921a5a101cb1516821dcc59e4199882210e410541078c7206043b9926281db041c17f407381da3dba010c325064206640818073195606646258021082a0c247c68ced013a43b48e28b9f1906330426590ba83330c840cc41e3a3b60d642c14199863601cc62586fd17fa071c655830919060a2421c828f124e06648948cec83330084039830917fa320c21c8c4b1956071c274855d0332039420a82030f7a09cc5cf81cd0c521a2432381e302460374304866102a613542b9428f882a446a139c2890dfa105430f90bb0182245443888890c8e46d41948713066233020ccc02100e632ac20a8c4b1906080c5fe8309038e10e410586fd024e066413987ef1af233b2101c6fd016a035c99682a1173d06663de8021024e02846bb81cd0c52078c344415d89d2189488b91a7226d046e22587850776062c7f040c1882a245c1cd4073804203040ae811b062e03641018b090aba040c0cc834923ca01ca10dd2a122aa049a101d1b102b9046e0ae90ed018230e40ae8021013a31bc2078b892176245458491b11972471408d415d804203045f581fb1712035c110868916120fac0a9815d0142072e2ae915306f2049a060c321018243b406080210612072c1d0821b013a080a10dd1c51881080e22a83a10812080c10581c5238a2e4a101d1c52279072e04e81cb185a10b42d88ae90ba231720e5c409039610b48a782b1112d072e5bd83630862350c57d8d8919350306010830906420c6c14782210d120fa41f3813f058e0e840608c4115d219849bb8c5d054a3182060c0210d1204fc11083e707d2075418d8d7b081213c418486fd055e235c48e886b0682082c2c78ca3038e072c10d8203103603021a0d13d15f64ddc1528c96855f35ec20482af0416071c60a866115ad082e14486fd04150b1e1478d7b081216c422d8897055e0b1c158c6fd05120e72157c34519290a3e6bd840922f200b414786fd055e07ec5bd828904170ac41a085cf04150abe8bc8bdd16aa0a2430f82af0b9e0ac2147cd7b0812116c44b86fd06c60a3c1ce43458cc22bea163c2c718b90b7631480dc80170d8400542b1a66e0d1477282b0858f19845744021864a008215fc39d112d026603a8544811f0264047802884230c843354137826e45da0f9c1950316019a0e1c30f05dd0596050812e827b028c0b2410b8646495207dc1c30bde17b40fa81f307e203ec085821102790aa604a81c2801b139c00641578672055c65942958bd60322147c28916f505ce082864102e50296052850e84d30d3c2ed425399be08a620b921684170c349a042098aba04bc04680c883c7191c274855d0552148430481e3027105ce27485330c1215bc0b94155820619242ae81548333040c2ae864908e20556917825b0e21051e24485208267028c2b181268237424c18884fb08d50436668851906e503d631c8fd2815f191c08280ae81bb190406b81cd09d2157406e82a8815f1cbc05740f18aa20b1a077c90b052a0d2a02bc4ed012a08a2012c0f501420d2c0e04021800a009402b8c0f010e015c6078cdf18b219ac6a9831100420cf4387402199be31641888d530cd6015c6078c91051246c468087ef0e3a41fc01091f51992479467e8de70265015e0f4805701de3404078810d199207a408d8c910a3600ba086c1e901e204341d28c90821b07a48948927005e245c87988d719f103be02b80ef196a1a5408640ef80ae03bc664811b263a324208dccdf03d20c3c8b88cf921e600ba078ccb50d2a00ba077c1e9005e112c3c2847280af337c62c866b1aa60c4402b8d010fde40440788cc901de0c6c64840f199be31641889011021a0c6c62c8cdf192216e405083b702aa32d202bccdf18b2354c3358057199203bc0788c90821b07a401740f184120f72077ccdf062210bc0f48289005e01ec65a90b126ae182c05a8493227501ee20783a1073a3c9a02bcd250896337c62c8d5303d2324401783bb0f0a0ef465a810d05120c4421781c7081e0e74438889707b20f8c90085cf266d00868558b290c5a0082026c0b5069100960028025009a01ec68a89152126015c5fe8501235a320c6db82dd19d21f446604057804a0134002807b1a2a245484986fb0c3618e40a191ad0e26320c082805704a6111c66087d1028d015e02680250c72001403d91ad0f9a1bec30d81431a2a245484988150e2a1c64389891d11721fbc3358c83020a3dac53480a1063612441b98cd11eae0c0466b80b50a9a015c122850b0a123304272847b0ee203bc41183e080f7105420d841919562e7c34a8c4a809b00943e687ef000a01ec02680f10c36))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c0b48b2281c72b540fe8abe8197006c0b6810b0092032c0fe80e30646056c34a90cd088a2ee426e8927122e18440cd426181b24b4a0adc323083a2afc86f80d503be0fe41e08db1044a0b3a071c0cb03fa056c1308b670c220cec0714261877e41bc0d183f1042b1eac481415b88722b9c55f90df16621aa419d8b3e81c70bbc5dc40db82ba151a065c0db181a2b540658bc906461a548668b53088a1aac60d40cb8196038c5a940db95aa0bfc5e490df16a642ec48a909309ba0cec60d401b803613c42e48260819f0a24061d32908321c04193401b82da042c1b0801b03fa149c1be80c3175e44a449389170c2208bc0cd8b6281870efc06140cb87fa0d62062c12d0256022c06440c3a4a2057c9ab80c5019e085406d808b0381006e1b0816d0216012402090df03fa006c55e806507ea068a00dc04121be07f42938ac3225224b445d8843125621cc319841d0b0201042ae864121be07f456180c302b6127407280f90036176c011817b06460364065812f0d9a3a24047436182da042c024836106fa149c60884dd124e245c308822f03362f121bed251064a0d120bac55516ae2d443188174812b025418f436182da042c02480410c22149c86f8ad909ba249c48b822f0336008a1acc289061a124c1174327922a2474444886b064e363415b43538c52048c06b85f4868b0284104416d82da042c024834506a60d641a7c1ff069d0d6631981ff19ba2c7c2a9869518aa31221a9cbfb181a183c56a86fb0bba080448e8b5310d61a549ab8d7517910d160b68049068a07fc056834f83fa2e721a2cbfb015a0d061008b52866b2ab485d8ac482db01240b642ef8dfa10640f0416d82da19342e48230858f19042ae934c83230c3c1868bc08217043c0248bcf03fe319c0c881fd16da21441638c6d21be31ac94384210c66154c0de8c710ca2236c84987d118ca042c9b38c1e858f17240c8410f83220124163841d06760bbc0fe810f0d2a42141918b7d16de43341f8858b16ee17245bc82738fa21dcc0c0827285ff0c8c86683f301b243120b7c0a302dd043e17781fd0c66043c5ac82f5856a45ca087c2c706760bbc3198611078e49bc2e482b90bb20d5417a810f0c22155415a86510da63082087cc930aa6043a17ac2b518550bbe163833b078e2f7c1778695210a0c8c5a28bd10b922f6c3e88927122e4e5c1ed86f5264e2f5a177c2c706762f7c3188bbd056a17645ea42c7858e18cc0ff81fd16e21a549378c2326ce31f2163cbd304022d1434a926f0b922ef45eb86d517b50ae60af935705ea1a4215ac611045e155497642af82f61a420c8c19115d9037606e81e683230abc0248ac70c660ad40208af515f2183c2a981fd06762ac457e8c550ca22b6c46d85e92126064215acac703fa437c55842af80922b1c0ff8af085531bd48ed4231815a35da026c31116b10126026804904620aa42c382ae821f18bc0878c2e855f172401280fb16e231cc64086132362321431782af0a061f42157c553056231f2155c6c107b508c6026804904610aa62c38c668463161c5784049a362161c024804d195a1374318892d117608c41548c3101662e0430982ab17463292155c2b104610aa621d86a905623292118c049009a2c0204dc7130135062613e8655231901268d8804882fb0f1424140598c560cd2024c04d00b2161c07d83c700922e8411882b102fa3384071c417017a19c2024c5c9190e0f1c07d81cf0c9a174408186490b2611bc11882b107e20f9c1fb818905561534154804901c613bc2a391f50ae63612155d29b02cd063e46d88dd2126245c3e884bd19750166026818f0b0e2adc0568b1b03ca2c7c591805905562b7a0b4cadf0876095c0b44059914602b494d8b1b03ca2c7c02c8b0d0e3a154c3b9868685574ca448a91c52126086a0c7c04d031e07e42c386ab1635086e3e88b0c831f01340fc843b0b0e184c20d86310aba063c38987d5124e245c3e486f50c92040c38886cf039e46a485d8adf01b2078c10d41f98b0e2c8a0bec587189901960be85bd005501360268065055608040fc42ab80ca013457642a78e2605320fcc18d16d9063e081867c80cb46c4032804d054e08040c78699031a2e2a0c7cb85031b040c324859308de0f9c0c4818f042a05840c681f881674ba445284bf02a617c405942a98b260fcc23785b322a60aa2153c2b100cb46c4026806516161a6458241698c621c7437f935280cb0804026809d15650136026816902da019407d80250ba246c41008b7916de2ddc5be87730fa224a440084d70d2d01960b68201054e019455842a795ea2be457e860f0c5e154c32888db212614448e2870483231f44577416d8b9201020b4c2b1015a01341008ab0804b2ca41d6819102da0092026d1b1009901960b4806482c70804561404d809a058c10082a71586184420781e5015a2cfc59a85530c5e4bb468a42a784020134318840f05560104157805925d2035473682a711490abe8d68aba8557036426e8927122e0aac15c42318846164c27683f125dd058e211859309da0fc40b18231270508ee06c81030aba0c84095404d840208ec07d840f055e2dac18582890b922ee431782b1175e4ca43808c55123a153c4358103174e013415a42af847603ec10082c70b9217445b38b651d3e11bc1578b5c858f08ec20782c70c62) (ReplayFast.packedGroup 6 0x52c0a2888d107e231444481ef05e60a2c146806300190bfe0ff85c905fe02145e4862f05fe021412a8bc50c1e0d7a17fc5c90ba207fc12a80850b460efc1b0864f05fd0d86061808504aa0efc1b083b71242201c48e8803010a49640618be908160c443a583d30e260df45f943bf8daa0efa1e9c42b23b90efe3178255010a030c5f38c0b077b198c2ec84c4876f4ca428b859d17cd0d862e881ff010a4b3c12a847f010a168c04283610ca109560498254863f2f6446b810a839713ac18f8126812708841f5868902a6450406b86610aba454c0e5809306a50e962ae80c882af062c0ab43938c8e154c33c833083e302840f8437d88961e1490f419183221b6212ac64d010a00b42e485d904aa0c9c1aa43618aaa45ca1a7c36117c607f45c04255869e09521b0c1ff04022d1a042c5d101090a8620482a0810b06348d8808506fa08041b0858723ca338a1b0c37d040202141c98587038a030c65390ed238a31fc65e83611c950e4e2c38ce686fb02145da91e517620df42c38b9a86fb030c5c38b65082243b48e28b7717220d0e18582a187420d0a042c2b11c8e0df4100858701860a841c990ed0b2647948e2842919ba31246408085197d0e4e0248db719510a860e2862f0ace0e4c09a8149238a11bc0bd82a1197630f48468833106e20d444788c311ba177c328439381863384626934b19590df62c391c521da0ac4723837d0b2647942148bb917562d9c3548b7886fb04d4317846f02f60e941be889511b619441508b5d0aa60e4a1d2c62f175e2dac5ca8ba116fa0e84202889911762e8a1c9c41116ea2e645c7830b0742453a1bed09309ba1f445b74361988e0e4c65e404d861e0132061c61101850bd610083610a222b0a061c2f506fa010406183a5158a2b5436a8ad0874b0bd41cdc33f21da023a1bec33f05ea023c087864d21da08c21b0c2010df22b0a17ac33f026a030c17a935724de043c2ec85c906aa0d841be832718190df605a854f26521c04359891e86c348941afcbc10d722f1217fcbfb0d72303217ac10f067e0bfc065862f0c9a0bd4016434184820d5217fc49106aa0bfc326810f005a030c9b2832704a90cd65f6820116910c9e31782b485ff030c08785c90bb20954014835505f20bfc49688bb0aaa194217fcbff0402491a17cc631159e08045ab425586822fea10dc1050249063e46d88dd2126245c3e882fe821f0cfc0878319011d05de10d8eb2821f0cfc09a833b067e4cbc065810f0186028419281770c5e08bc1ac891f016a22ec9bc812e82ef18bc5e6824122e504d68768048818718cc0fe81ff018604d456f8ab7015a4d9c58d4135818607fc31981e902ee02b44518135188e336c99485d9123e0d5445d869c826b07a431982f502ee4d5c05a80c3015a07fc19f8a05188a0ae42e48c3d189206042b38633038e154c37d86510d6647bc46d88dd123e1394271883f118a22d468a914b1b321a5c2cf835f0a120f4c3ad85390eea018c09a4177818607a4326802d026718cc17a40c38676030a067c63303d20ad4117835906aa245405a883f066a0d22061c1ff067e04cc0bb80ad1146030c0478b23163a01048fe8b1f122a09cc4628b0d075e0952061c177114604cc05681ff01860ae42e480cf188e336c65e80f319c5033e0bb81330186172415c80ad03fe033c31982f9031e09cc328855319750be69b38cdc819f30f41398c4881874d5c05a83c702be228c056842503fe18cc0e38c4d19c2339c15c85c92652330c6758915123e10d40c08567107e231445d80cf018607bc17985a10ae20a2c35f91d082ef04cc0ff81fd03d20cfc326802d174205dc177810e82ef04cc0f4864d1aee00b431982b509220d52099c33f083a0f0417c8133114618cc0f4833f02be49bc9a3932f0bb2043c1aa8241016a05dc1ac8c5e82ef02d41ac832718b615c40bb835e8267107419f83c102660be6407808e826707f419f932f0ba2043c0998b6505de2ed2099c33f265e043c065841d0ad607f417c8133045e14545ca413383fa18cc0f48273056a0d54117835926ce245405a8baf107e04cc19ac0e51b310be65b5827316b90a660e8856d059d00a618d83c30666091417c89dd22f600a407b82990a510c9e37d8c5a85730eb415c43158dc6344212ac333062a09543f9422b84562b647328aca84ab05ec12a42ff96224ca456e422b95a24ca4562406189d2018210dc00906d5081e309860f157507b610d8b2282b308ac715404380864ae2080c12d0a320492034c101089a073c18b8293084601a406c8d3f03d9023e065810b0092023c0ac81fd0676081c5618e23124e245c308822f03362aba103c08f0c220cec31782071746236c8498e2311ba245c86f86110676066c0a34207a1be184420e862f166a388c493892d122e22ec117865115c6155419180d506aa0d1c1c2820703bd056619d8ad91c46249c49689171176056455682ff07b62b4217fcaad07820cd49cb832301b21bd494441598c5e437c3088ba315a1023e317864d11a608c4451861105fe07fc58d8b1d0ace07fc4518b1d084a154c9b3865115be237406a88c103be04fc0ac857d068e11e41038c2501fe157c047812685ff193411886110c5e2b3435c8ad0828f18bc59a936715d5032631284e901fe03e4064814700510b3e3de86470a9105a6372828482b7)) (q (ReplayFast.packedGroup 6 0x154c26240cb803e0f0c1a58356810f17442d4401b8036003420f8323010e028406a81df0902031e09281530147031c1bc408781b6032c19f800d0036107c191903504ea021c06786330145033e5ab84850a49021e006801b064609d42a9860f0196021c5be80cf2099036e065833f001a006c984841f06460f3481a827501b604cc0b78b95171e1c7406c8611082a4a2437a814282df003400d80cb067e0f3420f8323206a09d406d8133014205bc5d7841502da17245d5416f8aba18120b6c71d0652071c783810705c24252099c3230c222d3c5ab848501b213749448db3124d036e006801b0646107c1e6845d07ea09d4065808726122dbc5be8b750c22105431880d902de4a245b986f505761f245bb8915212601943e88b788197032c2a9860f010e042c00680db00360c8c13a8133168e2e2c31981678a0644a2099c00d00360c8c20f83cd08ba0fc497d80a101e323dc3d489fc8197021c085800d01b6006c984832304ea032c5ca8b8f01b218440b781328197006c043810b01e2006c006841f06460f3413a845d07e2032c0b2c0d9028315740b240cb975e2e14065858b04e62ea2078c00d01b6107c1918b47169e433419d80d907e205bc2c581751699021e0068475003501ae190826a8037006c00684bf01aa109c0ef81530142115c006401b810e05045a5801b0c6601ac47480a38aa6183c23e4059907e10e40e383291b32222416c82e50e95006e00681411702108c043806b01464c740b6801b018e191c02c8b8d0666046c28e824905cd01665a588e90df60f1c00684230c66154c307864d0ca2236c46e883f116a230448b8d99229603943ac832109ea0d542e88b9b0ace03c423c84e10afa01649784141810e07fc1218b45061e10b403588e90146059c0a084090c1e072a121c2a9014505060ff8b53001a05045a341cb87260cd437d83a12621059e043806b11d2052e31786c48147028c035808711d22d2c56783491742154c307814b02ce2dc20a5c5530c1e2e8400681cb08fa052a0e5c00d062e090c5c6827304d1028e043806b014623a20a0c14102d9028e0ff82f90d89021e043800c80d7003484482b1014601ac5a581cb05210d262e48b9c8577155433141cb801a42240e58b9b0c660aec331429185620034844806b01460d243088b8102da00348448291057715542ec8b96852300348448b4b0c66157406c865111b620fc8fc8647245e0cc40728d99171901ae00680a30396191c1a482b1211203640ff8b45061e2d44148917100d62d22148c2b1001a42240ff8349168e0a440b641cb8aba036431291db053244dc1d280c909120aec0e542918c5e07fc30882910ca215541a942918c22003446e89171c1644ec3ac86f505210d2605182a9a63a0032051c2b1001a422430880d90aba0d3c1ac8b7116962e8426e871d124e245c051841511ae050c1548b9a814700348448ba101b215741a78b71170205b405182698ba22e6a051c4dd125a210c5a5800d018e09cc5c68133075a028c1a480e501fe09a21acc00d01b215741a782b1211218440ff8b57168a1374493891722761bd48ed817506a717645a6434f862e45ba1a3c62f24290d062ae835285ff010458f40f18c2a03c20e1c42d03850bce30b8c048523089414842d388120f4a163c04116610a663128298856b0b4c002401b8b2e006a157c0ff058d03d631980f4851b0c5c35a42558c2200120dec10b18dd023e19f808e81970cfc06540c7818e0d1a0a5c34f01b70ffc02440cf8c624bb2064c0c90189021632384e90c4a157414c80c901b500362e880cf010a052c5e38633018630dc006841504aa437c62b8421079a06f44078c5f235a30a212ac0cf010a052c5e381fd16c9052e067814b0c66095400683cd0842203c86f828d055e148c2478c26855f033c0a5863304aa003486f828d037a148c62d428d818600340de8c3b08420f3431990df101e30d408584dd125a22ec2b885d9186509560a581fd019e052c12a86330cc615542ec8b6085170fac8e34255818607f45ad414b819e0214006814b01862efc0de8bcd0c62235c48a90930f6204a45de414b819e02140618bbf1686052415285c9179104f6389813c819f1724067413d820a471a099c6310681033e09980cf001a02140de92cf26cd033e00681330c2204f4067842121be06f41e68cff101e0bbc64740cf801a437c3088421019e06f41e68cfb101e0bbc64640cf801a06f400686c9001a108486f83cd101e033c63b82ef1995033e13980cf192504f6006813321be02140618be71816303431783bc826704f40428132827b021406185d9027a0d54117891b11860ad42f1862f16a6304c24f8652828b0524152413d97d20c9c5f2400d801a0bfc0428bc10c660954622860f018617cc61840638c5e18cc5fd400d8b92174417f8085001a018c5fd8633056a0d641aa84911901003617f800d0e0209543358085018602d40318bfb19c632a40e386330ec20ad42a983550abe0d2409e906d020a0c24640819920e21eb481640638c5e4d9c006c5c905fe0954308808517f218cc0618ca519ba003465d85d10776336c2d582a50ec2159c48a891b0cc604fc46288c30af617641aa84a7055e0bca006c2ff04aa030c0428bf90ba233740c08ca5065210d430884110c66071c52c8cdb0b560a942b38915123e) (q (ReplayFast.packedGroup 6 0x3403f864d003608c400b400d801a038419e804881c3006c00680e103fe2b22070c01b001a01fc5804083801a04d2031c62903ce073406c87bd0c8e1574274810f22560382006d1b1001a01fc32680631aed00368d8808303fe005c844800d003601fc344813f0f7a030406ec2dd15a9030600d82a5064e03042e683548107020c2df80dc82670b7434440dd81061e0c321801700360cfc06e862901ae0734091810f26f649b48d3923081bb020c00b86290f7a0372041d1b1002e035c0418017003601fc344813f01820a9458f410fa6f604e4167400d801a2b12085d0df002d01b603681a881cf08846bb408583fa2b2a041c0cd010901a600b809d0036020c024806901ce161c58040e78036020c024806904022aca034c01700d2030a041d1b100c3005c04e8017029a19242ae81030e221b3c2c38597003643b4237808302aa40740a2820100c22c72041d1c508de05ec04140db81b20b2a069c08f01b607f455940c195a607fc58e40a5813a005a041cab71586121c55a4041958a07fc56f4017810601fc04180170c6607a400d8041014a0b1c0718b3f0252023c57c867f160d029604180c10252006c12a80170c66023c0528b051616042c2a98166814b006c12a8083002e029457a8b35082a0bbc0b68ae3210a2c42052c0c1003602940a380170c66006c20a80d3235a2b6c0798aee81a71b2404140a58182020c00b801b210a47ec06a80a5268e04fc06982a51675034e12a86330a0e388a060c01703fa006c12a80830c662b0c55d80c101a62acc0c9810e81a70c7437d904d082a24540a190930e261f4455a8105019f0a2c85a40c1811e2ac401b91ac814b2bf4577827315ed020e052801703d2006c020864d03fe35dc58d82ff0aa60304227808315be1bfc3358347184a34940d58b0d0302157c7d14083839a006c14980d5084e0a3404181df06262c02060c01b002e07fc58d85530c1e0bfc0f4864d1aee02940e3808f15e22c0421c808304ae2b7c20882890dfe191c68a86830182245438988fb0662016458640a5802e07a400d864d03fe35dc58d82ff164602942a987ef0df6033c3358adf20e20d1c2db40cf80360bfc00b91fb057a2c341398b1c814b006c00b81ff164607a43268d770036023c5808af1002e10f458d860f05fe255c31981c7082a020c56f91fd05121c0448a891d028620fc849888910d61c8438f8815065a0cac05281ef02fe166462a888f047e139410e82b6814b0a2407380e905be087434240838036035421391fb03be2c7409f82a4802f005c19280170636006c020808323620292041c01b01b6020c00b8041019e0ad40698ad1158e2b64967850c81a70c2400d804101a6052c59891c50265052e00d804108de47140bd816f0daa081a069c01b011e01049748019020642bc23740cf8036036c041801723f6056c0678ad1158a2b1c56c860d0d51033e00d91fb02b60c2432680d302de033c099814b18f61fbc10882890e020d440ce8f010b9e1a120a5caeb15be0a8456e4133966a2c6c1508b10819f05d457e40838036234c87680170612078c00d81cb0456058c21d871d0711005e00d8041002e0ad404180cf0842161c5688ad50c5e04cc8f685530ca2236c849823d15961f443f48ad88267006c020858715aa18bc5698ad10a46036a067c01b0082033c5688ad5155a18bc09940cf8b0e020e00d8041010602965688ad502962b32041d0ed002e02948d8801b01b6023c020846f238a05ec0d68083233e4ba2052d1b10036033c0528152802f005c0a790ed02ca47ec21081a10fd2006c020818e82cb006c00b90ed155a010456a862f02662b420a7c0170036010432690ed15a22b546bb8acd0aa647ec56286ff062219ac1a392c11ffd020e335864d0fde0104103822f0dfa24548089093062207b200bc01b0082036c00b8ad115aa2b1c3178083209a2474435814f082a46b4556918b15b1053e20991ad15b21fa423082291589020e00d8017158e2b4406d864d1aee2b348fd842d0812064456286ff0cd6395c1058350802f006c06d85872362006c020826923f6189c069816f0c5e040c2378593002e0f9c8438083029e0e14096854d02c905d60ba8af482b7056c5784269803608ac2a980ce84872c7c1008abe84572aec1008b1a82c7058c59141ed83da0bfa103caeb15ce2b7c2438adc83c7006c8d888d283972ac41008af0831f2b5485a822a82eb01045788adb0e0a0e9a0b7c04115f22c7c57382c7072e2c4c1448701061601ea0b2c165166a2cb41a38aea82cb09540c78650814b040c052415382a6080458d854f1631054e55d854f1571036e04780491591033e00d82070082234c067820105fe321c32888db212647140f640cf8036234c103804115862adc318865111b6424c8e282f480370034031832302ca176400d81fd001a018c191841f04ea40d41aa80cf0ba2036c2f286310586180460840db801a018c191841f04ea435481a85d1019e006c0a98c1701b630420a9c00d083e0f3422e8429206a184c32888db11ba424c48b87d50e3a0c7a031c06303fa006a099c6130555033632380d90aba18948ed82990d761c0c1d280cd245e1ca412781e307f61a4a031c00d0642018a06dc5690ae1018e0068165001a015c00d861301b62fe42a983db123e22ec2e480630ca1036e100801a819f) (ReplayFast.packedGroup 6 0x2c60c41fd80162eda0fcc00b19f907be0058ce883db002c68241e38016301a0e9c00b16a907460058c0e839f002c5fa41cb80162ff20d8c00b164106b60058cde8353002c66b41a1801630e20ccc00b161106460058cb6831f002c655417f801632e20bdc00b040905d60058b3c82df002c58a416d80162d020b3c00b158105960058b2a82c7002c620415b80162f2a0a9c00b18b1053e0058c4a8297002c62e414980162da20a3c00b173d05160058bba8273002c5d2413580162eb2095c00b171104a60058bb2821b002c648410b80162dea077c00b192d038e0058c8281c3002c67640dd8016307206dc00b1a01034e0058c9a819f002c63140cd801633da052c00b196102760058c8a8133002c6294067844a108c86280ef0bfd01361f392808047002c006804d17fa32ac5cf8413038a33a40108c83087201a40338c4b0512026466080232152039443380a1025a157412940998016312c1448439082607143c2844b0776191c1988713061a1bf485d828f122a21c410b40678016320c6748bfd004232ac0338cc10132002c20983db0df6245448e883f100636640d880588133337c032c55d00c9021606c82a280d3002c006804d17fa320c6748637173e187c655841319da1c743d891ad05de050c4938cdf18961bd448b88d723b6339200dc61f038a006a026d0ed001600348e28cc1173e32ac0e280212362002c6418ce919da16b402b8c4a801b002c04c85d7013a002c00685d701320214010804d089e029498e8068814b002c6a58bb716aa2e4c1d08329014a00b41498027122a235c2e88bb2804f060401340a583020ca41d083110dfa01ec1758287112a009e41f8879004d01a60058d4b00d20e840fd8bf480d3002c1b182fa809b002c04c85d7001a352c042804d00d22e4c5bd83a1061e0292034c1fb0016187c6a58bdd17ea0c3c1d08068801b002c04c85d7013a021408d80990bae191c80b8d250662003402640a58016103c22d85b1112e2ecc48b80cd04ce2eb2033c6470662405c08d800da3f2003403340698016103c2d89311182a1bec066802e809b002c6bd917900d22d545bd8b69009a1bf4041828905d6097c4294069801635ec207917903f600b40348bdc813346c4042c00b0bae1fbc0428099013b2e240fd8bea8133002c2eb87ef010a00840528099013902961dd80a48187002c6308c2d1c46318a060c00b183230747118bdc814b002c3f780c1176e2eec31a80a516f604142fd800b01862da2052c00b16aa2eec20787ef061e46b47f48bad01060292060c00b03f6306460e863501822f7408285fb0fde00b4061c3110dfa4044086866a8183002c60e91c322f2103c3f7830f235a3fa4607820b014b1574032802c813b002c5db8bbb16aa12ec5c94099801607ec5fa83a10652300c2e88c14810b002c01080850562015c87686fb0cd6404418883d6810b002c20780210562015c8768e9f19fa340465a8c5919220d0c6644083838e0662034c19104160d8a00dc1490ace235c48a891f111e201400d908080cb02843024061801630e446b8c5c808f002c61c85b118b901061c7809921ed00de1e383371b85009e6cc8f5b070d008e0e3841506520f946cc401b8c2e1d8427b84f9008e0eca00bc00b1a0646b467c400d8776065412483988017008c10081ff0036005c0058431001a2ab4013889521260a9c27e402780460804006801b03fe2ab401b8abf004e2ac40418ab3034a2ad418782d2801b005c04e801704420fbc34480370036008c0ff80dc801700dc00b801b004607fc100800d15862b6459f80ad0d12002c0d28b0b027e2cec58b819705e500de00b801b004607fc229864d00d235dc056868921122b2409f80c10081008e0528587001a006c01b81fd15b201940528441002e0754067802321762454849806101c60f2c40783e90186021421b817109f9030e3c58d0880c300dc0ea801b019e008c85d8915212607f403280a501862b240068ad9064e1f441aa86b100c1033e03290b9014b019400d803703aa19346bb8069004e090a032c0650b0e006c01b81d503fa2b1c03280a5002e13744938917272e42ec37a81290045019600d803703aa034c3268d7700d2073c57880a5002e1374493891711ae0192052c01b006e075400681f90d4500de00d80a5021600dc06780c30b0e1a9a061c01701b6030a067c037019e009c0348abe819f2ab40068ac3082a005c01b8611019e038c0708aaf0dfa05c40a140e1a17200da067c00d15862ab421e8631082a00dc18e86110b2e038455786fd045e050c48a871321261f4c08280cf0df103864179085073e0382094c0d9011f0c8c2284037811e2ac40698587006e2ab40e38017001a2b0c318843b0c221ec438e82ef124e050c01186f501b20c8c20f928905a20ed4143865f1569042e052801b0c9a35dc35e80a5003619346bb8083170200345d086310c221ec4493891711ae2e6c2e68241163102960528129014a43b400d801721120104566822107d6101c1f380d70256029430886fd02861c4c2ae8105024e0c0c12e8306814b042c05280172112006c095861115e22b341778ade82570034591410f8aba041432082af09d20a5409540e1956a134c556408380360e6a030c01b001a2b2c03080271625019658f80651639012603281d108060e940e9400d8106)))) (q (q (ReplayFast.packedGroup 6 0x395c7628188810f020c0aa406f802a004c0374047802600540378013052a149c076845b112e245c00a8047034216fc0434047802a05542df804680df02740de4015878a005202dc267051611dc11740158f06016c16286430fca0f9c00a83f106d9016e2d280158b8e4d9400a404fa55e032a00ac0150b9200f62ae8004802b171400985c9007a1df432185270f7a06e42df81190fba1ca4391824f0cde0054116804f00b61fdc2bb806f071e41f4388406f89d20a0408b80cd1911016e11680130d5e016c0468281022e01bc25081830a6e0844066c6291aed01be388821080b709741c780ca809f1e0c28e92a901be09742d780cd019500563c181b902321ca4391866f0efa093c01e87dd0b7e172400a81590d5e013c3fb866d1a222764037805b255105663ee85951a224aa406f8159225d04663c185c90b8a00f43be86430a4e1f941f883e70f564af47768013045a04649b080f904de35da0dcc7b5007b1df43c1803d060a0fc41f3824f24ee1e3a0dbc2130009026e15486570136195c39c873f201506a62a880988117022c8c141a5830207ba0cdc55d09d2130c323803d0a8e150407f85d90945064619d8020831b0ebc0c3836e82d705bc1d081988197137c065809882cb11e404c41558dfa04da0a6c01702b505260a4825f064a1104126414982b61b240e7830d114608ac20c861700d20cec06e4139859a001204cc09906a903ee0098d7681eb07ec12f409d84be095c0fd810b01ea174410388d70ec2246c46185c90bb203bc04e85670afe15ec09f84790d12043207ac61f0216185c30d82070cc20432078c20f035903b62078419029d03ae227811f01d9037e21281cd066648843c8866502621b44378866f002a0daa061c3b108820c7422e83eb0b4d02ce0b3826b02da037c85d409ba00a1cd4803408d82b2426a034c6fd09961f22009c58701d6004c0a780f100d2051c05681e5238a46c40d681ef047a03cc07040698026161c075814f083243b407180a5217624548d891c501c213ec11e4013813603d404680b321762454849801302ea388c8d8816c802702cc37e80f5081e023485d891d10d64cb405a801300d102ce04681d5013643b407591b101860a2c158826a811b03ac2c390ed014a03c407a91c501f61bf420780b3049246c40a284fb122a059c2e8808c816702cc07840fb814602ce07d80b302cd03d687682570bb201a204dc0f50dfa03c42e481e5081e161c87680eb014a059c12b81c50c3e42ec216828926222454444886f034a05bc27d837702da026c0e140f58b9203ac13540f181d603d413586fd01ea161c07890ed01d602940d8825703320694216828900f605ba07ad1e501e303c48d880f4826f10b414482bf080903d6010858721da03ac05287ef0562055480886fd04d503c62c390ed000a063401140eb8476005c00240c381864c5c05140db86424342068c4af04a903362c681368197032c0ec82c107d9032e0ec80cb096a129c7a240cb9e7a12bc81d40c7a6ba02ce0568004814b02940a7830f04d102ae12b830d04d50296186831101c501a604c85d70b0e43b42c991b1002e11bc158818d23ca0fc41f387ef051619ac03481b5037206dc1b48f5705aa413c25b84ab20f648ac82f409981560264876809c813347141208433018e04e42c381a9061e02cc04c82890dfa01ec05280fb02c902ce063813901660592063c587083607148e28241086606a418780c701320a241b190bb122a21bc27d8889019a0ddc3258dd70c05031e00b81648157175c31f8561020611bc002814d0e22174c3679302814705242eb8aae811b10643e490bb0c2e04a2043c3a90321019e274855b0c760d3412d854680cb19a405540598dfa425c85d405783e6019a00ac22d0029005e00b80650b920c8402b80c700b2003401181cb028e07bc0c781ad263a03d400d820280b30c8406380570142172400b83cf00ca108c2ec8091044a27f49098233105601642ac80870ba205ac06886f50e0e02342a6811504ee18b432387ef0f461ebc1b881b5005e1c9c0f080a308f23e74820859b20a9028e102821709e6081a046c12d011a032c051405982724b7c0f140178b920c8c20f83cf08ba1114063880f0b0e019400b81d304be07fc06e80eb03a1005e191841f079e117422280c7101e4c2403280f5002e090c11882490cee094a00bc323083e0f3c22e844501ea17641f88463018e203c03281df00b207e440a8927122e0a9c40a89291002249c0c090bf122e0c8c3938017083610540cd812a802f107c22e84450ba2005a02cc14503da033406d83db083602842a886fb122a2474401805901e205fa0fcc77303fa19dc0fc41df81a603bc3b9810b021a034c06f83da818f12fc05080d5084e031c0ef42a986ca195c39e874520e90a9e0fe83db03f10a96295860883c307fc0fe81ed01de106c0f042a1852a0a6620793108407174410b400b8016080a14ac00b1af500860058020800b002c002420f8016083a149c00b1acd0a4600591788517002c6a9427380162b5a135c00b15d109a60058c2c84bf002c5ee425780162bea12ac00b0aad094e0058c788493002c5c9424380163322120c00b198908f60058cc08463002c667422f801633e2115c00b182908760058b38842f002c672420780163252102c00b1a0508060058c6083ff) (q (ReplayFast.packedGroup 6 0x5b400c8ad9000a0b8c31f804f164645f484e81f707e2112411081970b961714058836c80df006456c90ed15fa013c591806f15d60c2c205816d000a453c44b891700fa07dc11090bb158501f600c810315b101be00c8ad902da001419080d90dbd00660278b2302da00645758caf03f62b0a00cc04f164610bc0f4800502da1bf40fd8311158601f459d861705320e7c06382210d122c2c00c819707d201bc57e85c523561fca03ec5cb02d90176144830d092d01469bd86bb22ae04ba027c1b702d900f6297830080730f2401c835a80770a0c01cc285000720ac02740019f5e3ee401d800109b63c7c2688fb3098e3ed402e80330d6e00e2000c03d00023ed47d78fb9000614f47de403d807600047da84cf0259000601e8fb300063ebc24a80cb1f5e3ee435b803b014e218402888ed21ca070c000913909e20012028cfaf26923ee201ec03b1f5e136401e828480773ebc7dc803b013a3ecc03e800302b2045c7da80511e3d01f62ae807c813b00ec2e4803b1f5e3ee404c8f1f02923ed40df882b04f901f67d78fb9013a3c7c05b8fb302923ed401d81bf00e201f497040b78076027478f85d103d5027601d8faf1f72060c04c81171f6a3ecc001809d0b92133204ec5d51bf216242c2852d054900ee01d8faf04fe3ebc7dc803b1e3e045c00180991f66060c7da85d51bf220ac95f8513000900ee01d8fb1007b1edc7df403b9f5e3ee46fc839f007a000c0c481591f663ed413e86d700761a9439f8fba80fb1b5c13e4039807202e202dc5d7000900de38e85048043172c2e992d0803b1bf41888431051204dc1ce809d124e179c3d8400786360074190828b000e052c30b913b123a21ac2298037004201f401282b9003a0c24017805b06ea0cfc2e4808d03f608a412f408d8c2e0a841d18881220244ec48e886b0522102c08581d303fa06742c785670c6e02ec111808d1c0e1a3c634407d803a001202dc007006e00841908453002600b415c826a800f0c840938321003a0a2c01080370296185c20c87c9123a21ac00382b900b601f4996405b804200dc00382b906420074145814b0c2e10643e4891f100a2474435866b06120c9407180f1028e076c159813f04320a6c0c6400786420074145814b0c2e10643e4891d10d619ac0038021006e0ccc184805b064a038c07d8447084a3b4c1d7818702ed016e190801d0516052c30b84190f922474435932d00b601f619280f080b7004c010832100b6037c0e5405b80421094190801d0516052c30b84190f922474435858f0432246c461803705de0c9419980e1075600541b5812106d100de192803700b6004c0e5405b806e00740108321002607440ad932906362474002825f10d608a40ce83fd03a500de192801d029615d40108321006e02fc21c815f00fa0bac44b891700b501f618483210042052c00e8325006e02fc0af8035881619ac14582890872071c2ba861703f6016c03e8915123a02d4002886f041a222443580a126ae163c1248135006a0cbc1bd8377016e0544176879f01d20944156415f851606b430b84190f9224744358229265a07840a34121827e1d6462181ee817f00dc192801d0296008418d80e3021a07ec085825726ae176405a81a902ca18f201bc321017e0c94190814f081e00740a981e9004207cc38480cf04d642c40af9357006e1bcc127812080fb01f43e4401d864205f400e86fd024f0c940a7401d82fa007419081e503b2004c0a586170f9224548498127029e056c8948191019d049e0be801d0026049c21c83250395049e00e814b0c2e0c840f281d90f922474435932d016a163c10c891510de424c0be83250512004c0108309039603ec89480e10c8e13a42ae83c30142049c07280ff01f20bc4176834b0e2608dc0e0854124560a020bec1e500260c8422981f30dfa03ec00e845300420f0c050842d064207940ec80130296185c18487c9122a2474016883f212621bc43582890b1e4cb410c80b5032a157409380e501fe03e475182f105da0d2c06e8713046e05f40cd4195885a44a40fd8145002a15740fe81270c6e0d7200ec01d00260c6c12f40bf863609a200ec01d03ca07ec18d810a803b0c9419081e503b2052c30b8021029e038c0a386fd2176245484980fb020a157405780e1102a050c3b787130a8a14cc0f787d1047a00740ca80bf25c1079605680208297008419280130296079410b80ad0399079619281e5004107ce0ad81fb0145052e192831b00420c840a581e59146078e2e880fa8297004c0a58207042e08bc0e6819d03c302d49ab800483bf4ca438080bd22d1076620d84190145073609481fb0455070e2528498813312dc04c41b9896a02620c4c4b30131060e258809882c312bc04c4159895a02620aac4ab0131052625480988233129c04c41178972026206fc587029103361e28314801b114c00640c9801e058204ec4190415023630d823e80f710ac03d40898aba0322037c30d0105011e044870c802b17149b28047002e0052031c6170c3e04a200ac013008e0054293800500c635da023c5c9008e149c0d840478b9209ac2e4806f002a004c14a830b0512011c37e807b0331011e2e4816f00260a5400a806f05120c2c0108783089619941dc80470dfa023443389150b1e23d48a680351c0d0236389840f10de0f640e18889046e) (ReplayFast.packedGroup 6 0x2b400f80fa8087199c3f78007025e049429887a500ce015c04580e30e3a0382014c033000e09ec008804305924c3c113812f024a027c298869b0dca00a4383867b002e06cc03e87b500ad010e00380110cd60404372801500ee0a8c28c8fcd0f6a011a016c02d0d1a0252019c00723a90046003827b000e00cc04280108053422400a802301f5004600391d50f6a00cc00880ad04321e8c07d801d0026001c016868d0dfa02548198fe307a20544014837f0479004601986a1000e08d400882088067001c8ea8032806b058c186825280671ed436d80350516001c7f190111eae0f440d6814f0dca4ca416a81a9123a413c40180331ade1d1a01ac6a1000e47543708043002600d2021c007084e0354452812f024a013416885ed0a6a0a5c046805300121dec3f2404182ae022201ec51b01220032010c049068100263f7803d002601040108d7701b2157409181e700860b74200800900d5010e0098007052606ac0218fa50e7a1d147d68fa70cce0a34138939e8043008401e81b08043010401e80a300420c4413540218aba001c7358e69008603ec31480208147010401e8007014a39ac021813301f5010e0098007052605e2010c0d700410106002803d8142010c01e87ef0b92005c00383cf02d20a1441586cb0dc601cc2ae8093008e029c37e80a321ae466c9cf8040814f004c01640a39eae41c40b0905e80e719ac14580730ba220b2021c03d000e433a01ec7ef0b92001c05183cf05061fbc00b80070dca010c2ae866b0516009c16a8073020a00f2021c6e50d42005c00380a7105208d402380770085029e1e78017000e0cfc1c880a51e5a3f647f489090f464062051c017013a0964001409d8abe1574415866b05160b5403940038ba21764001404ba4ea011600380450095020e0728413038a0ca43b287730fa2498c49382371c86245c17e90bb04d1011e04180468097012c097409581ea038a046c297015204c202bd02900ae408a045c459009d019e828906102aa3d62023c047208d01962ae810c80b74af40d140218d7605ca003c0070bae0064003805b059a016c00385650c420c8403390ff0d760e342e285d30042435c032800f09460a72033c05b000e1f34089808b0636019a045c0070c76016c2b281130e220474310931b098217142e587b70f6a3cc2043cf991f3e055478e4083810604640b08f4081073d1c0dc904080b7016c00340739eae417c0aa904e80c74a2c0f5812e80bb0c94942405782aa3cda01ac0171aed009e145866b014a4042012c0fb003a009469280e3004e06b41ed891d10d6005c114814e804f046c0038344804b349407d811b002a0eec00380230a3a17dc11b802500ae0292012c013052a001c00e81fb04be053485d805d0512245405e802f10de157403182ec803b02cc00e812b006a09240b38029003a04ac01a824902ce001c0858025026a007e2ae808b004e007c07c80c4804f0d2c013818b03ba02540974027875a1a42012c027003a04ac0398145028e00d41248167004a074c205870880e700d412480731a4a042a039c073000e007409580350492009c2fb80fb03ba0502039c01d02561bf40098027028e0c2c16b8035049204d40f180fb0252126c046406381ca031200ec027028e00d412480630f1600540a2801d06ce042a031c33f004e051c0068166806b009c0a38073074204ac0b3839f0dfa0c441ba840b000e004c05081d30ba2018c3e48915123a20fc4358803006a042c03f80e501fa03dc6cc834b03fa494474b407f81423344092854d016a11b201ac6fd0816174403187c9123a21ac48a9093107e004c14f81cd01420e7c1888ca3006a02d40ca40738dfa009c0a383110856029c14c4027864a01fc04e8083025607a4013810b02ce005c03980a28107020c0a2802702160f04894909301620f9c1f880a303b2021a041c16703d2009c0858017219a028c039812a804f009c0a280b902cd009e05b808304920c64095832921da0a44055892103a610d44488287122a0c9422087e9002a118c0fe839f004d02e605b8083049202ac48a90930fa217240fe40b7882a07640c9812a815702ac059c0a30163005c0b340ab8dfa1f24053c0630ba2059a04ec58703a5020e04180c30215020e0038083013a028c2c38072813b107c00390b480e70a2418686fd03a610e403940878dfa219c48a858f1bbe1f12039c291051e249c894807281073f54095407d82d606c2034c30d00d101ee70781a680e701fc0a2404f9fe63fec0aa8f2c808f3d340aa905a8017002c0db8175000a013c039816f0fa224b4421804704e63664072832504c1011e2218649008e07d2039d085001706dc002826b21be161c0b382730c3e013c00580c305de095a005c1b7009e1f342c38273000a437c00580b2808f00140db8013064a437c03d81ab04e63f540b3804704d6030c0cc82570156017404180b5076201ca03dc41f00260c9485a81aa8033006402787e70271013e027801900fa09ac03d807f04ae09cc0d8830b013a021c0cc409d84e600140fd80ad02cd01ee139800500fe06c40fd8167015a09ac18886fd000e113c00a8175033201ec692816e80f710bc19483a100f60b4c1438027112901f600c804f00df001413992e3036207ec0b3842701cd013e00c80131f1a0014310824b0a6a072200cc06f00fa))) (q (ReplayFast.packedGroup 6 0x18ec03882db03ae0f52005c5cb000100262e9800080071584000c001000e0034001800503620024005826b062200643e687ef202a402439c855d2005002e00180052112002a004c003000a002c8448713000600340d8840f0016001406b801304e610bc13583110dfa006431c814311f2185c2a6815d0439000e0058093079e002c000800701420a1400488a3251a000a004c0070142000414280171052000e00380010142000c00b866b01360a2c006801103e210340044011801a02942af801c8007005c335828b0e2600340008007002240443f78015079e0284142828300360864001854d05161d2c47d90e301da11940a9858f0219004600680010022029200dc00d000200460f8872f001100360058001000e437c21080050192214400b828b0cd60f3497d827508be203c1f882150022006c24681bb003a003414291a9046900760008007200a3cac04c8ff0801b002c86f8005002e0a2c335800725f610840648851079a117c008801b0f3e05440da81bb091a0fc410a880f24aa114c0ea8001006a007c142838f046a05ec334884921ee203402a801d001a0e04043401d8e763d4413690488037002c86f85d90009004621083cd000e4bec22f83f1042a09d49a385d9210e1724210880f10a2001c92a80c9002e000400380a1003e00e4142838f022a196411a400d80020a2c335902e80170004003800b001a0eec00880250b92005c0508283050a027400140118776007400080070186172413a80170022034c067868d04324d8a008c017000e09d40618013002203047e5815a8023187c0039255080e0fa402e8017018610fc1dd8639002203bc13481bd21761bf448a8143107e424c38988151f1e17643b780e5009220ac2a28065003617441034011800e0bbc8948709124e054c48b804100c10036005801d002609cc00c861f01f610fc06183b504ae0bbc06d826a80170044006801900161f34004400d803a00040098007079e02841418285046e0864001800d004209d400b841b004600d4013830d02b6033c384855d02a5009e077826901a603cc03240238026008c12f80ef04d2094c069810707be24ca011c0130d1a056c0b180cf006e0802010c00d000e0f3c00080a1050a0864011926b003a004c016400d800e00041e780a1050a086400e80130042002400681cb007a056c18881df015e00ba006c01d0042009c014800d002e00840f7818f029e42ec48a891f107e20146cc80e506e602d4840820280530074010802703f6008400380a1000249ac0148031019a10d430f841b0012113c1e78283048e0a1410c8237002607bc0a790bb0dfa245448e891f107e21e443588051b3203941b980b5056e164414383df027e0c0c1c581c11d2e047c3b7813b1cf900a600380a1000249ac01083cf03f607bc0a790bb0dfa245448e883f10d6200c6cc80e500fd009e00e8013039e07ec11e4021800e0f3c0098275002e203c20383eb0c3e00840e78163004e08c2010c007079e09d430f880f07d6101c00b8013004207fc10081ed004f1bf409e81428043001c1e78275265e203c1f58441002e004c01080dd019e05fc85d8915123e20fc4028d9901ca0dcc05a90810ba20812010c013000e1f4431a8927125a245c42190bb02b600840d080831b3100462e48010803f000400380a106b5004600e801902de007c008826a803f187c20d8005002609cc37e8069028605c412b40118c3e106c00c801304e6005400480110dea050c389871d25ce095a008c00501b2005404780088003000400882630065000600f80090002009c03e8013002a0a4c0d58042804f011c00f80270012004412c82630002004c01f8425015a01ec145866b003e00040098015052600a2023c01f004e002400882650dc61b2c003931d071e43dc03a812501b20bdc383864704ed009e008825904c6001c23187a900b5007e0088245009a011c052801104ca000400387b501f6007c01340478022096402b804d007f03ec000c03f020a00fc00083bb0dca1b8c3da87af0ba2011c245855d0095011e00384630b920044415825904ca011c0278115014a015c2fc8022807f17240088007014204b4372882b002e15743da807280031ed4837800900021ed40d740318026008418881cb034a08f2010c01302b6058c0c08200800300fc0088259002e099436586db000e0e3c87b80a500aa01e403a800100420074011833f0f6a029400380271e5a3fec27880310102202c4069101117a087c0688058807f00540044021800e04b409280d705d20a2c3358ff11ff23cac7c89011007e1e740a840118042004400980a100de014a02bc007084e0354844855880a7004413880210dc609e402980330011014e050808d00d6421407d40218f6a2fdc008827900a647cc00880a100a61ed404b86e5000e015c0cf878b004204248c74021800e009c01080fa80af014c3da80110142004c00388a900da0ce402b83e7088e009c93680fa80af004413c80530f460e52029c0110142013400487cd003101363da8bf6804b00943f74049887e424492a40438f721ed47ca40298f6a3eaa00fc00701ae1a2409781250a62158c906804e80231ee400f8033000e09ec008869b0dc200a4164821a8053001c1c18ee109aa1bbc07584ff0011007e019800704f6004401480090dca010c16481850cd6) (q (ReplayFast.packedGroup 3 0x2400b8007000a000c0048017001900160088004800f002c01040038006001c004800b00c6004c00e804525a2007c025800f013646a400a801a801f005c005800910560b6c957800f1e420a02007c00900164abc00b82db1056003c93a82808043000c003803a803f000c0229238802b03fc00a40018272000200ec24b0001006e1a6800080330b3400040178b8a0002009c621000100462eb8000801b00340388010801b0004015800d21fe00440888012802b00042b2802b0c7618840038105021e08e2009d11d0ea50046000862126f604441a6400d8002159431080070c7600341a6811100be0f54028400d8002) (ReplayFast.packedGroup 0 0x1100061edc0004003800a000c3da80188007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38119 : (runProg 6 (evenMask 217) (s38119,get4 s38119 0) p38119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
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
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [12] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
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
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h62 h64 h72 h80 h84 h103 h108 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,Z7663,(R u1 Z3 1)⟩,⟨(R u16 Z793 16),Z4319,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1497 93),Z5268,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3582,Z7846,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1039 84),Z4587,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1735,Z5536,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3843,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1197,(R Z4980 u12 12),Z1197,Z1197⟩,⟨Z1940,Z5810,Z1940,Z1940⟩,⟨(R u62 Z2754 62),(R Z6685 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,⟨Z1370,Z5116,Z1370,Z1370⟩,⟨Z2161,Z6124,Z2161,Z2161⟩,⟨(R u124 Z3030 124),Z7267,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,Z7694,(R u65 Z29 65)⟩,⟨(R Z906 u20 20),Z4368,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),Z5419,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6408,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3639,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1098,Z4676,Z1098,Z1098⟩,⟨(R u103 Z1809 103),Z5597,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),Z6556,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3879,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z5007 u12 12),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨Z2805,Z6798,Z2805,Z2805⟩⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,⟨Z1414,Z5147,Z1414,Z1414⟩,⟨(R Z2212 u44 44),(R Z6168 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3085 124),Z7371,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z7740 u64 64),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z4451,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6448 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3708,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1134,(R Z4916 u12 12),Z1134,Z1134⟩,⟨(R u108 Z1846 108),Z5658,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z465,(R Z4062 u12 12),Z465,Z465⟩,⟨Z1309,(R Z5050 u12 12),Z1309,Z1309⟩,⟨(R u103 Z2024 103),Z6020,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2853 56),(R Z6847 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4196,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),Z5211,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2272 108),Z6216,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7514,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R Z7793 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1023 84),Z4526,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1656 u80 80),Z5494,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2493 49),Z6482,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,⟨Z1160,(R Z4956 u12 12),Z1160,Z1160⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6654,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z498,(R Z4084 u12 12),Z498,Z498⟩,⟨Z1347,Z5092,Z1347,Z1347⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6072,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u62 Z2965 62),Z7029,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z719 u80 80),Z4219,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1478 29),Z5235,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2301 45),Z6264,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3260,Z7625,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R Z7677 u64 64),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4327,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5276,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6372,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3589,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1044 29),Z4599,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5544,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z6530 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3854,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1201,(R Z4986 u12 12),Z1201,Z1201⟩,⟨Z1947,Z5958,Z1947,Z1947⟩,⟨(R (R Z2782 u120 120) u126 126),Z6696,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨(R u108 Z2173 108),Z6134,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3034 124),Z7287,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7704 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z922 84),Z4388,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6416,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z4707,Z1111,Z1111⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6564,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z402 72),Z3883,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u29 Z1255 29),(R Z5015 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5994,Z1976,Z1976⟩,⟨(R u103 Z2830 103),Z6823,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z560,Z4164,Z560,Z560⟩,⟨Z1440,Z5158,Z1440,Z1440⟩,⟨(R u108 Z2220 108),Z6184,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3089 124),Z7390,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,Z7759,(R u65 Z67 65)⟩,⟨(R u84 Z970 84),Z4479,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1591 93),Z5458,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6456,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3719,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1140,(R Z4924 u12 12),Z1140,Z1140⟩,⟨Z1850,Z5675,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z6597 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z478,(R Z4066 u12 12),Z478,Z478⟩,⟨Z1316,Z5061,Z1316,Z1316⟩,⟨(R u103 Z2028 103),(R Z6028 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6857,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4202,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1456 84),Z5216,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6228,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7541,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R Z7807 u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1027 84),Z4533,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5511,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6490 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z317,Z3774,Z317,Z317⟩,⟨Z1166,(R Z4961 u12 12),Z1166,Z1166⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5738,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2705 u61 61),Z6662,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z502,(R Z4094 u12 12),Z502,Z502⟩,⟨Z1354,Z5097,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z7165,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z724,Z4228,Z724,Z724⟩,⟨(R u93 Z1485 93),Z5241,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6276,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3297 124),(R Z7642 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z7681 u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4334,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5284,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6386,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 Z175 84),Z3596,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1057 29),Z4604,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1762,Z5554,Z1762,Z1762⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3866,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u56 Z1216 56),(R Z4993 u12 12),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1951,Z5966,Z1951,Z1951⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6706 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z544,Z4138,Z544,Z544⟩,⟨Z1406,Z5131,Z1406,Z1406⟩,⟨Z2180,Z6146,Z2180,Z2180⟩,⟨Z3044,Z7338,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3430,Z7725,(R u1 Z38 1)⟩,⟨Z926,Z4422,Z926,Z926⟩,⟨(R u29 Z1557 29),Z5432,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6428,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,(R Z4907 u12 12),Z1117,Z1117⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨Z2575,Z6572,Z2575,Z2575⟩⟩,⟨⟨Z406,(R Z3899 u12 12),Z406,Z406⟩,⟨(R u29 Z1267 29),(R Z5023 u12 12),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2010 103),Z6006,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2835 u120 120),Z6830,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z564,Z4170,Z564,Z564⟩,⟨(R u84 Z1444 84),Z5172,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2225 108),Z6194,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3093 124),Z7501,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R Z7765 u64 64),(R u65 Z71 65)⟩,⟨Z988,Z4495,Z988,Z988⟩,⟨(R u93 Z1595 93),Z5466,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6464,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z3735,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1145,(R Z4928 u12 12),Z1145,Z1145⟩,⟨(R u108 Z1855 108),Z5708,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2614 113),Z6608,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4071 u12 12),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1327,Z5066,Z1327,Z1327⟩,⟨(R u56 Z2042 56),Z6050,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2908 49),Z6874,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4208,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5223,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6246,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7545 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,(R Z7811 u64 64),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),Z4550,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5520,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6498,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3799,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1172,(R Z4968 u12 12),Z1172,Z1172⟩,⟨Z1924,Z5760,Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R Z6672 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z507,(R Z4101 u12 12),Z507,Z507⟩,⟨Z1358,Z5104,Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6092,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,Z7233,Z3012,Z3012⟩⟩,⟨⟨(R Z771 u80 80),Z4235,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z5249,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6288,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z7647,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R Z7687 u64 64),(R u65 Z25 65)⟩,⟨Z883,Z4347,Z883,Z883⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5298,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2336 45),(R Z6400 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3618,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1082 93),Z4655,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5576,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),Z6548,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3875,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u84 Z1232 84),(R Z5002 u12 12),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨(R u56 Z2792 56),Z6766,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z548,Z4144,Z548,Z548⟩,⟨Z1410,Z5139,Z1410,Z1410⟩,⟨Z2205,Z6154,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7356,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z7733,(R u1 Z43 1)⟩,⟨Z953,Z4443,Z953,Z953⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6436,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z265,Z3675,Z265,Z265⟩,⟨Z1121,(R Z4911 u12 12),Z1121,Z1121⟩,⟨Z1837,Z5646,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4052 u12 12),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),(R Z5037 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z6012,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2846 56),Z6839,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u108 Z601 108),Z4187,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5182,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7506,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7771,(R u1 Z90 1)⟩,⟨(R u84 Z1019 84),Z4517,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u16 Z1623 16),Z5476,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u108 Z2478 108),Z6474,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u72 Z289 72),Z3756,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1151,(R Z4936 u12 12),Z1151,Z1151⟩,⟨(R u108 Z1859 108),Z5716,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2626,Z6616,Z2626,Z2626⟩⟩,⟨⟨Z491,(R Z4078 u12 12),Z491,Z491⟩,⟨Z1333,Z5088,Z1333,Z1333⟩,⟨(R u103 Z2057 103),Z6062,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2946,(R Z6880 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z683 16),Z4214,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1473 29),Z5228,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6256,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3242,(R Z7577 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7835,(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z4567,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1723,Z5527,Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3826,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1190,(R Z4973 u12 12),Z1190,Z1190⟩,⟨Z1934,Z5797,Z1934,Z1934⟩,⟨(R u62 Z2743 62),Z6680,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z511,(R Z4118 u12 12),Z511,Z511⟩,⟨Z1363,Z5109,Z1363,Z1363⟩,⟨Z2156,Z6114,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z7245,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨(R u93 Z1493 93),Z5259,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z7655,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,(R Z7666 u64 64),(R u1 Z5 1)⟩,⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4323,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1498 93),Z5270,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3583,(R Z7848 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),Z4588,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1736,Z5537,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3848,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1198,(R Z4981 u12 12),Z1198,Z1198⟩,⟨Z1943,Z5846,Z1943,Z1943⟩,⟨Z2770,(R Z6688 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z533 u12 12),Z4124,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1375,Z5117,Z1375,Z1375⟩,⟨(R Z2162 u44 44),Z6128,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3031 124),Z7280,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,(R Z7696 u64 64),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),Z4378,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),Z5420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6410,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3641,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1101,Z4691,Z1101,Z1101⟩,⟨Z1815,Z5598,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z6558,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3880,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u72 Z1241 72),(R Z5011 u12 12),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨(R u103 Z2827 103),Z6809,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z556,Z4155,Z556,Z556⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5148,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2215,Z6172,Z2215,Z2215⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7372,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z7742,(R u65 Z64 65)⟩,⟨(R Z960 u20 20),Z4452,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1582 93),Z5454,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6450,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3710,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1136,(R Z4920 u12 12),Z1136,Z1136⟩,⟨Z1847,Z5662,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6593,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z466,(R Z4063 u12 12),Z466,Z466⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨(R u103 Z2025 103),Z6022,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2856 56),Z6848,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z618,Z4198,Z618,Z618⟩,⟨(R u84 Z1453 84),Z5212,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2273 108),Z6218,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7523,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z7803,(R u1 Z101 1)⟩,⟨(R u84 Z1024 84),Z4527,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1657 u80 80),Z5502,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2496 49),Z6484,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z298,Z3763,Z298,Z298⟩,⟨Z1161,(R Z4957 u12 12),Z1161,Z1161⟩,⟨(R u45 Z1879 45),Z5732,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6656,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z499,(R Z4086 u12 12),Z499,Z499⟩,⟨Z1348,Z5093,Z1348,Z1348⟩,⟨(R u72 Z2069 72),Z6078,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2970 u60 60),(R Z7030 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4220,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1480 29),Z5236,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2302 45),Z6270,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3261,(R Z7626 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7678,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4328,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5278,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6378,Z2329,Z2329⟩⟩,⟨⟨(R u72 Z172 72),Z3591,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u29 Z1050 29),Z4600,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1759,Z5546,Z1759,Z1759⟩,⟨(R u49 Z2524 49),(R Z6532 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3855,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1203,(R Z4990 u12 12),Z1203,Z1203⟩,⟨Z1948,Z5960,Z1948,Z1948⟩,⟨(R Z2783 u120 120),(R Z6698 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,⟨Z1386,Z5126,Z1386,Z1386⟩,⟨(R u108 Z2176 108),Z6136,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3035 124),(R Z7291 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z7706,Z35⟩,⟨(R u84 Z923 84),Z4402,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2381 u126 126),Z6418,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3651,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1112,Z4708,Z1112,Z1112⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z6566 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3884,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u29 Z1260 29),(R Z5016 u12 12),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2004 103),Z5996,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2831,Z6824,Z2831,Z2831⟩⟩,⟨⟨Z561,Z4166,Z561,Z561⟩,⟨(R u84 Z1441 84),Z5159,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2222 108),Z6186,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7391 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3472,Z7760,(R u65 Z68 65)⟩,⟨(R u84 Z972 84),Z4487,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1592 93),Z5459,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6458,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z281,Z3722,Z281,Z281⟩,⟨Z1142,(R Z4925 u12 12),Z1142,Z1142⟩,⟨Z1851,Z5679,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R Z6598 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z479,(R Z4067 u12 12),Z479,Z479⟩,⟨Z1321,Z5062,Z1321,Z1321⟩,⟨(R u103 Z2029 103),Z6030,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6858,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4203,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5217,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6230 u64 64),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7542,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7808,(R u65 Z115 65)⟩,⟨(R u84 Z1028 84),Z4534,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6492 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3793,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1167,(R Z4965 u12 12),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5742,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z503,(R Z4095 u12 12),Z503,Z503⟩,⟨Z1355,Z5101,Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6086,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),(R Z7166 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4231,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6278,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3300,Z7643,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7683,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4335,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5292,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6388,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3613,Z176,Z176⟩,⟨(R u93 Z1070 93),Z4619,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z5558,Z1763,Z1763⟩,⟨(R u49 Z2529 49),Z6538,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3868,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u84 Z1228 84),(R Z4996 u12 12),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1961,Z5968,Z1961,Z1961⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z545,Z4139,Z545,Z545⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨Z3051,(R Z7342 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7726 u64 64),(R u1 Z39 1)⟩,⟨Z927,Z4427,Z927,Z927⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6430,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1118,(R Z4908 u12 12),Z1118,Z1118⟩,⟨Z1830,Z5616,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6578,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3922,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R Z5024 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2011 103),Z6008,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2841 56),Z6833,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z593,Z4171,Z593,Z593⟩,⟨Z1445,Z5173,Z1445,Z1445⟩,⟨Z2230,Z6198,Z2230,Z2230⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7502,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z7766,Z87⟩,⟨(R u84 Z1016 84),Z4496,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R u108 Z2467 108),Z6470,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u72 Z286 72),Z3737,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1146,(R Z4930 u12 12),Z1146,Z1146⟩,⟨Z1856,Z5710,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6610,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z486,(R Z4074 u12 12),Z486,Z486⟩,⟨Z1329,Z5067,Z1329,Z1329⟩,⟨(R u56 Z2044 56),Z6054,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2921 113),Z6875,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4210,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z5224,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6248,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7558,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R Z7817 u64 64),(R u65 Z125 65)⟩,⟨(R u84 Z1032 84),Z4551,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5521,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3800,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1180,(R Z4969 u12 12),Z1180,Z1180⟩,⟨Z1925,Z5769,Z1925,Z1925⟩,⟨Z2731,Z6674,Z2731,Z2731⟩⟩,⟨⟨Z508,(R Z4102 u12 12),Z508,Z508⟩,⟨Z1359,Z5105,Z1359,Z1359⟩,⟨Z2133,(R Z6100 u64 64),Z2133,Z2133⟩,⟨Z3018,Z7238,Z3018,Z3018⟩⟩,⟨⟨(R Z772 u80 80),Z4236,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z5252,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R Z6292 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7651 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,Z7688,(R u65 Z26 65)⟩,⟨Z900,Z4350,Z900,Z900⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5302,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6401,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u84 Z181 84),Z3619,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),Z4656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6550,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3876,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R Z5003 u12 12),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z1967,Z5980,Z1967,Z1967⟩,⟨(R u56 Z2794 56),Z6770,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z550,Z4146,Z550,Z550⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u124 Z3082 124),Z7359,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,Z7735,(R u1 Z44 1)⟩,⟨Z954,Z4444,Z954,Z954⟩,⟨(R u29 Z1568 29),Z5442,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6440,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z266,Z3677,Z266,Z266⟩,⟨Z1125,(R Z4912 u12 12),Z1125,Z1125⟩,⟨(R Z1840 u44 44),Z5654,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2587 49),Z6586,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4054 u12 12),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R Z5041 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2019 103),Z6014,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2847 56),Z6840,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u108 Z606 108),Z4188,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 Z1449 124),Z5186,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2269 108),Z6210,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3100 124),Z7507,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7775 u64 64),(R u1 Z91 1)⟩,⟨(R u84 Z1020 84),Z4518,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1628 u64 64),Z5480,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2485 u80 80),Z6476,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z290,Z3758,Z290,Z290⟩,⟨Z1154,(R Z4952 u12 12),Z1154,Z1154⟩,⟨(R u108 Z1862 108),Z5718,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2628,Z6620,Z2628,Z2628⟩⟩,⟨⟨Z492,(R Z4079 u12 12),Z492,Z492⟩,⟨Z1335,Z5089,Z1335,Z1335⟩,⟨(R u103 Z2058 103),Z6065,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u62 Z2952 62),Z6951,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z696,Z4215,Z696,Z696⟩,⟨(R u29 Z1474 29),Z5229,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2290 108),Z6258,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3245,Z7606,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R Z7836 u64 64),(R u65 Z129 65)⟩,⟨(R u84 Z1036 84),Z4568,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1724,Z5531,Z1724,Z1724⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3827,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1193,(R Z4974 u12 12),Z1193,Z1193⟩,⟨Z1935,Z5801,Z1935,Z1935⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6681,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z512,(R Z4119 u12 12),Z512,Z512⟩,⟨Z1364,Z5110,Z1364,Z1364⟩,⟨(R Z2157 u44 44),Z6118,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3026 124),(R Z7247 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4314,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1494 93),Z5262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6356,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7659 u64 64),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,Z7673,(R u1 Z7 1)⟩,⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4325,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1499 93),Z5271,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6368,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3585,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1041 84),Z4595,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1749,Z5541,Z1749,Z1749⟩,⟨(R u113 Z2521 113),Z6524,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3849,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1199,(R Z4982 u12 12),Z1199,Z1199⟩,⟨Z1945,Z5856,Z1945,Z1945⟩,⟨Z2779,Z6692,Z2779,Z2779⟩⟩,⟨⟨(R Z536 u12 12),Z4130,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1380,Z5118,Z1380,Z1380⟩,⟨(R u108 Z2164 108),Z6130,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3032 124),Z7284,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3403,Z7699,(R u65 Z31 65)⟩,⟨(R u84 Z920 84),Z4380,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1532 93),Z5421,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6412,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3642,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1107,Z4692,Z1107,Z1107⟩,⟨Z1818,Z5599,Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6560,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3881,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R Z5012 u12 12),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z1974,Z5990,Z1974,Z1974⟩,⟨Z2828,Z6819,Z2828,Z2828⟩⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5152,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u108 Z2217 108),Z6178,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3087 124),(R Z7376 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3469,Z7743,(R u65 Z65 65)⟩,⟨(R u84 Z967 84),Z4471,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1583 93),Z5455,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6452,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3716,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1137,(R Z4922 u12 12),Z1137,Z1137⟩,⟨Z1848,Z5667,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6594,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z469,(R Z4064 u12 12),Z469,Z469⟩,⟨Z1311,Z5059,Z1311,Z1311⟩,⟨(R u103 Z2026 103),Z6024,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2859 56),Z6850,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4199,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5213,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6220,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7531,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,Z7804,(R u1 Z102 1)⟩,⟨(R u84 Z1025 84),Z4528,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1658 u80 80),Z5509,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2497 49),Z6486,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,⟨Z1164,(R Z4959 u12 12),Z1164,Z1164⟩,⟨(R u45 Z1880 45),Z5733,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6658,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z500,(R Z4087 u12 12),Z500,Z500⟩,⟨Z1350,Z5095,Z1350,Z1350⟩,⟨(R u72 Z2071 72),Z6080,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2975 124),Z7087,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4226,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5237,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2303 45),Z6272,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,Z7628,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7679,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4331,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5279,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6380,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3594,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u29 Z1051 29),Z4602,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,Z5552,Z1760,Z1760⟩,⟨(R u49 Z2525 49),Z6533,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3857,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 Z1205 56),(R Z4991 u12 12),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1949,Z5962,Z1949,Z1949⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6700 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨(R u108 Z2177 108),Z6138,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3038,Z7312,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,Z7707,(R u1 Z36 1)⟩,⟨(R u84 Z924 84),Z4403,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6420,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,(R Z4904 u12 12),Z1114,Z1114⟩,⟨Z1824,Z5607,Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R Z6568 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3885,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u29 Z1261 29),(R Z5020 u12 12),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2008 103),Z5998,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2832 103),(R Z6828 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z562,Z4167,Z562,Z562⟩,⟨Z1442,Z5160,Z1442,Z1442⟩,⟨(R u108 Z2223 108),Z6188,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3091 124),(R Z7394 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3475,Z7761,(R u65 Z69 65)⟩,⟨Z979,Z4492,Z979,Z979⟩,⟨(R u93 Z1593 93),Z5463,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6460,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3724,Z283,Z283⟩,⟨Z1143,(R Z4926 u12 12),Z1143,Z1143⟩,⟨(R u108 Z1852 108),Z5693,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2612 113),(R Z6600 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4068 u12 12),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1322,Z5063,Z1322,Z1322⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6862 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4206,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1458 124),Z5221,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6232 u64 64),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3211,Z7543,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,Z7809,(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),Z4535,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6494,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3794,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1169,(R Z4966 u12 12),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5746,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6666,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z504,(R Z4096 u12 12),Z504,Z504⟩,⟨Z1356,Z5102,Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6088,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2997 u126 126),Z7207,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z732 16),Z4232,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1487 93),Z5247,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6280,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3309 124),Z7644,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z7684 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4336,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5293,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2334 45),Z6392,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3614,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1076 93),Z4620,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6540,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3873,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1229,(R Z4997 u12 12),Z1229,Z1229⟩,⟨Z1962,Z5974,Z1962,Z1962⟩,⟨(R u56 Z2789 56),(R Z6712 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,⟨Z1408,Z5137,Z1408,Z1408⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,⟨(R u124 Z3079 124),(R Z7352 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R Z7729 u64 64),(R u1 Z41 1)⟩,⟨Z934,Z4428,Z934,Z934⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6432,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1119,(R Z4909 u12 12),Z1119,Z1119⟩,⟨Z1831,Z5620,Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z429,(R Z4050 u12 12),Z429,Z429⟩,⟨(R u93 Z1286 93),(R Z5028 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2013 103),Z6009,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2843 56),Z6836,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u108 Z595 108),Z4172,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u124 Z1446 124),Z5177,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2233,Z6200,Z2233,Z2233⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7503,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R Z7768 u64 64),Z88⟩,⟨(R u84 Z1017 84),Z4511,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u16 Z1612 16),Z5472,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u108 Z2472 108),Z6472,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u72 Z287 72),Z3738,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1147,(R Z4931 u12 12),Z1147,Z1147⟩,⟨Z1857,Z5711,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,(R Z4075 u12 12),Z488,Z488⟩,⟨Z1330,Z5068,Z1330,Z1330⟩,⟨(R u56 Z2047 56),Z6056,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),Z6876,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,Z4211,Z671,Z671⟩,⟨(R u29 Z1470 29),Z5225,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2286 108),Z6252,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7559,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7833,(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),Z4554,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5522,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6502,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3801,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1181,(R Z4970 u12 12),Z1181,Z1181⟩,⟨Z1928,Z5773,Z1928,Z1928⟩,⟨Z2734,Z6676,Z2734,Z2734⟩⟩,⟨⟨Z509,(R Z4103 u12 12),Z509,Z509⟩,⟨Z1360,Z5106,Z1360,Z1360⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨Z3019,Z7239,Z3019,Z3019⟩⟩,⟨⟨(R Z773 u80 80),Z4250,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z5253,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7652,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,Z7691,(R u65 Z27 65)⟩,⟨Z901,Z4351,Z901,Z901⟩,⟨(R u93 Z1527 93),Z5306,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6402,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3620,Z182,Z182⟩,⟨Z1091,Z4671,Z1091,Z1091⟩,⟨(R u103 Z1796 103),Z5592,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),Z6552,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3877,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1235 72),(R Z5005 u12 12),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u56 Z2796 56),Z6773,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z551,Z4147,Z551,Z551⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨(R Z2210 u44 44),Z6160,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3083 124),(R Z7361 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,Z7736,(R u1 Z45 1)⟩,⟨(R Z957 u20 20),Z4447,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1569 29),Z5443,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z6442,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z267,Z3691,Z267,Z267⟩,⟨Z1128,(R Z4914 u12 12),Z1128,Z1128⟩,⟨(R Z1842 u44 44),Z5656,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,(R Z4055 u12 12),Z455,Z455⟩,⟨Z1304,(R Z5042 u12 12),Z1304,Z1304⟩,⟨(R u103 Z2022 103),Z6016,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2850 56),Z6842,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u108 Z607 108),Z4194,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u84 Z1450 84),Z5208,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2270 108),Z6212,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7508,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7789,(R u1 Z92 1)⟩,⟨(R u84 Z1021 84),Z4519,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1653 u80 80),Z5489,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),Z6478,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨Z1155,(R Z4954 u12 12),Z1155,Z1155⟩,⟨(R u108 Z1864 108),Z5719,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2640 56),Z6624,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z496,(R Z4080 u12 12),Z496,Z496⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6066,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u62 Z2953 62),Z6971,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z715,Z4216,Z715,Z715⟩,⟨(R u29 Z1475 29),Z5230,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6260,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3246,Z7607,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,Z7844,(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),Z4571,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1729,Z5533,Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z6514,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3829,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1195,(R Z4978 u12 12),Z1195,Z1195⟩,⟨Z1936,Z5802,Z1936,Z1936⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6682,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z524,(R Z4120 u12 12),Z524,Z524⟩,⟨Z1368,Z5114,Z1368,Z1368⟩,⟨(R Z2158 u44 44),Z6120,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3028 124),Z7254,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4316,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1495 93),Z5263,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6360,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,Z7661,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,Z7674,(R u1 Z8 1)⟩,⟨Z830,Z4326,Z830,Z830⟩,⟨Z1500,Z5272,Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6370,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3586,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1042,Z4596,Z1042,Z1042⟩,⟨Z1751,Z5542,Z1751,Z1751⟩,⟨Z2522,Z6528,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z341 103),Z3850,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1200,(R Z4985 u12 12),Z1200,Z1200⟩,⟨Z1946,Z5954,Z1946,Z1946⟩,⟨(R (R Z2781 u120 120) u126 126),Z6694,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z537 u12 12),Z4131,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1381,Z5120,Z1381,Z1381⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨(R u124 Z3033 124),Z7285,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7702,(R u65 Z32 65)⟩,⟨(R u84 Z921 84),Z4384,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1534 93),Z5422,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6414,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3645,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z1819,Z5601,Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z6561,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3882,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1254,(R Z5014 u12 12),Z1254,Z1254⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨(R u103 Z2829 103),Z6820,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z559,Z4162,Z559,Z559⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5156,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u108 Z2219 108),Z6180,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7387 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,(R Z7747 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),Z4476,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1590 93),Z5457,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6454,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3718,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1139,(R Z4923 u12 12),Z1139,Z1139⟩,⟨(R u108 Z1849 108),Z5671,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z476,(R Z4065 u12 12),Z476,Z476⟩,⟨Z1315,Z5060,Z1315,Z1315⟩,⟨(R u103 Z2027 103),(R Z6026 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6855 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4200,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1455 124),Z5215,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6224,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7540,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z7806,(R u1 Z103 1)⟩,⟨(R u84 Z1026 84),Z4531,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5510,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6488,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z314,Z3773,Z314,Z314⟩,⟨Z1165,(R Z4960 u12 12),Z1165,Z1165⟩,⟨(R Z1894 u39 39),Z5737,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),Z6660,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,(R Z4088 u12 12),Z501,Z501⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),Z7147,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z722,Z4227,Z722,Z722⟩,⟨(R u93 Z1484 93),Z5238,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z6274,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3296 124),Z7638,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,Z7680,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4332,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5280,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3595,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1056 29),Z4603,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1761,Z5553,Z1761,Z1761⟩,⟨(R u49 Z2526 49),Z6534,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3861,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 Z1210 56),(R Z4992 u12 12),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1950,Z5964,Z1950,Z1950⟩,⟨(R Z2785 u126 126),Z6704,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,⟨Z1403,Z5129,Z1403,Z1403⟩,⟨(R u108 Z2178 108),Z6140,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3043,Z7323,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3428,Z7718,(R u1 Z37 1)⟩,⟨(R u84 Z925 84),Z4404,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1556 29),Z5430,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6426,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1116,(R Z4906 u12 12),Z1116,Z1116⟩,⟨Z1825,Z5608,Z1825,Z1825⟩,⟨Z2574,Z6570,Z2574,Z2574⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3886,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u29 Z1266 29),(R Z5022 u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2009 103),Z6000,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2833 103),Z6829,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z563,Z4168,Z563,Z563⟩,⟨(R u124 Z1443 124),Z5164,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2224 108),Z6192,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7493,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7762 u64 64),(R u65 Z70 65)⟩,⟨Z980,Z4494,Z980,Z980⟩,⟨(R u93 Z1594 93),Z5464,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2444 16),Z6462,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u72 Z284 72),Z3733,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1144,(R Z4927 u12 12),Z1144,Z1144⟩,⟨(R u108 Z1853 108),Z5701,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4070 u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1323,Z5064,Z1323,Z1323⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6869,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4207,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5222,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2283 108),Z6244,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7544,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7810,(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),Z4536,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6496,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3797,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1170,(R Z4967 u12 12),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5756,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6668,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z506,(R Z4099 u12 12),Z506,Z506⟩,⟨Z1357,Z5103,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6090,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z7227,Z2999,Z2999⟩⟩,⟨⟨Z750,Z4234,Z750,Z750⟩,⟨(R u93 Z1488 93),Z5248,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6284,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7646,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R Z7686 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4343,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5297,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6396,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3615,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u93 Z1077 93),Z4651,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u39 39),Z5572,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),Z6546,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3874,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1230 72),(R Z5001 u12 12),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1963,Z5976,Z1963,Z1963⟩,⟨(R u56 Z2791 56),(R Z6730 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z547,Z4143,Z547,Z547⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨(R u124 Z3080 124),Z7354,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R Z7731 u64 64),(R u1 Z42 1)⟩,⟨Z936,Z4435,Z936,Z936⟩,⟨(R u29 Z1566 29),Z5436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6434,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z257,Z3674,Z257,Z257⟩,⟨Z1120,(R Z4910 u12 12),Z1120,Z1120⟩,⟨Z1834,Z5633,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6582,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4051 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R Z5036 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),Z6010,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2844 56),(R Z6838 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u108 Z600 108),Z4186,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u84 Z1447 84),Z5178,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2235,Z6202,Z2235,Z2235⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7504,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z7770,(R u1 Z89 1)⟩,⟨(R u84 Z1018 84),Z4516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u16 Z1618 16),Z5474,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u108 Z2473 108),Z6473,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u72 Z288 72),Z3739,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1148,(R Z4932 u12 12),Z1148,Z1148⟩,⟨(R u108 Z1858 108),Z5712,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2617 113),Z6614,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z489,(R Z4077 u12 12),Z489,Z489⟩,⟨Z1332,Z5072,Z1332,Z1332⟩,⟨(R (R Z2052 u8 8) u39 39),Z6060,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2942,(R Z6877 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z682 16),Z4212,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1471 29),Z5226,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6254,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R Z3237 u61 61),(R Z7560 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,Z7834,(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z4556,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6504,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3823,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1183,(R Z4972 u12 12),Z1183,Z1183⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,⟨(R u56 Z2737 56),Z6678,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z510,(R Z4104 u12 12),Z510,Z510⟩,⟨Z1362,Z5108,Z1362,Z1362⟩,⟨Z2145,Z6108,Z2145,Z2145⟩,⟨(R Z3021 u60 60),Z7242,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4251,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1492 93),Z5258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6353,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z7654,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z7692,(R u65 Z28 65)⟩,⟨(R Z904 u20 20),Z4352,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),Z5418,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6404,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u84 Z183 84),Z3633,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1095,Z4675,Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5593,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),Z6554,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3878,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u84 Z1238 84),(R Z5006 u12 12),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1971,Z5984,Z1971,Z1971⟩,⟨Z2802,Z6794,Z2802,Z2802⟩⟩,⟨⟨Z554,Z4148,Z554,Z554⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R Z2211 u44 44),Z6164,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7364,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z7738,(R u65 Z62 65)⟩,⟨(R Z958 u20 20),Z4450,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1580 93),Z5448,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6444,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3707,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1133,(R Z4915 u12 12),Z1133,Z1133⟩,⟨Z1845,Z5657,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,(R Z4056 u12 12),Z459,Z459⟩,⟨Z1307,(R Z5046 u12 12),Z1307,Z1307⟩,⟨(R u103 Z2023 103),Z6018,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2852 56),Z6843,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u108 Z611 108),Z4195,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1451,Z5209,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6214,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7511 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R Z7790 u64 64),(R u1 Z99 1)⟩,⟨(R u84 Z1022 84),Z4520,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1655 u80 80),Z5493,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6480,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z292,Z3761,Z292,Z292⟩,⟨Z1158,(R Z4955 u12 12),Z1158,Z1158⟩,⟨Z1867,Z5720,Z1867,Z1867⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6628 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z497,(R Z4083 u12 12),Z497,Z497⟩,⟨Z1344,Z5091,Z1344,Z1344⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6070,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u62 Z2964 62),Z7011,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4218,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),Z5234,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6262,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,(R Z7611 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,Z3581,(R Z7845 u64 64),Z141⟩,⟨(R u84 Z1038 84),Z4572,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1730,Z5535,Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z6516,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3830,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1196,(R Z4979 u12 12),Z1196,Z1196⟩,⟨Z1937,Z5806,Z1937,Z1937⟩,⟨(R u56 Z2750 56),Z6684,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,⟨Z1369,Z5115,Z1369,Z1369⟩,⟨(R Z2159 u44 44),Z6122,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3029 124),Z7262,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4318,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1496 93),Z5267,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7662,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38119 ok38119)
