import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 1818774) (lf 7822104113566684741648) (lf 1818774) (lf 1818774)) (node (lf 16980091061) (lf 100067638165556) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351))) (node (node (lf 40134926016521) (lf 3195235) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 918817891967893528) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1130481580922486792) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 9445795892225754628108) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956871) (lf 900827138058944536) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 95667980976156) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 1130533258909286422) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975260759) (lf 9445777891021384646692) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136316053) (lf 1008905279020490804) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 17046683688) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 1130531063778312272) (lf 2056413) (lf 2056413)) (node (lf 17249067261) (lf 108864805060676) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 6641602564839673528336) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7822338321638029361206) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 3309941) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90671650296583557193433100) (lf 8264925054926368129048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053954476615417994) (lf 1130534357481406472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 9445480644649884631060) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957261) (lf 10469531676) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 112160655638556) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130512369261789222) (lf 14430134419) (lf 14430134419)) (node (lf 16577896681) (lf 9445561719338782097446) (lf 16577896681) (lf 16577896681))) (node (node (lf 118207768879251) (lf 1008916274136809539) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813353) (lf 7896026213243641315372) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369933) (lf 1130538761970434152) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 134153707094086) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 7822239221555506102288) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 8265105225299742343240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888517) (lf 3473791) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 9298077831044803428376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1130537656284774412) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 107762206408726) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114910844559497) (lf 548904) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337364) (lf 810742494416699432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 1130534360165761072) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040507) (lf 9445795906519405789222) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 14228676692) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9371909854331165917228) (lf 12416622745) (lf 12416622745)) (node (lf 794719) (lf 81372987424776) (lf 794719) (lf 794719)) (node (lf 3277079) (lf 140753327095916) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3473751) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663433) (lf 9371954874934276915216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 9371954912317672259668) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 7674674273965792755724) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 954842291477438480) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 1008892084880736284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449698319) (lf 1130538755930636302) (lf 7449698319) (lf 7449698319)) (node (lf 13724936101522781798484) (lf 9445525689442251440164) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 11544059948) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1008906378532012072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 1130533261996294212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345000124) (lf 9445777897618454413360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828746454143238280) (lf 1144037459110920259) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 8265060175009817395246) (lf 2056371) (lf 2056371)) (node (lf 141302345490641) (lf 7231871349203642138632) (lf 141302345490641) (lf 141302345490641)) (lf 3227943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 6641530507245635469328) (lf 6509797401) (lf 6509797401)) (node (lf 4228309039) (lf 9371864822732938641460) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 9445561702846107680776) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3228009) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 6641602569237720039448) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 1130493675550572552) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 8781397854696597929998) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 10939990040) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 9297969746852769595420) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 1130504672546062372) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826975031351) (lf 9445804912619148918820) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136283269) (lf 1135006070465912884) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 7527055302971760164908) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1130538760359821392) (lf 1728715) (lf 1728715)) (node (lf 17249067233) (lf 8560226106682844512324) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 94567664025616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9298077847537477845046) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 140746616209416) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 8264952076524132401176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 1130484879725854732) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 8707691946493453205524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398537) (lf 1144000075715338268) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929043885775664726162) (lf 8265096193911231774748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158293) (lf 1130533259983028262) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577798329) (lf 114360350015526) (lf 16577798329) (lf 16577798329))) (node (node (lf 100615582834823) (lf 954875276826345539) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405154423445291048) (lf 7896107278036934131756) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305037) (lf 1130538762373087342) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 127557308317776) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 109960827043856) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 139651399532616) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 1597475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 8265105198911463276568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1130493675953225742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630382) (lf 6494001601647080685604) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 936845489248256136) (lf 139646432993320) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101716973740181) (lf 1008900880973791272) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 1130511270958104632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 8707691961886615994416) (lf 2056435) (lf 2056435))) (node (node (lf 1677893641) (lf 1144030866671910996) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 139649520484396) (lf 516147) (lf 516147)) (node (lf 1040479) (lf 6124994647185017716744) (lf 1040479) (lf 1040479)) (node (lf 3440925) (lf 9445804952201567518828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 702645107438092312) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 123159664394326) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 107761535320076) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 9664225296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403519221903) (lf 6641602571436743295004) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054862) (lf 1130504671472320532) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662549) (lf 8781478931584518651940) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840614172431630340) (lf 1144008874291871788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 954875276826345512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 1130517868967493702) (lf 778333) (lf 778333)) (node (lf 70927023792239) (lf 108863999754296) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 8265096203806836424750) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 8707610875103090622472) (lf 140752589668572) (lf 140752589668572)) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 9371648630159615164432) (lf 303139) (lf 303139)) (node (lf 17248526521) (lf 9298122882434240004148) (lf 17248526521) (lf 17248526521)) (node (lf 1990819) (lf 7674737322161552801800) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499207) (lf 3195245) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 7895981166252251250712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 1130511267736879112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478797) (lf 8707800029585975410702) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 26939175854093) (lf 1143997876692082712) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318457409680) (lf 7896026204447548293148) (lf 97318457409680) (lf 97318457409680)) (node (lf 123159329702032) (lf 1130531060825522212) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783959) (lf 8707655927592038826022) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230218758660702340) (lf 954863182198366262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418967) (lf 9371729710346070769708) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 16375513115) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 130855037943876) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 8264925050528321617936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 9298122883533751631926) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8781713103371979554824) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577771) (lf 7896026202248525037592) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 1130504670935449612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 8707800032884510294036) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 97316511015053) (lf 109962102112296) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200348022960848916) (lf 1153059504457252902) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248886969) (lf 129753513033766) (lf 17248886969) (lf 17248886969))) (node (node (lf 14429642899) (lf 1135019264605519939) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 112161729380396) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 7674476113383164837896) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 135253889826896) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 9371864802941729341456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 117661435084876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 6789149493632830849036) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 783705504496336912) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 9371954879332323426328) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1130511268139532302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 8707610890496253411364) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 1008901980485435432) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926889492541) (lf 114361021104176) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10330428896601853558792) (lf 1135024762163740739) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417819) (lf 98967723868206) (lf 417819) (lf 417819)) (node (lf 17114587351) (lf 6789140484234552836104) (lf 17114587351) (lf 17114587351)) (lf 3211553))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 7526974227183351070744) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 138553498501216) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 8707800028486463782924) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046286980976582788) (lf 1143993478645571600) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071953480082866342) (lf 94568469331996) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5436448841) (lf 1130533258775068692) (lf 5436448841) (lf 5436448841)) (node (lf 16980549813) (lf 108862657576996) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 954858784151855150) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1008922871206674472) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 1130533262130511942) (lf 778267) (lf 778267)) (node (lf 115457101795695841518534718) (lf 9445669815625443835960) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 103364630315148) (lf 1144052856904466556) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107757) (lf 9371909855430677545006) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 7674638242969750470664) (lf 843877) (lf 843877)) (lf 3457325)))) (node (node (node (node (lf 1335431) (lf 3211577) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 1008885487810969616) (lf 1351843) (lf 1351843)) (node (lf 140750106329264) (lf 139650057355316) (lf 140750106329264) (lf 140750106329264)) (node (lf 7315726437) (lf 8707800026287440527368) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 6715398552731947221016) (lf 26941055082509) (lf 26941055082509)) (node (lf 630859) (lf 9127813128) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 6125057704176870785044) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957193) (lf 900827138327379996) (lf 1140957193) (lf 1140957193)) (node (lf 7717953587) (lf 9371765730346996776988) (lf 7717953587) (lf 7717953587)) (node (lf 5704933395) (lf 1130538757407031332) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 101166210285606) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685277846) (lf 9371756731943835041836) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321693) (lf 17181925504) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 8560226107782356140102) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 8264952072126085890064) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 139650191573046) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 8707502790911056789516) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 3359103) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511117) (lf 109961363914776) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 16845471756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735147) (lf 129752305074196) (lf 8523735147) (lf 8523735147))) (node (node (lf 114910844559503) (lf 117660831105064) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 1130517867491098672) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753999036600) (lf 8707908129171172032550) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 118209782145159) (lf 1008922871206674499) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515703) (lf 116559775957036) (lf 1515703) (lf 1515703)) (node (lf 16980353181) (lf 8707502788712033533960) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 9445795929609149972560) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 9371900831738748370960) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839069255) (lf 139651667968076) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 9445480640251838119948) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 878301992559493136) (lf 112709673787525) (lf 112709673787525)) (node (lf 91276186993368266130636814) (lf 774704900767809564) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436399631) (lf 1130531059349127182) (lf 5436399631) (lf 5436399631)) (node (lf 68727329415253) (lf 96768029491236) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 945853788350218387) (lf 954857684640227372) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 1008905279020367912) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1130517868833275972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852565098911132447113276) (lf 129754184122416) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101715094446217) (lf 15033720928) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 8657838175) (lf 9002749773083725561864) (lf 8657838175) (lf 8657838175)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 9297861658262689251352) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259970569) (lf 137997836312584) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 127552744914956) (lf 15638241481) (lf 15638241481))) (node (node (lf 3154239495) (lf 774702703288090648) (lf 3154239495) (lf 3154239495)) (node (lf 1450033) (lf 7379481341585722294300) (lf 1450033) (lf 1450033)) (node (lf 6510223377) (lf 1130493676490096662) (lf 6510223377) (lf 6510223377)) (node (lf 139104664330421) (lf 130852890460196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339658901) (lf 878301994975412276) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 15033172008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608356753915930) (lf 1153030364848939078) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678942) (lf 140749837434936) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 990895282651824268) (lf 6420151563962208682000) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548445) (lf 138550143057966) (lf 1548445) (lf 1548445)) (node (lf 1925349) (lf 9002803816279254106120) (lf 1925349) (lf 1925349)) (lf 3457327))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 1818766) (lf 8264825971336519286800) (lf 1818766) (lf 1818766)) (node (lf 12684992669) (lf 109963242962996) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887))) (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154485291) (lf 963853888912687128) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 1130484879457419272) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 9445804899425009385484) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 918817891968114712) (lf 11745239183) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 7527082315773431414812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 1130534358420930582) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975260727) (lf 8781713118765142343716) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 1144052852273938472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 1130533262801600592) (lf 1827027) (lf 1827027)) (node (lf 17249067261) (lf 8560181070686570725444) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 6715389541134645952528) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7896125297933001785398) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 130851011411976) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803498022609030) (lf 3252619) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90673421238059478307651620) (lf 95667712540696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 9445525680646158417940) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398541) (lf 13087506460) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308936883) (lf 9298077833243826683932) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 1130517866820010022) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896633) (lf 107763280150566) (lf 16577896633) (lf 16577896633))) (node (node (lf 10268893319) (lf 1008916280780783688) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 8264961094718503436332) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241755165) (lf 1130534364192292972) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 140750776959046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 8264961079325340647440) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 123158724870216) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 8559955859918876213260) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 3506559) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 116558433779736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1130538755796418572) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 108861718052886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 792713258540826760) (lf 1597480) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025196665124454420) (lf 900814488306286632) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990909030104334484) (lf 1130537658700693552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007723) (lf 9076870032243798425638) (lf 1007723) (lf 1007723))) (node (node (lf 1677910025) (lf 1135023662652096579) (lf 1677910025) (lf 1677910025)) (node (lf 1515673) (lf 123156845821996) (lf 1515673) (lf 1515673)) (node (lf 8523620447) (lf 8559955857719852957704) (lf 8523620447) (lf 8523620447)) (node (lf 3522841) (lf 140753461313646) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128487) (lf 138548129792016) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466154191170060422) (lf 138552693194836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 8560117989505461846028) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 963877532305375248) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524510351) (lf 10469310492) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449665551) (lf 1130493676355878932) (lf 7449665551) (lf 7449665551)) (node (lf 13724936101522781798452) (lf 101166076067876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46732801155093) (lf 11543273516) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 12214255656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1130534361507938372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513899808129212) (lf 9445795912016963928112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165338640520) (lf 16912769148) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056363) (lf 112161863598126) (lf 2056363) (lf 2056363)) (node (lf 141302345474257) (lf 7674593206973476683784) (lf 141302345474257) (lf 141302345474257)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 6509797393) (lf 7526974222785304559632) (lf 6509797393) (lf 6509797393)) (node (lf 8523341879) (lf 116560312827956) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869320014209030) (lf 3309929) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 6715389545532692463640) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1130494775062216712) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 7674674275065304383502) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 9371756723147742019612) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329734856) (lf 1130511269615927332) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783987) (lf 6789194543922755797030) (lf 17114783987) (lf 17114783987))) (node (node (lf 6641530511650192507012) (lf 1144013269854871604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 7895990184446622285868) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 16846225512) (lf 2056403) (lf 2056403)) (node (lf 17249050849) (lf 9445669822222513602628) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 9371720687753653223440) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9371864823832450269238) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 98966247473176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 1130493675819008012) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 8781478922788425629716) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5436219409) (lf 1144021518205829148) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 116558702215196) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 1130534359494672422) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248985321) (lf 8707800042780114944038) (lf 17248985321) (lf 17248985321))) (node (node (lf 118207768879239) (lf 1008918473160097859) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511025036863824265240) (lf 109962706092076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980386013) (lf 5460866824533992112136) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 129756331606096) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3440975) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 7822338300747308433424) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 8707601870102859120652) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 684626312694005776) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1130494775464869902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 6789149506826970382372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 936845489248239752) (lf 139651063988264) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 99517816152213) (lf 11543085096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 1130512370469748792) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 8781478938181588418608) (lf 2056427) (lf 2056427))) (node (node (lf 3825410069) (lf 14362632278) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 9372080991117006307372) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 8781325793804024987656) (lf 15101321431) (lf 15101321431)) (lf 3473693))) (node (node (node (lf 11208302727) (lf 3440987) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 6346382606463792283672) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259987013) (lf 138552827412566) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 8707745985290935238668) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046280383705464964) (lf 13087408144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 6715389547731715719196) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879407022094) (lf 1130512368053829652) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443662517) (lf 9445561718239270469668) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 1144008871808360492) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 1008918473160097832) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 13288128539) (lf 761939) (lf 761939)) (node (lf 115457138711704186634747998) (lf 114361557975096) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1946329101) (lf 17046683715) (lf 1946329101) (lf 1946329101)) (node (lf 4094074909) (lf 116559910174766) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 9002758780282980319240) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375405)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 810727101253877776) (lf 319523) (lf 319523)) (node (lf 17248526513) (lf 123157382692916) (lf 17248526513) (lf 17248526513)) (node (lf 1597603) (lf 108860778528776) (lf 1597603) (lf 1597603))) (node (node (lf 110511187370119) (lf 3244397) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1130512367248523272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478765) (lf 127552879132686) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140973577) (lf 89620666974236) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 1130533259848810532) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783927) (lf 9002803832771928522790) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957683957892) (lf 954870335600754742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 7822230229749414133804) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 16846323828) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 134153572876356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 95667175669776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 9445795890026731372552) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820592747806859) (lf 3473789) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130303739125901) (lf 8264961083723387158552) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 1130511268005314572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 9002947938064399990804) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059469) (lf 109964249595944) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 9298122869240100470812) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879316) (lf 1130504673351368752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753999134952) (lf 130853024677926) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12282159239) (lf 1144026463994478659) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974297) (lf 9298077842039919706156) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832803997) (lf 76974940848136) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 140751448047696) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 8265096187314162008080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 9371909871923351961676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 7674593209172499939340) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 810737552788455440) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060967) (lf 138548666662936) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436432455) (lf 1130512367651176462) (lf 5436432455) (lf 5436432455)) (node (lf 16577880275) (lf 9002758795676143108132) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 900814494413422636) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 11677319208) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 1130534360702631992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672658419772) (lf 8707800048277673082928) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84122774184073) (lf 1135024766928781398) (lf 84122774184073) (lf 84122774184073)) (node (lf 352283) (lf 7527091332868290822190) (lf 352283) (lf 352283)) (node (lf 1827031) (lf 90169080578056) (lf 1827031) (lf 1827031)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 7822122132363240767512) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 139653010145376) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059530792) (lf 8781587004781436207116) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1171471) (lf 1144021517400522768) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866318) (lf 9297933718055750565916) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 6510223437) (lf 1130534358286712852) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 114360215797796) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670547) (lf 11678277678) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 14227767336) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 1130534361642156102) (lf 680011) (lf 680011)) (node (lf 1153061709118619886) (lf 127555697705016) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120956816359564) (lf 5756068777307456864272) (lf 120956816359564) (lf 120956816359564)) (node (lf 8389107741) (lf 123156980039726) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 96766150443016) (lf 942183) (lf 942183)) (lf 3522861)))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 9664004112) (lf 1368227) (lf 1368227)) (node (lf 17181409464) (lf 9372080995515052818484) (lf 17181409464) (lf 17181409464)) (node (lf 7852597349) (lf 8781587002582412951560) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416805) (lf 7527055291976643887128) (lf 59926672416805) (lf 59926672416805)) (node (lf 876619) (lf 16845438984) (lf 876619) (lf 876619)) (node (lf 13429788191944845590604) (lf 6493992585651732906004) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175837705) (lf 963877533110681628) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691405331) (lf 109961632350236) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 1130500274633703462) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421687) (lf 8560118003799113007142) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256632912558071889926) (lf 1135007169977540662) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107986675685179542) (lf 7379517379178834346028) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820749) (lf 1130533264412213352) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 9002947965552190685254) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 98965710602256) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 9372080996614564446262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 9445372553860781031436) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 7822338305145354944536) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 1130531059214909452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 130851816718356) (lf 8523735087) (lf 8523735087))) (node (node (lf 97316510998665) (lf 123156241842216) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 139648446742556) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 16845766704) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753864818872) (lf 8781695105466144456742) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7896026202252887867526) (lf 14227767331) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9371900847131911159852) (lf 12416639129) (lf 12416639129)) (node (lf 9298167940976408625308) (lf 6051198663690790535176) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3457297) (lf 134155988795496) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 117657408552976) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 9372081008709192351820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 7674638245168773726220) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 900827137522073616) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169894) (lf 900805692213231644) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449747471) (lf 1130533258372415502) (lf 7449747471) (lf 7449747471)) (node (lf 64329148440629) (lf 8560081973902582349860) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1220629) (lf 963864889196724268) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 12080021544) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 13153894427) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 134152230699056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828746454143238280) (lf 15033172035) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 9297978763947629002798) (lf 1548459) (lf 1548459)) (node (lf 8657838173) (lf 9445471630853560107016) (lf 8657838173) (lf 8657838173)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 9371648634557661675544) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 2056219) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 129751768203276) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448974183116652550) (lf 783709902542848024) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 7527055294175667142684) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 1130500273559961622) (lf 53331750395977) (lf 53331750395977)) (node (lf 134705544077493) (lf 134151425392676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525703317) (lf 918833285130903604) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 1135030259721961512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 1153059506604736582) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 8707908139066776682552) (lf 2105473) (lf 2105473))) (node (node (lf 14966513807) (lf 6641512492847125954576) (lf 14966513807) (lf 14966513807)) (node (lf 2072765) (lf 139649654702126) (lf 2072765) (lf 2072765)) (node (lf 1990885) (lf 9445525674049088651272) (lf 1990885) (lf 1990885)) (lf 3522863))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 90119) (lf 90119)) (node (lf 14899396750) (lf 83572547584016) (lf 14899396750) (lf 14899396750)) (node (lf 16980091053) (lf 7822338320538517733428) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 8781478916191355863048) (lf 1892547) (lf 1892547))) (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3020251147) (lf 1008889885857480728) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614601) (lf 1130485978969063432) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 90169483231246) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 954846689523949592) (lf 11745222795) (lf 11745222795)) (node (lf 11215841098488869093392) (lf 8264952078723155656732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724066449) (lf 1130494776941264932) (lf 114912724066449) (lf 114912724066449)) (node (lf 65428660084791) (lf 9003074047650059616292) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 6715398563727063498796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 1130534362313244752) (lf 1827019) (lf 1827019)) (node (lf 17249067233) (lf 9002902928456405270596) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 7822194185559232315408) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 134149546344456) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609028) (lf 3449251) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421184014633310388236) (lf 9371729699350954491928) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710789) (lf 1130538755527983112) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 7674674278363839266836) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288473609) (lf 1134996726765027356) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9371864809538799108124) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 16845684774) (lf 1744981) (lf 1744981)) (node (lf 17249001705) (lf 9002893904764476096550) (lf 17249001705) (lf 17249001705))) (node (node (lf 12282175639) (lf 13423108168) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 100067101294636) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369885) (lf 1130537662727225452) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 100065222246416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 9371954905720602493000) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 8707529812508821061644) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 9298113859841822457880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1152998479011733516) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 114359276273686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 936828446616682632) (lf 138549404860456) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 918828887084204072) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 1130538758212337712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072827) (lf 9445804913718660546598) (lf 2072827) (lf 2072827))) (node (node (lf 3825410071) (lf 1135023667417153620) (lf 3825410071) (lf 3825410071)) (node (lf 499755) (lf 9371954890327439704108) (lf 499755) (lf 499755)) (node (lf 778327) (lf 8707529810309797806088) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 140753863966836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 139647641436176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 139652204838996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 1008885487811190800) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524477583) (lf 1134992876326158364) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407054918) (lf 1130494775867523092) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13724904574675183108148) (lf 8560118002699601379364) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465157) (lf 13087637548) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 918844280247222312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 1130537660042870852) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9335178535360133824700) (lf 107764488110136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101165338624136) (lf 16912449603) (lf 101165338624136) (lf 101165338624136)) (node (lf 137451571396778) (lf 9298077843139431333934) (lf 137451571396778) (lf 137451571396778)) (node (lf 1153045214564942032) (lf 91268592222216) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 6509764625) (lf 7822122127965194256400) (lf 6509764625) (lf 6509764625)) (node (lf 8523341871) (lf 9298113875234985246772) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209028) (lf 3342697) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 7527046284777389129752) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 1130500272620437512) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 107761669537806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 13087473688) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702673) (lf 7527091322972686172188) (lf 11879702673) (lf 11879702673)) (node (lf 114912656949392) (lf 1130512369127571492) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577880247) (lf 96768163708966) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 1144021519816441908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 8264925065921484406828) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 16846258284) (lf 2056395) (lf 2056395)) (node (lf 2105597) (lf 127556503011396) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 7527055287578597376016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 116560447045686) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 9003056017858387312648) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 9371756720948718764056) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 1130494775330652172) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 107762072190996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 82209907429028706310520840) (lf 94568939094056) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325255864371) (lf 9298113862040845713436) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1130537658029604902) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 8781587019075087368230) (lf 17248985273) (lf 17248985273))) (node (node (lf 118209782161559) (lf 13691543628) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405154423445192728) (lf 9371846803936382615596) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101304989) (lf 6493884492663606050824) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 130855843250256) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 112159850332176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167502018) (lf 9298113888429124780108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 9002749775282748817420) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 89619861667856) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349415) (lf 9298122867041077215256) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1130500273023090702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 91270471270436) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 783720897659125804) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 819750793317302312) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 16845832248) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 107763951239216) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (node (lf 516123) (lf 7527082325669036064814) (lf 516123) (lf 516123)) (node (lf 17114603743) (lf 6125057697579801018376) (lf 17114603743) (lf 17114603743)) (lf 3490077))) (node (node (node (lf 13355786375) (lf 3473755) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 6420169582758764707864) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 139652339056726) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760168) (lf 108861046964236) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7527046286980976582794) (lf 1134986279256612880) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879004368910) (lf 16845537300) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980549861) (lf 107763145932836) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190675) (lf 1144021519279570988) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796951) (lf 13690830888) (lf 31339772796951) (lf 31339772796951)) (node (lf 761931) (lf 16845946950) (lf 761931) (lf 761931)) (node (lf 115457138711704186634616894) (lf 8707800052675719594040) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663780156267462668) (lf 17047249022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668560) (lf 9445480638052814864392) (lf 140752589668560) (lf 140752589668560)) (lf 3391789)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 819734300642836496) (lf 352291) (lf 352291)) (node (lf 17248493745) (lf 9371954894725486215220) (lf 17248493745) (lf 17248493745)) (node (lf 8929278100447367282850) (lf 114358336749576) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 3260781) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 94568200896536) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249747592) (lf 1130517864806744072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429645) (lf 8781713106670514438158) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44531361898505) (lf 774708756574732316) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 100066027552796) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130534359360454692) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 9445525690541763067942) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 1008906378532118582) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 828762948696850582) (lf 8264952087519248678956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321741) (lf 16846340214) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 140750642741316) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 7527082309176361648144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 9371954895824997842998) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 9445804897225986129928) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 100065759117336) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 1130512367516958732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 9445669795834234535956) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 97316511015049) (lf 112163272884264) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 9371909845535072895004) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1130511270421233712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753999134904) (lf 134151559610406) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14429642887) (lf 1144026468625399884) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 9371864818334892130348) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 8559919828922833928200) (lf 16980353229) (lf 16980353229)) (node (lf 3260685) (lf 8707908152260916215888) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 116557896908816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 123158993305676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 8560036924712169029644) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 810727102260609040) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060943) (lf 139648178307096) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436432399) (lf 1130517865209397262) (lf 5436432399) (lf 5436432399)) (node (lf 16577880243) (lf 9445480653445977653284) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 819754091852234792) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 1130537659237564472) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658288700) (lf 8781587024572645507120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094462613) (lf 1144031966183538774) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007659) (lf 7896026214343152943150) (lf 1007659) (lf 1007659)) (node (lf 2089183) (lf 8560027915313891016712) (lf 2089183) (lf 2089183)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 7895909108658213191704) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 9372081019704308629600) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353596925313064) (lf 9002947933666353479692) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 3154255887) (lf 89620398538776) (lf 3154255887) (lf 3154255887)) (node (lf 1071953480082833550) (lf 9371720694350722990108) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448785) (lf 1130537656821645332) (lf 5436448785) (lf 5436448785)) (node (lf 16443547829) (lf 127554355527716) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283283) (lf 11677491246) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 1008923970718318632) (lf 65424767508503) (lf 65424767508503)) (node (lf 679963) (lf 1130537660177088582) (lf 679963) (lf 679963)) (node (lf 1153061709118619870) (lf 129754720993336) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 120958896808084) (lf 684626310882066448) (lf 120958896808084) (lf 120958896808084)) (node (lf 1548469) (lf 9298167915131978907694) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 8560081958509419560968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 1134986279256391696) (lf 1400995) (lf 1400995)) (node (lf 17181409456) (lf 8265042165009354391606) (lf 17181409456) (lf 17181409456)) (node (lf 7047258181) (lf 9445669789237164769288) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3195253) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 7822203197156533583896) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 1130531058946473992) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 9445471637450629873684) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361882121) (lf 1008892084880957468) (lf 44531361882121) (lf 44531361882121)) (node (lf 7717969971) (lf 7822338307344378200092) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 1130504672680280102) (lf 16309199059) (lf 16309199059)) (node (lf 9372058511608756486326) (lf 8707691956389057855526) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10268893331) (lf 1135014320695902262) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 7527091331768779194412) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369941) (lf 1130534363923857512) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 9445669823322025230406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 9297969740255699828752) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115941660810297348) (lf 112163608428616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 6789068428839538032652) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 7896125281440327368728) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1130533258238197772) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 140747421515796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114908697043081) (lf 327715) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 9372080982320913285148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 1130531061630828592) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 9445777892120896274470) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 14228414548) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 117659287601196) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 134156257230956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 123154966773776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 117661971955796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 8707655913298387664908) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 918813493921603600) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957880799342247591950) (lf 918820090991149084) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7449698375) (lf 1130534357884059662) (lf 7449698375) (lf 7449698375)) (node (lf 68727329169461) (lf 8707655926492527198244) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465171) (lf 1008900885470511148) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 900819985864507432) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 16845930564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131228) (lf 140749300564016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84122707067016) (lf 15033983072) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056381) (lf 109962840309806) (lf 2056381) (lf 2056381)) (node (lf 8657838161) (lf 6494001586253917896712) (lf 8657838161) (lf 8657838161)) (lf 3326245))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 774702701744554008) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101424440460528091144) (lf 138004682096667) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449976939) (lf 134149814779916) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 810737553325326360) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 7895990175650529263644) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 1130512368188047382) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298262528114529304756) (lf 140748495257636) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516071190661) (lf 954862082686738484) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 1144037459110920232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 13959299099) (lf 1810643) (lf 1810643)) (node (lf 70927023841377) (lf 9445777902016500924472) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1228942) (lf 6715299469142098378768) (lf 1228942) (lf 1228942)) (node (lf 12685058221) (lf 9372080992216517935150) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 7674674271766769500168) (lf 1876163) (lf 1876163)) (lf 3178801))))) (node (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 1946361873) (lf 9297843639466133225488) (lf 1946361873) (lf 1946361873)) (node (lf 16980091037) (lf 112162266251316) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 9076626821371245559816) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 10200875032) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 738665108095590408) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 9445471634152094990350) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 963853888912908312) (lf 11745222791) (lf 11745222791)) (node (lf 1369121227708629008) (lf 98966515908636) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085556881) (lf 1130500274499485732) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975162455) (lf 9445795905419894161444) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136348821) (lf 1135006073083625524) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669491) (lf 7379481350381815316524) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 1130537660848177232) (lf 2056415) (lf 2056415)) (node (lf 2105599) (lf 114362363281476) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 8264916043329066860560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 135249057988616) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 7527082313574408159256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1130481581190922252) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 101165002326036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957257) (lf 1134992876326379548) (lf 5435957257) (lf 5435957257)) (node (lf 16308953267) (lf 7896161312436369653788) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 1130531060959739942) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001657) (lf 108862791794726) (lf 17249001657) (lf 17249001657))) (node (node (lf 14429659287) (lf 13423370312) (lf 14429659287) (lf 14429659287)) (node (lf 31339638497305) (lf 9297978762848117375020) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 1130537662861443182) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 8781713137456840015942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 9297978747454954586128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 138551887888456) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 9002677717688710758412) (lf 7047274567) (lf 7047274567))) (node (node (lf 80999653353768227677749252) (lf 3211649) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 9371900836136794882072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1130485979371716622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663150) (lf 127553416003606) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 936845489248256140) (lf 138551552344104) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740197) (lf 963864884028997672) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098995421161226388) (lf 1153059505128341552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 8560118009296671146032) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301641) (lf 1144030862041055299) (lf 31337759301641) (lf 31337759301641)) (node (lf 499739) (lf 138550008840236) (lf 499739) (lf 499739)) (node (lf 8523604055) (lf 8781316786604770230280) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 8781713156148537688168) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 9372080975723843518480) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 9372081013107238862932) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9445561705045130936332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 10939924496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403519221927) (lf 1144000075715117084) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322848423588385046542) (lf 1130500273425743892) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980549875) (lf 8707691955289546227748) (lf 16980549875) (lf 16980549875))) (node (node (lf 46732801187861) (lf 1135001672419401772) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 13422362664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130538759554515012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 9002893914660080746552) (lf 2089087) (lf 2089087))) (node (node (lf 237595) (lf 16913031292) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 8560036922513145774088) (lf 123709958095056) (lf 123709958095056)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 158331553644560) (lf 85771570872336) (lf 158331553644560) (lf 158331553644560)) (node (lf 12685090993) (lf 117659824472116) (lf 12685090993) (lf 12685090993)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3457387) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772016811) (lf 7822194189957278826520) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 1130504670667014152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 1134996726496591896) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 7822239228152575868956) (lf 11879686289) (lf 11879686289)) (node (lf 123159329734800) (lf 16845668388) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783975) (lf 8560081975002093977638) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957885309074) (lf 918834384642531382) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 95669054717996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967398977738) (lf 16846274670) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 17249050849) (lf 129755526299716) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 7822203192758487072784) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9445777875628221857800) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 7822239225953552613400) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 1130500272888872972) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 108861583835156) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 107214597963816) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 9371900838335818137628) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879364) (lf 1130538757541249062) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443580601) (lf 127554489745446) (lf 16443580601) (lf 16443580601))) (node (node (lf 12282159251) (lf 13691805772) (lf 12282159251) (lf 12282159251)) (node (lf 1405154423310975000) (lf 7822338316140471222316) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832804045) (lf 6789032397843495747592) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 134154378182736) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 9298077826646756917264) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 9445471633052583362572) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 774698305241579536) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994343) (lf 123155503644696) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 1130504671069667342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 900815587817930792) (lf 134702322573461) (lf 134702322573461)) (node (lf 65427317907527) (lf 1130531062167699512) (lf 65427317907527) (lf 65427317907527)) (node (lf 70926889558125) (lf 108863462883376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3825410057) (lf 14362894422) (lf 3825410057) (lf 3825410057)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 6493992579054663139336) (lf 1843423) (lf 1843423)) (lf 3522845))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 6641530511643681980440) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 9372081014206750490710) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 114358605185036) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046286980775231620) (lf 1144003925214478352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792729753094504590) (lf 7895981168451274506268) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1712209) (lf 1130531059751780372) (lf 1712209) (lf 1712209)) (node (lf 16980549845) (lf 9002893903664964468772) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108257235091) (lf 810743594935025710) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930775) (lf 1144026463994478632) (lf 34638441930775) (lf 34638441930775)) (node (lf 761883) (lf 1130531063107223622) (lf 761883) (lf 761883)) (node (lf 115457138711704186097745982) (lf 8781587028970692018232) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386137229) (lf 1144052852273938499) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 9298122879135705120814) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 6789194527430081380360) (lf 140752589652176) (lf 140752589652176)) (lf 3440941)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 900799095143464976) (lf 417827) (lf 417827)) (node (lf 12617973936) (lf 138550545711156) (lf 12617973936) (lf 12617973936)) (node (lf 1876069) (lf 8560226073697495678984) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 9297933715856727310360) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249731208) (lf 9127026696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792429613) (lf 9445795893325266255886) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5435957263) (lf 878301993364799516) (lf 5435957263) (lf 5435957263)) (node (lf 3557187603) (lf 9297978754052024352796) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 1130537657895387172) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7674674288259443916838) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277862) (lf 98967589650476) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389402717) (lf 17180917787) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 114362497499206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 7822230214356251344912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734143692805) (lf 138550679928886) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676901) (lf 7674485122781442850828) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 3539325) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304007577765) (lf 9297978751853001097240) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1130517865075179532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 116561319460904) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 1130512369932877872) (lf 134704470319301) (lf 134704470319301)) (node (lf 135256306679992) (lf 140748629475366) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14429905047) (lf 963886881576763476) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 8265096202707324796972) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 8707493781512778776584) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 8781713142954398154832) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663461) (lf 9298113855443775946768) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8707610877302113878028) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 819744752043212816) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 9372080980121890029592) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747527) (lf 16845488142) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 6789194542823244169252) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 900818886352863272) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 1130512371275055172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672121417788) (lf 127555160834096) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462601) (lf 15033172003) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558540946620442) (lf 8264961095818015064110) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 85772107743256) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 139654889193596) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 9445669791436188024844) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154239499) (lf 774708756306296856) (lf 3154239499) (lf 3154239499)) (node (lf 1071952929991475342) (lf 6715398554930970476572) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 1153002877058244628) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 129753378816036) (lf 16443416757) (lf 16443416757))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 14362001448) (lf 65424633159703) (lf 65424633159703)) (node (lf 614427) (lf 1130538759688732742) (lf 614427) (lf 614427)) (node (lf 1153061709118554334) (lf 134152767569976) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 120958896808076) (lf 6346364587667236257808) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548461) (lf 9371954891426951331886) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 8707655911099364409352) (lf 1892581) (lf 1892581)) (lf 3408175)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1143993478645350416) (lf 1466531) (lf 1466531)) (node (lf 17181376688) (lf 109963377180726) (lf 17181376688) (lf 17181376688)) (node (lf 7047258149) (lf 127552476479496) (lf 7047258149) (lf 7047258149))) (node (node (lf 900799099506311300) (lf 3277173) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403915789) (lf 7895990173451506008088) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 6789149498030877360148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288473613) (lf 10940022812) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 7896125283639350624284) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1130511269750145062) (lf 14295916691) (lf 14295916691)) (node (lf 17249001717) (lf 8781478932684030279718) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615582834835) (lf 918844286085726280) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 7822239236948668891180) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 1130537662458789992) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 9463472261) (lf 9463472261)) (node (lf 30239321546759) (lf 7527091316375616405520) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 7674512144379207122956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 112160387203096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1130534357749841932) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 8781478923887937257494) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114910844559501) (lf 1335336) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 783720896249823272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1130533260654116912) (lf 134704470204565) (lf 134704470204565)) (node (lf 1024123) (lf 8781713119864653971494) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 14227767363) (lf 1677910037) (lf 1677910037)) (node (lf 1515701) (lf 9298122878036193493036) (lf 1515701) (lf 1515701)) (node (lf 6510338135) (lf 6789068426640514777096) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 135255768875116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061863) (lf 9298167898639304491024) (lf 31339370061863) (lf 31339370061863)) (node (lf 963880284776317062) (lf 123159530176596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 9445525676248111906828) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 918841536031588368) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 954848888546983964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5033746447) (lf 1130537656418992142) (lf 5033746447) (lf 5033746447)) (node (lf 64328208916533) (lf 9002803831672416895012) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 29139004497941) (lf 1008900880973979692) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 963870381587218472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 1130531062973005892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131196) (lf 8707908134668730171440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101165338640532) (lf 1135030259721961539) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 7822338317239982850094) (lf 1466539) (lf 1466539)) (node (lf 12987084341976450695248) (lf 6789149491433807593480) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162407))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 89464347826477860678582308) (lf 810731499300388888) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114912455614661) (lf 1130480481410842632) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742795) (lf 8707908114877520871436) (lf 7315742795) (lf 7315742795))) (node (node (lf 96216999387275) (lf 810731500307120152) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189333009) (lf 8264925057125391384604) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395921) (lf 16845553686) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 8707908128071660404772) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 963877534721294388) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 16912449576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 16846028880) (lf 1810635) (lf 1810635)) (node (lf 211114890608736) (lf 7674737355146901635140) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 14899396750) (lf 7526956208386795044880) (lf 14899396750) (lf 14899396750)) (node (lf 12685058205) (lf 7527091336166825705524) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p28779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7431084af21d941d683a8304833701040504007800e066a40ec8bb103a0f5a87fc6090d8943f61b890dca1f7086c80e50f98e320e6a87bc1d30141152e020809a8a8f151c2be854aa1eb1c642b144538856114a879c5b303e543c62fc86c4a0eb41d43ef50ef872a0f6420b47bf914e1efa875c371048d0d4e215804b21d50d261a9834907c9193e109864ea1db19f434e505185ca414286cc38507c920de165810886ef10941bb90cd21ba436441b50eb898a1142158c2e3056202bc14850e9835a078a873c70b0c29220645488810be9094e10d82528f3b1e7441850e5815204c4084508984260164327c64f2111023634186ae8117022c000808ca1c70e2c12950e1884600c421e50df8d061b12823c1d5208d20b614783e48f571eac41641ef83de064a86ec2130ca2091a86dc65920a522362ea82008fcf22343f342b985720abc1f24461842607141b882670336118412350d990e21f9286bc83721a7434c33550d58b0a131a869c8711115434615c81ef216941b616982448acb10b4240906c8ac7158c2c185649fb301e47ec50cf8a3615827eec42b1fb91f061bb87c0911b209c446866ca19b19342a8845a914742ec02d888b01121eb643887ac913300fc09790a48073084401c47c184261f023f1c2cb0d8d1f86109837304ce091c83b86728f73084c168824501f61f8445187b88f831924030824688bb10b422e44618fc622643e0436980e611821b2c36907b20d92865c5a72193172c2f3501d80f24072863c1a70ba61582862c7130ee5430e10c8049045d43060a8818a8d6b00740698fe48d631ad42fc86b0a17f22cc3f8c89b0fe142f627a8abe8fe720a43f950bb8c8e19c285cc28305bd42de31e82368a7314e42c750b58152039a859c5cf04050e1e1c383e4a16320f44578848a15f1d1c3634fdb85be1d047ed50ad904e2232855c4f518a9089e1088035053e089a854c1510321429e0548108a14b02a407550a38b0e0f92850c20b14ed055e0ab858ea12315ec848509382e6424a84fc7910bd94276084828901520b1a2f7c42b0b4e16a422a45ed8bde15ec2f6509b918a20961eb8829104942661be9097917e20464528810a12b10ac31c84550b6614fc0fa50938b6607d2848c1090405423e2e785e6a11b02a4074489d91522272845c21d0512009a844c373048d421e00c8614a10b1094032845a913f226444f5083863e0f92840c21b0cbe185283fc6c90f511f5604387d50f5722a43d5507d911220064518800a0f719bc83cc24520ef1b244425075914e1ff2839c47b08de324a6aac28705dd33d66aa833519e941c6297906f916221564528854a0db011422946d38c2a1d24369858e8877108c21d506b914e20d25aec37316b941a610882268ea71cfc3a94e5b8232049c0928e5aa0cf108c30e8475087500e619a861f007208a240bc3ab0fbe229c40b46f98df21d82832c151031903c62ea877681db03b400680f0a0c716bc22084c8a0c31d1c38587870ee91d8e1f886990ead15b62e6876289770a1c18482f2896b12d42b684ba8f2f164c2ef47638e8e1e243bb46cf8b6a1d8a0cac7450ec21d8c36786330c29063e0c7800f0329029610c80430c760d5c11a40a3814a002c051479580121e5c3ca505f8d121282232c07708c9417645c8872a0b70c247fc4465885a156c3308464a0b318bc22650578c6219ea82ac61f044d414e10d838904a5414610d865904a1413e3218672a09b1bdc39b504b809e064240cd03f103141264538884a08f05440dd47798e8e1de240dc89910354116215821900a2009a450d0450ce11e763ce88a0a08b40fc44350438c7a0144228504190e220c281fc8a90fa91f760a983e48f3f1e7c3ee503d817a02fc578445f885a117a81cc42d08c13f662169038909b3f64426503b908e22aa12ac74704aa197c3318778a073199423050378cc6094a81ac21b04a940ce2018fcaa06306140b98026a05f05bc0bf80269f9716cc7e5502d8b5e150a815c42d08c940a6216866508c9409e10d866504a940961fc841ca0470fdc20d47b391461eca449c3fb0839211e45d88468f7b22643de480b9146224a3d3c7a7101540863a28762a03f22a4416501d8cca094a42dc8bb10b54016802885aa0371f1c43a47a38f4621323f6c8af0fd9218e43e88628f431e8442f501990c621f440a484b9022229442550178b6e40561fc81f68fb720c443887da9f9b16dc7e65013900e22943e4500d8b7240323b9c7470ee54046338900f905a22a4443500d880e07da805cfff20131a0c3565007900e229445850059176200a801c28705e1400630186090d813ffe2fb85f90d813ff63d288b483130624225854a9ff722e44554ff987ee105a7fbc3bd1f9d3fd607181f69fe7087410f83e49fe30a1c1624fe38e7e3f8a3e3c8af0f8d055e0ab8200900b22bc4024fef885e10c42c74fed8a2e14ca7f5c5170aad3fa618f828707fa0f927f3c3ff02f207d27f2c1f703e60ffc0c84fe38b4a1d527f0c18103c93f7e0d282009fbb18e4229487f8fa61b2645387de8d8f1b1c30086c88ff71e9c3fd47938f2621fc2fa4fdb9fa61dba7ecc89b11813f5e0d481e29fab0b7c7e9c8c10ff3226c3fc47f591761fd27e8c151004d22b645788ac917322ec45c4fcf87ea105a7e6c0e50f9b100c0fb47a58f4a1f327e5c17b03e9) (ReplayFast.packedGroup 6 0xbc30f90aca3670a441f2468b8d160a42044c031011120661728818a22700ac02a9112a3630d5c11a51af80a2114a856d0ad010d46b616b9154a35711fc43d5139809e44e243dc04b10f546a625b91a7908221a2836c64b20d9469631891a386aa08d2313c3370c4d4686314843a8907195c241519d8c9600ac086919c8c4f189c114468d893a1a328cfc31f0731206609c8310875720641d5519d85ae021c83fd07f0489120e2418368a337199412842ad855a0f928ccc46f0cdd4046808843aa32f00d414c9068a32b00ec19a8228a32721542bc51918c7608d202ec03d08d60174114507d860a41f42f847bf8bee40e20d0c1a102b11ede03481d7014103ee318823280bb40fc44390ba800f01743db87bf000e03ea8c7c1d301354636034809e914322841084fe984a6094411a8fe90465462e31e8234a3130114244809ea30f18f41195185856a08ca8c1c06903ae026a8c0c043045d45fe01c917da07e221c3364b5f873e0e6c1b88b5ea2f7019c04d517982f20ffc2db81f4a2ef00f430f866f110e407c81f843b20d2128c1498898a2eb0ba408451558c9209a412244d1901e0df2265c4cb0afe134241bc6c9106e437400e9154906f194403286c9106e0912895c151225522be17688ae8dcf1b9c30a5167876e105a159c2b30d0e459a8b9c82110e945c63318250a2df0a3c30a516d87ea0d828b5c159004d45a629f8454a2cf02ac14851658a82064289dc4a920cd3be62ee8efc9d0b3a1477c913aa1af186486b516387b607da8b0c6190cd53be677c8e84a2bf0e140dd50eb80c243aa77cc06d1de6136c815865d1df14576443866aa2b7169c2a151598baa080a8abc88b0be145561b581baa2a7186c33850d1806e43428a8c6250879453e0cc845aa29b0b44122514b808a18bc228514987f207d28a3c32102b1451610d865f04a6009c8a1c32502b122ee45d8ee51d96098c76b46758b5e150c2c484c88ce701ac17345f18cea17c433951418b9e07fa89dd13b1de544fe442866aa27b01ac04f513b89b23bc289cc53f1fb944de036845ea263196433d51298baa081288fc49f01651f963cd87e4a23718ac33d50fd80be0b443248244a1a7187433750d18956419a866c61b0ce941ee0658026a0f31e4420f50558f0a17b27fac5ad03e522ee45d8edb04be3b3a45dc26704f23b22173c2e7115f197c12847bd8c3219b2004c7bd001122a6395841e88c3192423047b980be1ee23f0c6490fc1228e23988a2914f192483d48a58c32447a44dc64920f1223e32490d29107192488d487d80b2229a12ac21b04a921ee215913090e3019c894486f826243421bbc06506ed21b621290cc90d7019487e4211842241523b1c73f0ec51be63a286f8831316bc0c448298b6e3fd23acc73f0eb1089610882248453084411441ed83ce07b221cc423087110fe211843e88b7109422d4245842609123b8c7410ee11db63a0876c8ed71d043b547558e7e1d523abc73f0ead1dbe3a0876e8f9f20a43e747c390521f0a411c87d1045215e43e887a908721f442b482790fa210a3d7c8270f5d1e6e438879a8d03226c34048419136210241cc89b10711eee44d87ba900f229440347e9914a1fa2410c8af10411e664578798907b22bc41e48679176219a406c8bb10191ec645487b08d03223c34045f5910617d22bcc86b0af121a6436857890cf219c2bc482390de15e2410c8690af10f5e41083d6903f208c1eb4799903e0f5a004c79900111e6e3cd8008a26b182435650dd80ca43721b4c42d06d142de10c90b6844f188c113505f885e417a367c7450d9d00e61398038a0b310ac82c505380ea414a899c65920ad0a4610e82908eeb1d1c3ba47778e8e1dda128c21b04a1093e10d824e894310bc2504237843208da11ac219046908c610c823084670864119424d84360932227c42b089d115621584548d1b1d2c34647618e8a1d823afc7450ebd1d763a2875c88c710b42314329843e0ca2291c4310a4508be10c822e8ecb1d143b24fe387e63f8a228c42b08a11136215844ca06f01d481b455b8cc2156a86dc07521b50ac610e82b0a0a301c482840f18e8e03c2813c079204d410e2159042a2631304228512f804e1814128512d833a009a895c0fd004d091e324821320ee091a164c06b04360b9412842c385860f6c16447198e321cda894c1350135449e3309038a24b0074073507b84c641ea824c65d20711f7e32387df209242ea1a9c63506a5448e32f86c0a24301ac871511f84f219ba875c26721d520d62be855c8fbf084c21287df106a091c22d836b0a9a06ea83cc2630426413c1699078a1a7098c339507b84260b4c83d4831a1a620c288ec65b0d06185242fc57910be155a88dc2670c9e41de83b8670a233026c0068108a06f086c1c990368717086c1c58663049d1ad62db86b4a1c7086c8714853915e214a29ec079205114e629e8538887b108c21e51178426091a875c2130c9243aa158c6870561445632d90dea2270434043501d84364072836c21320d944462bc885f90be2294435501d87124072887c61d221b190c337510b8236021a871c66321c51a16342858ea15b1ebc856866ea21342b43d7419b83b2066a2adc42d00ee156c23151078b5e1512882c6530cf522464548890a207189429686e4914f09941b988170c9d1ede45387b6a203)) (q (ReplayFast.packedGroup 6 0x49ce3d281eca4e308c431d86370ec949be06e9016a4db0aac3f783448aeb0d044018809103a210c2ba8532a4d70fec3c6823ea4d30c347fb52678d3216843ac5265880e4082931c5cd0f0a17a2930c5a10ec51fbe40387ee854f1fb440282a6a4bf1b7492044b7893212da92ec5cb0bd50a9e15383cf0681496e42a8532a4b309241ca52578f3617d283cc3c320f14956461885724a713cc2ef525187da1b743aa524fa402155a926c4570ab9035e06b80cd004d492e2c284cca49318d42295247a0320df2922d0970ed9490e0c08544a4830fb48f98754a47f197c127451f8a3e056291ec25b1e1d48ee4568754a4730f0c20b52378786106a15dd00d0b720aec810523587ee0c2420e52338a36157a918c0db201948be11d837aa45b036c0f8522b82ba17b2914c49909d1489e0c08362a44b01c401351f98bf647e2911c3c3083d48863c8921f8a1a17b290ec2e124371fe44095219916a215c2ef52178f0e107290ac3b9082d484e2e78fde903f0c5411d881f0ff20b6a14bc7410e120c5414b52118772106a907c3fb047d48362e48499234d05763c8815ca00b1aec3b7415d82ba0fdc80251f3a00e0d028f7c6bb16a5469e3b7884d09d1426e1ef82c0a027146c2a0415d8f2205720c3c18703e940168f7841c918f1a6459c415d82ba213e1fa8823877e106a3e5c6f10ec11dfe41188c28b472154297415d82ba14563c784b18b5605921a1c6ef0ec10a5e84d8770847f0c3420e41658b9e17a20aed1f30a0e1424427815d02ca309c6038c5718b20c541f4873f08161e444638343047e200c40488070f4a22c42e78285189616743ac85e90b5a2c840f3877f103a0a5c0f643438dae1b7462585a7050a160c2e585410a8a013c22885fb0bee18bc38e8732847f0fa411f83411642056c2d6914882cb0574427849902ca305c63b85c906862ce42d683f903ee04fc3c8841c868747cc61b840b0e820fa428484ef03ce07a42d180c50f96318c2d384b1096e12cc21983430f8a07b40ad85430a2a160c28d88210bd231ac45e877b108b1c243b643438b4e079c8f98c3708161d041f4831510ce207428a82950a8615040ad86d703da404c1a144b18b4e079c1f491f3186e0c54283850910762114433881d0f9e145414181ed17f2056c0af830d15a615142a1863910f6114404a81030285059624c815d109e13bc39f85a10d320fc42588c190b92401458381e7018a12dc41d88451082219c3e788b30a2a07b43ac85290dae302c2d38164a00b213c34c85a109324012258c3f10d32168424c91f30a1213bc8d387cb09621d644598841096e031459592098f221fce2e7828489630fc424c86d70fe60c3483c839f24122c5459585a70f2217a42588ae30b0620fc1118545100e056c18a833ca4130fc434c85a1018a12dc42288410f9e22cc0f6876302be1dec1e1920915851fce36b83f10d3216843f9828316022fac3c880c52413169c142858302c91fce1f886990b421264904920d018a12dc42287cf0fe607b419d82a8a41b2c542048b00a41312642e792091656482e3c88284a4130fc434c85a10e7e079c06284b71076211440e87cf066607b2258c6990b4212dc25880c508662cac901c5a7050a160c2a051a78d321684802c4ef0b5a0fe40fb80b5027e12dc42088b30ec61dec20e49bb8b9617a20b2c5410a8a10cc0ad9203096905760b285cd0f121dd437f8767109e141c8f985090bae13bc3888285200a12648d38c63185a26fc4dd8b2b181605745b951a78932166c3e58c03160e305c607843503ce1cfc34c85c50a2e469c25847cb8b360fa43e586990dba1d6445988b510821e942589207086a2c6a3e5c59b188e2ce421a80c5240e1f2c259520787d2166c062920582ce07b2802cc27187a2c846038c5718a20c5422c85c5118e312c36e8517047e40142a948c787422db23cac10321651dfe0b38c4b050b169c2f4423f87de0cfc1118b6c82cb1e242d683f903ee04fc20e415d84460e8434c85a107d20c5406284b7107620fc4228841101a201c3f988b3067a0aa43b1816502ba0f2c142877f06f6231c11f8794a4071f2c0f651ed82060bca427c507176247cc27791ec8ff71fec42751ed974a2e5c5a583a1062a12642e782030402040c0798197171e102411d837910261e8c8f6856d0f121dd435b84e90b8a1c445de51ed979247b42e484e88f9721043e5520190c6230a413c827116947fe06d81f6a3fb0a2c35551fb83d63ab28fcc6090d5547de1d88fcea3eb013411751f3a3de47c61dc9078a3df04e485951ed971e1aec5e44e659b6e392c1388e64a3d718c411851e9846208bc2fb800b04a1479e2d681f6a3cb01dc22f51e3876e106a8f0c629232d477e31891dd808608ca1d5c627066e0eaa7e8c06f1fa1476e3288244a3b3054c19451d78ba608028eac1190115474e16f87f9103d474604387ad111642ea8e7c5cd0ee941260399048a2a314b48a8486b8f4621a240bc86b06e2205a457c071115d47363248670a397011c0f781931fe641ea87fc60321fd47260248232a38f18ec11851c588f617c28d7c63d235d469602691a4a387174c10151c1801608d2368c6d1065107be02381ee86bb013431d835d046946fe2798acea37b21742a951bb8096113a8dcc61f232d46de31e805108a946d604391578f5a455a856c64708e6) (ReplayFast.packedGroup 6 0x376c12e8e2ea74b03d417042558baa09529d1c1a703bd4e8637b818106c94e7e7f78194a73b1adc37f934aa73715f42af50058b9240129ccc06700de07729cbc57d0b12133a9cac21f26d1492e2bd924aa7271d2c14583e4845b0ff411686f506c144b60d1912ca723019c04f538f81e645629c6c19d0a3d46360f2918d03bd4dce0839372a69349844139348a71708841af5389845642329c3c20301524d629c2c07504a14e0e2ea8fdea70316ec2c7537f815e4d629bec1710306009a9a8c5af26a14d262d0869926914dee12982f6a6f306d41005377893e4d6212ac25500e24562878c5f721e14dd614083e4a2df0f7c1ed916ea6e70414013537182da009a9b7c20102ae06ea3cec79d22a14db61b08363009a08ca9b5c9dd13b218529b4c321004d4d162d78441268a15029b3c171004d4d7e178935f05e54d9614682f6a6bb07d49ae81f6a2df3fcc8b783e4a6c7012407d5361809242d29afc07104a54d7602380eaa6b707dc0fa804721490c8e19183e4a6b30804101834780de0422156c3fd068e0ab29abc04b08a94d5600e81baa6a701ac12653518882131a9a7d337261e03c29a6c34707c94d2e2ea87788d7f1afc30a53418b664d029a4c0bf096f13d425b534785161a328c2c0492309061e1ff8186a68b162426353438302151a221c4430c7d4c16220854684971854386824b072d1b6636c88808e1b1c3438b8614a33b0ffc0fa5131891a44c2314c64926090176314805ca333191c8cc446180be4672030c06108c11ad600686b4a66316fc7f552ef8c86458296cc61b25dd41be1f6906ea35b13cc96c4f998b923e62042c02d01090aee20282baa15b09d48565175827245d28afc059235945360aa915e8e87017c8a646818e861a02422c40b10894ca62009330a5c701b499451a1807a46828edc06523b54a4e31d92e2a4a3167492851ff87f64a4a8a8c03b22a143f620191fe830f16cc0c3486f84c643f2436c04710dd018e031886ca6570fe47e543818c6e0e021a7c34f265545a631c9168a30f01448c3528b87f64a2a965c5b92595452e245914aa16f014485b511d8eee44743ba534183ea07dc0549030908b171c422533f8dee151299ec0db251d07e62c081f8a67732e42c74009814e00cc0045339861e107299bc5d50ee94cd62bd858324871bdc9215333834a0e52998c6f10ebd4aae1fd92aaa44b0bc417980a924494cbe1fe909b06c114e6027853924914cb62db81f68d531aa436750e78e1e439a1c0c049057a08da1bfc38107920dfa968c5c50a2e4b442aa532b82a61b428aac05922a94ca6242930aa2d3013c8b45327807a18a421e532580d205440e981baa64719743605077801640e2122d07704894c8606f86aaa63f00f43149068a10f006c84351958c5246524f9c9f313f6058450449f382ce058c4f9531d89464c6e30e843aa63311fc98bc4bf20854c560249314a61b0134986510380a24c3244fc89f0dc91e763ce9102a62b18dc15e8232a627123c04f531180864c32987c65b0d894c3615b928ca36318ec8d8530b827a4c2601f809e8fab1f548345307a36208d41aa8544a60b1864134866ea60316941f98756a33701e48cd502980f240a2975d0e30ac141d68dc92eb060905a6169907520d900260048168a3c300f4314930123c12d5631a804509122d52981c78d08394c063ed843aa237196488d52ff813219ea837c16320dd4bf602081dea5f70afc35852f98ca61b02856c05b215946e613791b8a5ef013c860445b80b6116a97ac68321014bce215842d09254bc630086aea5df19143384b55897e11420e0c48d0cf504461b98b54810b015c0e080848193029c08880c8a5db221c23385f0a3a3016c30c827b08e64742814d01d21c615848144897912e410421d52eba07e1ffa183c801060d4ba602c906ca5cf0b540888304a25f086c89748a184de2282972c26f22fa084237cc5b108021be2971c35704614b8631a86330a814b7e3a586890b1d4b768068047257106d60d881b5004d4b6e2e1874103ce166441052d98b2a12da7ccc28301ea3e620dbc5d3036e080296bc4970922195c81552d5834a07f2969c5d3034e07fa968c4e7259f1e8c43052cd8ba6069c1004f9985fa0f1620686bb1fb50aae0d981fc854b0aac1e282a49f1314442654e179f12385c2368f98a0df167436e875920de3fb2965c4070ec149962dc9264a57316e495c52c982f20d92803cdd71dfe09a47684345a00e0d12963c63b046d4b1638885d10ee94b0e0bd90f2a51f0ffc94747638b2a48643b152c18a2e219a95fc8bf0ed94af606e900ca5771e2c2f652b9880e07d295bc407201a130c36752b581ba07ca945c5ab25153f5635d8fd50ee14ace331824ea56302d40f852af85f61fba956c6dd06814aae1e192a98f1a106a953c5a90a194a961fc92a387861e4420d52a1878649d294fc3fb20414a761fc877b246d4a6e2d69262a5330fd41de841aa52f01c4126525ba4b622c294ac807067d4a4e3c1841aa5230c3420b528f82f207c2946c63704651fee16f87fb09d1499e1f792070dba1f3c45b9266a5171e3c810528985f21072943c6d523b14a161fa841aa507425c3b85281903a1fac15147ef87d20c541d08223067a1fbc155527f8c6e08c293ec23b05b149ee1fc9210a4f30cbc0f652778b4e26ea93ac3f90835))) (q (q (ReplayFast.packedGroup 6 0x102c38486eb212e48ba643c3eb190d12de25b90b12875399e95c816b28ba4b52643c59f24090aee126935300ea076a0f0c1e105760f0c6434e498b621502643c3fb08350aee1fd8acf040e106c20e8b37073e0d6417c92cb24ca0aec95c900d18261b5c3478bc302b602d4a3483e924d92c4e2db817728bd2c167e982dc95c31bdc91342a5a17e0a92542ca85040e2b82554caa9040e2c1257fcaff040e2a823f7cb13040e2aca0f0c1e107ee48dc3f741ab8356019c0f147ef83c248d41fb8acf040e106c59b8c8718e20e7c5f993c107ee2de41f683b9186608ec18a93a910061fbc0fb81f10b66056c9568c5e8fdf27744ec80e101a21fbc436c5d326f11fbe5f98c33073e2b3c634837b8d7642620f0c7ef25421fbc5e193ef16f231c40858b37259a02ec94c8c691826088c91b83d907b6488c188840f28c630cc20583a1062a1c247339429117a203c375837b06fa1adc11c819705ee21b4724822f23ea0782436c86d216a42ae01f81da8fdf2b3c1038b3707f2106c3f78c87877e304a3f7cacf040e2cdc63894030216409418883f9281a321c80b80b508360e7c5e193ef16f21d0419582232186376c93d8c3308161fba643c10b0d62501c855850f1c311fbe18a822306560fe41f885b7202e07d4861815b190e32243f7833d0e9e200c6ec881d069e4dd2a19d433065151be15d9024a8db102c37553a9881a4ea2a34d46916f151ae8e3927f218642dc8fa940ea8d3088c5e15467a38e49fc3af542987d21fb44029429054951962878ef2a8c74ccc17292d4a87b0feca1e546187f60d0aa2fc0e303e5517696e9372a8af06940ef51f3a3e6515a369c6610da54dde2c293769fdb058c7f6545b85060fa43cc54598d7650eaa2bc3ed0eb10d061d18340a8ab4ae496e81908ea722b43a987ed0f320cc4151545398e2501ea038bc28d531014354542b880a0f927cdc4591f351fde2d784cf0fee1332379c6f32855514631b86aaa89f1b44a26c01d002e0422a25c44b00a51fde22085108ae30e8c1be42df85be1fec3fb85710f3151261938396867f0c5419f509988161bac384819921314a0e20592830705511e2a185450de61142a22c6070c1a1b049fe54438c0e183436052418dba16740b19240a8830e8c19e46eb8b8e1baa7fecffd24a150fe9f0869ca87b1e341dc8418868716c41a1542d879e0c4ca16543b893213d4274543998e61aec5f9543783323b6aa1ac32507311f9621287e4a52b1a9487343d7a52a0f5a352c5b50d4950ce80082f68ebb03c417491588d4b1a94376875c8dcf16d436787610d3e1a9437346578cae1852a18c3d907314496377875c83df011c89281ee8fcb01943f291daa85f1c4c345c7870ee90bae175868aa85b0e5c11c82daa1df06948774edb88161c2484c884487974b540d28edb26650b86318823485bb0b841e582dca857112431f41e180860782a14c74f067d509e379873aa84b146c8634e679cce430c775518b80a2462aa11c06702115086007801701354f760249190a7834f049ee8b50a83f1c343e5c43108561502200c4010f9550760269064a8370124023835ea55310041ac841a8d7f10041df92a88d7b1af435f541986c601341b05417802a002c07554158042004c07354138b621d92a08c03f2279503e2d784cf0b121522a06d3c9020e01a40fe540b8af6080c44c81e4a8134fec021835e896b12d44139260a6cb181432d9365004d37b61338deca80f1a6462a5405851a034c88f5403959e01f45bc462d8c6218b41b2502d888240b292cc1b324b1500631986aca7ff01d417a53fd843a086c17853fb86be4fac11953f9a17e0aa29fbc6ad099d1bd631b86ac8dd71c243b8424b863e1bd4375824a905b1d2c41653f58c021ab29f9c1b3035e009a9f8d3ed00ea0bba191c74906454fbe5bc830117854fb617982ef0cbe094a9cfc00b02110d661ac92ca8d1702bc34553678b7249949cf868301e11ad60c383ff0b6e45e441486b526ce46728e4d3eb23920d7a121d261217e090a9f5c35f0c760d8a92bc07703753f562e48fd4848702fc34c82a48483090c1209256a7d30a0c15053e78f0e4eaa2b9c5c5108e216c2abc4e90ae6155a9f2c78725314f8e2d784c6a47b09cc7874edba77e0e626e6cddf1b9a09cc6f3436d86da2072764c58b0b02150a1acc3592571373e6e78edb247a37d26e7cdcf04d209d476451a78b92469a9f0c80b11114e7e3a2933701e2175432d939ea7bf37ec78a825b1dc1373e6e7825d1bb91b0e32f86c2a7bb0bfc5f953db8b0a034405953d984ee09ec1308f1aa7af38bc1378dda9c2311ac70853d5863e0e529e9c20100de080a9e8c3fd030603840f853c981364f2402081f0a79f22ac9e6c8b910894f2e85381fca79300fc04d53c7a78a323c13c8c9ca78b3234699827d1a794f0e6998d1b04ca32329e0c2ff16f14e9e01f809c855b4e9c6f641f987fa0ab415a835503f14efe331807104a14ef603390a6a777148c2c7434b86960f929dcc32107c9427686f909ca233019c88c53b5881a4ed29dbcf211bda09c476a53b58d7617249d28fd30ee14ece11d83a51bbd4ec629192dea56701a40dd437f90220dfa90ed21d245d48fe91f92b30ee54ebe0358252a75b119c33853ab8e264cda9d4c7f5274b1aec9d2513f8f2644fa813d2b3204e093403a8562a74f) (ReplayFast.packedGroup 6 0x3dd47e29171074e2afc54a8ab9044613ec7795171980e300c27d8faa9f8b48146094fc1811e45c47bbcef71eea09647984229883e08a47ad87db0276132a7adc1e3206e3d667ac8dd71c0609646f44f599eb209c41328ed09eb33b9c12d8f1c9e6f132c09d841e9e6b0fdc9514efb8b5e15042c493e3027e133a73ec5af0a813646187836e8fb7050420f469d8c5a1a7433f479f82ba18ac31887290e421c94316867f04d609c412c94890c2e1c443a8cf5d0e9e3d6a388c65500d645c4317862b0cf217ec39487210e4a4e341868309099607bc288469d84e2522221fc06b22e20c3421f467f9df61d3c77e462d9ef21d3c7bb46179e6e1d3c79a443f8cf21ca421bd03706db4bf489e42299dee3dd4114825904d652247988f5901464e340a084ca84533bdc1388f7482bb18bc31586310cf217ec39487210caa1c94a43815d04525214283902303de028c21b948883df521428385a924064a644dd85e906da161495084cf290207bc98581e4886f522c5b3436f87ee10621b6d26324221c7214ac0df061e0b0a114c7250e421ca433c86310c5618bca43815d0c2e2de421f8b7304520a547e242298e4a1c84315862f290e1ca433c863102ba2d9ca46843709461bfc3be8b810e261c445b18b7704520a5636e928516b508a628b85bf0b2e1cfc31586310c2e3ef46c88efb1eee1d4411487d710160dbc299885110ce0db433f82950d390dbe0ad83350c5a2d6a1b6c85b26620dbc1b642298a2e4654114931f0a660c5414a885110b620741b79330887f523425185250b5e15042c493e3099e39f43ed8fbd1df600f421f88330f3e4c7c14d8f5b027e14423edc74f1dee1f6c7ba4e7d9dfa3f147bc87db807a189c3ed843e82bb05745b38b6d16f213eca468e7d1f823bf47e28f791f661a6419b85131696487c5ad4e7d96ce2de427d932f0d321d3c2578b4b1f5e39f41fb8513027e1062997c50b1f55487e187932e82bb427c0ae921ea91b3e4c7ca874f1f1d522e543807f143552267108e290e9e3892a43c7210c561c943af8b7ea027169c80954858b5243542f2475f87f61d7aa30c78f0ec15046006800b012e4872342d2e10d561d2c342529f862a50da892c78d253d1a7e3c091250d3e4cda9fec78d28c1496e1118ef2a383166450750efa4a21b7492d424f849e09342fb91c08d4f0edc8774405880a1a9a9c6c13b28214dc60b7938ca00b1034802533987ee4ce23efc0650fbd207e204881e906f01bc41b5225a7fa4892153c3e9054d0a5e205829696bf065c5af512b80de44aa223c6f7088e4dc42a254839c1a11d470f50f587e21d520d6c1ad21e94e861e093a0834305b40d05481802a002c0734f0f8cca1852262c4c51e1d51fe81b855ca7b34f6470f82631bc9118e2fb8462a8fb1a64738547b80b21f82a3cc01d001e03aaa0dc21928f14e261fe82c127120b129fdc5b90ec94f166e783511a7a32341348d1a9bbf377c9e2509b815e0f92190c00f064205d49fd422b81d208ac84d941aa78f11e47c34ddfa78e09dc13d8d4e9bbb377c6ee5475a8ea3e342368f9ea8f308741605477a8ea38342358e12a8eb11cc23c8f80a8e7165c2c989c4a8e318dc35941a18a420682534c20d041629a29ecc26104f63cba922cdad089d396e2058e01a48a0e0a6f3c5990b2a164c58e4dad87fe060c02581f095ff2bfc72d8121025636b26efd3d91bce098c13c8dde9bcf4f646f3825f1c014e561ff939506c60d8410c937ca8bf16dc26340d981b2009a9eac63723b9068619081a0a6e305d401353578b2e16642c98b2ca69b011c9b8516b9f2e3ea42398e149e1f18d49ab4ee580824dc40504ecf83b2075c8b54df580da010c04f4dd580864e421a8c351269937366ea8ecf1bea097413a8dcc9d9f375413e82671b9937d66e882691d9537566ea8df504b209c46e64df59e36096c7004dd59dca3b3c1328dd49bdf37bc6fa825d04ea37926facdd304d23b326f7cef51c3e096c7974ddd9bde3c2c787827d1bb937be9ea8df504ce37ba9eac26904ca3d1a9b4c06f00e24f52996c3ff1fe64da41f24f3385aa0b4479940dd81ba4cb2a2ec26323b548be204922ea8b3165c2ca8593189950a67798fa904ba3ca2a01c5bf0aa54d5600a9354a7df16cc87e51258b6244929cfc2fb273d4f063f78204a7531fb4151539f85060b6a9bcd18724fe4d9e86184caa43b40bc0f2520596f20e9c56742b985724092858c31528b542760d482490735425e86191f503e13ad62d981f69cc342dc11b8637098d1fbe0fc83e483c31fbc0f090249be316cc2a14db18506474a1c8c747080e3fcc9b3438da7564b140dd41f9872248120f0c1e1266e03c432d85d50fde042c1fc841b22b24f4c3ae82b9216207e484e42b9a66e0fe420d85d504020e349e9915901e21d1c90283e505d60ae40f892c5208d2bfe72d8db1023e37c2554caa90242049c6d74aa99cc204646fe4a85866a3ad23f7d09703c20fdc20d9235083a0be41cf83b907860efc55487ef15fe2a1418a840904764cdc07891590dfe1adc079921ca6eb00349cf52b383ae080294ad421256549b6021809a8ddb0ca41f246a78d4e1bb43af52278926144234fc69f252948160aa86d58daa0ca285fc75d2445425e0f090970216488c858c75d0621425e59b8207159d07860f08c729fa7172407a94588dd7)) (q (ReplayFast.packedGroup 6 0x36146b4904919a9350e30c861b1b4a361c98c8d7499f71d2c3a38f7899cf192402c8d35006218748078d430ce21874443888b203e1eb487091510112149467381bd009a0d540c88151038633ea807c61d0e921d141ab863b0dfa149421e900f2399442633791090d3946ae1498f670c7a016469e865d1b3a4bf465d91ab1b0204a40b452fd9ece19746ce829300b234f408d81688caf1d2c3a4842d0cad4a16251926380920ad4910c1312149228e0e788a2a43f073c04451138e9616342c385811ace355c21686d28fbf00ac23991cd1146222c0de87ad0fbe444c0378cd6839b073467652058c32228a901c02b005a32a28edc2d317b94656257843aa2db348c68f8d21263234a287bc74b0e8a43da888c74b22171d1c99151019ada35746c7865d1ecd43de15b86f4811311e404450cd9b1611cc64d5085993635b42368d5c9f83357423a8d7e9f2b34746a98f9520d93ef67de846f08ea355a7decd6908d635627d1cd6d08d635723fec3050ffa2004364888923b619b430d8d2c9f2b352c0328d1c9ef319743654f678e961d2410c842b0c7a185279bc2cb0d9522963a58747114a352488793231aa52296216874b0e92086445286150c821974869904f1ac53cc66d1910f1ac1229631b863b114a19248668d2c914b22948a98da49e4b191c3248d209df336345aa8d7e9ddf349469d886f19ad21fe8d78503236d1d0e32882570e8621fc98f4ea587f65182726c26300ca0912714ce6d08d639a2710c05f04c60b441224df394c61a645264de387f207c26d9c3552185091632482449b63173c1004d9186ae4f7244bc069008243da0a7c14f1f451f6e23386178102185a3cfd3b704ca09646ed414f9c5211b47ca4009829e00223a8c02b04c2442a388c2b5230d1a7602c8261010d19fe15a93628c5b44442ac46178caa19ea280c4091b6113ee3289084887f12bc01b8897220110de39487251ef10dbe22c8e1286db0cec75241ef8b5217a20aec5af099d020ea348c12810318bc31586310cf21ca439087250ebe05740f7808314c6311c040836d01462b4c6ff83a7074a305c8b68c3686db07bc390862b0e4a1d7c39486790c6218bc0ae808306da0dbc9508b3914c6082c9098c7086df30dc1d0843e86db07bc390862b0e4a1d7c33c815d0e5218c431780831dc64a6460b8223178e0fdc1b7830906da48445fc8f19047630da1b6d03706da078a114c2591bc5020e3af8c471b221d7c9158bc718e208a46318fbd18ae13ec04187db1f823bcc94c8223182d020e3af922b18e208a46318fbd18ae13ec6c88bc7086e2b4c0418e211c1a37fc6e98e15095e09ac6d9813f1be508a63af8d91178e08a421b8ad3010637fc1d3843fa50a305a21bd28503c6305c2ad82231de2374c2368eec84531d7c9158c711b222f1c3ed82292532305c1118ef91de508a63ed875f15a6107c09d84cb250a315c60b8435074e3d920f7c15d0c5618c439487210caa1c94114869d03de18b433f825904d6185c0358251061a1d420f7c7250e421ca433c86310c560574114869d01461e7c72681ef0e4a1c8439486790c6218ac317815d04521a743888437086a028c94c8a4d180e10fc1b790791762465428982230a023bca21bc0a31dde3d9c12c84371e4910fe39287210e5218c433c862b02ba08a434e80a30c5a19fc12c843f0c2d1c4639287210e5218c433c862b0c5e05741148e4d0d3a028c94c81ef0e9e1b7451d8711180e1a6421a84fd172e3e2c79885128e231e7c11441ef8e4a1c8439486790c6218ac317815d0452393434e8711014607bc94c86dd18051c463ed8d9117561a6479b8c3c83df1c9432a87210e5217ec33c86310c5618bc0ae82290d3a028c0f791950f3e144c3888fae83df1a7405192031e6207ba901cc3d0d32408c5d54e4d8452057431586310e521c843928e4d0d393ef677d841e9c9b08a40ae862f0c5618c433c85ff0bfa1ca439087251c9a3ef47e08ac30c5a0e941d38c2d181645b618f916c9f83151c02080a1002e107c09d928503163ad61fc8eb49f7b1f6c047841f061e04d409d84cb1eee151c817857f01660f6c20d457f8b1215fc2a04f7797721a646254e4d8452057431886790e521c8439280a325323ddc9508fbd18163934727c30906dd39365958a5517723f0411180bb1c9a1d3c7274fbd8cf2028c31787210a8e05fc0e9939103f93dde39487251e6b106c20f83f7062108a63948725204608a2798cf35014508a611487290e4a4a12388c711149213ec52647118a0213fc61e42298e4a1c8439486790c6218ac317815d04521c4479891711f793cc631787210e4a480c317872102ba18ac31886790e4a3cc48ca8f770b5e15042c4851127c53dde2898f76a32b078452e4f779eee45c61118ef69eef2ec45d58a2909fe020470c4f318c5e1c842a3815d0c5618c433c8729008244f47bb47118e4a1c8439486790c6218ac317815d045228ec60180810bf619543888f3101465222798c1ef24411c4639287210e5219e4318862b0c5e05741148a3b1806020420f8c130a023bdc7ba8fab2912096428980a30e223cc27decbb90dba3ef27e0d481261108a6114841e9eb72afc54a80c514ed08a61878229250a3f047ad919522e23bda8cacc031556020ca445171a2e2088c54a5171874e3dd27e0d285061a0c3c3ed85ed1f82) (ReplayFast.packedGroup 6 0x46143a8488f89ba219a380c39704ca2d72115c39d0456362a326cd270dfe0f846a7839704ca0dcc5b1422b8456363c32682bb0e961d1c36386c10596197c3808885111e347c30e866a911f193415d888f1a6219aa6a3cc9f21ee3232698c61d0c324eda380c701110718746ae4701857641ac03186c91a4a0194a2e888322aa326c0218cff1a7635340a091828457115c1ce822b0e011cce02691a28e031bfc15d87471b321da462484930e66029439c422b91b61bfc35b839d08ae1c04333864d0576161c2c58d5d0aba1874115866b110e221480f906b00c633fc03a8389208e33b48a8872d1b2508ae46d8d5d0c3a1c042fb864d05761d2c2c685870b021d142c58d4d04564c5487b86ab267634ec251803704f24042115c6ff073a1cdc15d88db1b1a4bbc2718cd7110e407c6ae861d0e0217dc3a483dd0b021d141f0835d19da3b2401d86fd0876128c2578cb9239202a409982b503ea08aa46dc39d1b1523260a080a28e03193437f839d08ae109415d85870b16362c6ae855d0c3a1c0431b863b1b1a364c33e86cd0cd6221c442888120d6084c0318d250e6e414c67f47018c3a0aec3a5858d0e92161c2c087450e8e162c10c86150e02363498a86ab2676128c01b883108751c0633e88c913da273c380913e8c9f1da44f6455193ce27b43be936a873b193c1ce88db1a6218c43a58749043219dc30a8d3b0b0e115c2c586ff0aba273c2a88cff1286098413b8d2521b63532698c8db0c9e0e74318874b0e92086433b86151b2a1ca46a68d3b04ee250a679c2652111236e33f90f70c9e18c43a58749043219dc30a801304660ad42c685870b02162c4d78d8d1aba1d46257933a8c9f0e74327875111b618c488282bb07c6185c89982f116ce2f743a38c4900f6292417f93c31a8a1cc43b48d3104c2351a3a8c39d0c62441432782bb04321d446a088db8cfe14323a8c74b0e92049450b88db04c2185432c8d2a8c9f18c4882839d00b6115c15d83dd0b023b9409c813303ee415c32c8655220235046958da9197e09843a88adb0f5207ac3648cf30c9e46947ca51019dca0aec3a3910123631aec624510182062f72772c58704050e762c38c9b073a375609b8202873b326c02182e1091a0e722b3c2f123b50e766ea80a3013e01a42c384570c6244141f1858b0c2e44cc17b83c10a1a159c33f839c99bb0f8c1ee8cdc90fb19dc30a47bf8e961d1435542bb9dca1efc7b386550cb2462c1958467235e0aec79991a51b2a326c6a68d25039e21f23dfc2bb0f7e421233fc58d0b0243dc33f84cea0e716342c084c9262a131a799c5810b164cfa772cee505761efc8668d6e9dcb1efc15d8c9b1ad311cc6b64d03a0e632542398d6899bb04f40a082c497ab227c8214b5f89ae337215dc2bb112b019c2c387e580d208121cec39d1a82138c666439d87c20e743f28d0309c6331a3f2c8951996333c3f28ce0912b225468e8d2f1a5615441ba82d517a922562718d531b521f9612f855116bd0aee3df8467057610ac2fe86051f4619ec6c542bb88ce010c04f83e30b1a0aec44a930b026e02ca15dc04308ce028404f87bf0e960f8c2c6874907ba161c2c083e10b160864013814d22022254985813723623b940ac81d7033e50249f593ed058a185415d8b551f4635b46c58d3b2676357466b8d4d1a4a194c7998037014e097c10987e4912b119c02180a10f7e16042c588952316490c8d751379ada362c2378ef8a2031efc233858d0b024c440a0813b099a410c44acd5d1ada11a46bf47bf88ce16342c087bf112a326c6fa8cef22024c440a0813b099a410c7e0510188ce225464d804300da02846fa842d07c6163410c910125c604dc05980272362068489b51b187c60f7411782350c6e0b12880c4670f7e225464d8cef1f82119c3df8895193633bc22b8219230e18f47b386f50cba400c69d91011a4a45b48d5c2d316a545b61318d3a99df010c03680a11bea195c1f182191abe461c31e918b1ece1594821933d0dea19740c080df1a4e36746778cbb22da34f417882d303d62c028b6c141113d350e32b82190c7a1bd469391871a7a09848d5489f8b1a160488187110999225699787bf08ce11ec6a1931904fa09a444a8fd91a3d225621684570e9616342c38581043201448c3863d23163d9c82191af05261bd4369832b0cba128c292916d1a3a34bc69591b121da34b444a86cd113d4c6622b82191aba461c31e8f6720860a4c37a86410cba128c9ee8d8f1ece190433680592086128c8c38293110e221444886c921da115c98c8d832206335298cd3191b194f768b68d2b0cfa50fc3de53b79ac243dc69a4d438f7e115c2338d5d231646bc37b8d428f7f4cbc23c87bf08ce11d49db8c9a969b328464583e305e232341318b4ca76f08643a4874b085a185432e86f5008637d41198293021635fc6c781370282335c69d8d2500bf098c02f81688f7f4cbc23c84670f7e01b464d5363885a0f8c2c683dd043237d497180a1028202cc1628027034208ba997cd8b0caf08643188656969b0b4c5a64307860e2222044c057038e0222984c66500f24bf624b90389e1f00c489d46f58e961d242168f0e8d37224436c869a857b1d2c3a286f50d560af42518c7f006e4c6a8e2c691000622026d2c46b22a1361e33691c51a85361630e847921c1335669c886f20da)))) (q (q (q (ReplayFast.packedGroup 6 0x1f943938d990e9e1aec5c147e5a03e18643f286cd128222023f2cd6719c2220c03990e519851efe15d8c8d0192346c1348ce68f57001430c8b5c80ab1ea432180050c32022415d8d571a6e324c02a88310576220c65a82b51b22430c6ba835522a233aa02ac0310c86186415d8d4b04fa434c443888b203e1eb4441931b196a128c9318cd300aa487a3d4c0890be635b23cec0430b0e19ce9c887e5013d17ce2c3867280f335fc002868f00ae01e4021806d090a37d409b8cdd26c6118c119407980f23572115c2d322a903262c3858b205101e66bf8057000a01e464d82bb0c3210fc17c86b70d1e1d143a3803104f6443c44388891116407c40087ad263617cc0648125045517ce15d83e307ba0b149498cc122a232a41aa91f480f30be43348ddf00f1159e16582d32336322a03cc7471702015c2b3866521f601e40db902a8acf0be435b83e305e247ba115ca1d143e1a6435d830481930be41f1810b02661a7404382f300aa466c6654057811235b2002c089057608ac6ab8d71262a18dc87b8cb51a6e00dc2b38d6f000a324c02182350656015c13c8d4b014a0d546ba839d19d5015e98a8cb5006e159c6b780571ae60aec8878887203e17ca02bc00519264f541499315196a00dc2b38d6f0c3a43dc69b82bb10be128c98d882f203e1ecc44380c919a622bc69082632399001698a8cb5006e159c6b790f71a6e0aec3a5874704f6046c002910f1ae6217c89184a31a424c6c014c7ab0d39001630e9315196a00dc15d88871116407c3d887ad005210f48ea8087052614940de800500ae031c67e81e902c250746754567a1ee34dc98a8cb50c6e0aec3a5874904321efc2b38c9302361e7469086592266185428288ea8f3b046c3a5874704c2016434e87a90d9241b497c8d728acf34dc15d83e3091a44c48828d210ace35ca115c6570456362a359c2610236016483f869c84571d2c3a3932304560af687b8d8c8457086415e86b30dea18dc7ec848504551ace2c386b31a3609a43398d468d67161c131827b191619ce2428dd51be90af615e867280530aec946845b00524c72339c2bb07c608646b08d631a6a18dc37a8d1f05e20b4c44d8b4f00b2121464842bd885a0aec3a5858d0b0e160410c82bd0ce63cc488793150c6e32fc37a86d3006e34ac4528da9201e4b646d346738c3a0aec8868d408be74c6c251885e857b221c80f861d05762d9c2428d8d0c6e217c15e84a3006210ea22dc74b0e8a51c21cec61d22a21e7480f85f322b9022646d874b0e8e21f497c86b310e212a425580891b364c5465d4089811221f43598871095630f422d93150739116e43e80890d6621c4255867281131acc43884a90956022483982b7197a498c22d4871811241cc22b82bb10e1331e3a583e30e8e1b04363865f05dd19ce3398c3d09b2191c15d8cdb16de333432f827b04f23204667912120a6338466390d700c530f6339808908ae22bc61e80491ab2346c13d8d491915356602486730112115c1348263191a3526033812f262530f6657826319592dbe66c8ccd04c6332a49ac06700861604097908d1fce49b243ec4d701121acc83982bb0e961d2410c885f1b4612a449a8d9d0c6226bc43e8c3c926b1acc26b808920e6217c6d184a908ae0aec3348871891e30f2359c08920e61d2c3a288711abe18c449a80891ab23694359868f10e2357c31880891ab241cc3a587490432194c30a8b6f196612b44d74b6f90e2357c31882190e921d2c3298615002608d411988af1a3e421c339808920e60f8c2c091851a6a0984648812f24da3f9c9c446b381122dbc6ac42b78e961d1431b82b70d6521c60448d590ce6161c26b84d91ac633444578d1f04ce09a41318d49192234d402192b310e136163658d62926b1aac6b0467385762d9c49a867296df13646684705a0d61b24212821321ba13ec38287090f262e0c3488b6e926b24d404482bb043218c46c28d590e961d2449986150ca6369626b8d629b0b18c43a58749043231ee4a1887c926b022483982bb0e961d2410c8c7b1b0a18c446d84a9126a2d926c2c08908ae0aec698c48f16cd335e6c69315267531ee044907310be363249ac93510f924f61ee858106aa0764698818f027607da46dc0891afd220e01b919490bf1d2c3a294508db3135c6d146b989ae32fa339c08908ae123a22dc4d919b50e7626c8ca6848f18ec1ae83571d921bf2115cc9f04f634fa044c2bb0b02162c1158d85073a1b5c46d8d5d1a9a36542a0808904fa099c13c8c9b1a4a34ec33186730592363c2718cd6811335346ca8c7b0c36191c39e874522a6221c442888b203e1b2483587ad1b4a02246768c9b048e34943318b7f0c36191c212874b0e8e1b046c78b810d72106649e86d916e5091e03290eb048e13ec67f836b0a9a4c921cec39d1b16220c6c2822b1dca221c80f84188113191c01890e10112116c21d85170b8a12642cd885e88330aec1ee8d5d1b2a364c31d835d19da1c7c01d843b08321d462c685870b02162c87b87509dcb191c5ae4d8584560e7422b8d8b1b2a191c3918d930b1616042a08d5d1b16187415d87271b323614676883122a1361615d87450e660d548fa86371b1a1d3c623849319ba34c6021835503b250840c84b5d857619aa370c61d0d9a19ac443901f113a361421e84390dc2471464f47519b1a) (ReplayFast.packedGroup 6 0x227c8db918b0c7a10ac3a5858d0b0e160410c86d300f1091665d8cad198651ec658410d80f61a3c2778003230e0a4c7b3810d048e350c15a849504890ad632986591b1e0adc15a84d71a6d0ad602c812905690ade26b8d20856b09840b44247800613bc44f91b700ae2f540868f670c7a10ac10c867700f61d2c2c685870b02125437a86d30c9a3682086c07b0d1e13bc2c385810cd209142f3810c848b000c31e82bb0b1a16042c59043235e2f545b384cd1bbe364408ac733220d0436334807b09de000c8c5863d230e086424a86f5021a1c440188b7909e613e45b680df143504362c380030856086431e85810e96163403d84ef0cd21254369868f231613348db8079a09a015e001863d00a216042c5930680ab1ccc2a2403180f60f8c6ef827b278900a669b800589ae3502001c00509de000c03d80570cae4c2402a80570cae000c00282bb022a00a430c80311a6a347c02c8079114e0b2c67d8d628063001402a82bb0006015c32b8115021a00a66af8d3d1a4e00c431084a9025200a421d411580aa015c32b800300f6001415d8219048a357c69380310c4212a41098059087620ac41987af022a021c1328d4f048e367c16a8d9d056e192c15a42d5885a1d2c3a487470cba3ffc30a42b799b2136c6ce42b59abe188421184ef00e60ad46ce867d0f261b346d0866125f90ad61748cfa822b015c32b8003000a13bc8398115023a33649318cba848b0154001800509de41cc15d874b0e8e18641228d1f04d218a403c888505961b2415a84ad1966461493185f719a2457c6c242b580ae195c001807b000a13bc83982bb092e2d92122c00500aa000c15d810d9e1e407c44386291a49022613486490252442202ac0551b1900ee16986b280070014277907301120f8c1ee8219000618c432b8d571926010c8ef82e1048a01546b882c5095204346b98935007504363a587490219091600180890cae324c8ef82931aae18c400284ef20e60aec10c82b7230a35c465a86210952220c417880b0e961d248768d73021b194c4d78614800702240018d6c8077136c66940038006362c01d80550e96442c6d14055800a13bc839885e8077001427790730576086401d8d61262a18dc15b845b19661bd469a82931a3e098c09182d320f900ee3218005057618743358887203e43442c685870b02162c66b40038006326c6c58d5d007601b410c86f50c7643ec332902b0e32161c2c5901d25d500ee00284a909de41cc15d803b00aa34948b686490cba18643a587470cde221c80f913b00023cdc12240559a5635041318b6c8077001425486191a4a001427790730c9200ec1338b6c8077001415d803b1062419a01dc2bb007620c415d84390a4a353449e8cec8007001415d8003193a3244321810d191a0ad463f805521a10ad600284ef20e6498c26d8c80821b00140018c910952108c64e86430c321adc347842d09de41cc15d83e30e8a0f842c582f90ace10fc5f18c7f16da315c16a82f10092377c039901d21c648941238159194a328c1aa86e10dba301a001c005085a13bc83982bb07ba160410c804300da362c30c8003021a12a421f82d5056a32e216acb6d05f21adc1f182f323362f8c16a8b6e821b0be430c806d0d6e10b41f183dd0b02043415a82f319a2466c7108d1e856b04bc054908d0136009c0b581f4821b0be434783e307ba0b1465984ad053a2ec2001cd5d021a18ec6c580050952190c30c82bb1b26000c21c8055a03e0152001c4a90846190c30c867d05764bbc443901f0d36000c89d410d9b16010c00286b709de41cc3a382190dea08cc08682b51a6a400c2548c590d762f8a086c04304660a4c30c80050576043465984ad25de4f84876410d808608cc14986430c32001415d84a921da224402ac88722c100160448d7f000a1a3c02a810d05ee35bc2f98c9c85ef195c649848d23be33743ce410d80aa35fc002808905761d2c3a485810e8a162c10c82f71aae35bc21186210c6204348d2824719d615246ba91510a5a20ac20c8615138a1d3c3988d7a8833190432986550cb235cc6bb8d210cfa1b341098792821b022420c86770112352c31880050e961d2410c8615128608643a4874b0c62185400980fb004a008484380891aae09dc1328d371a4219fc8289185225e334c65a830b095e043446f44198576415c6a583e10caa19646bb87011a410bde02a932e819301a48c74055811201546b6407984d20164122405580aa44446c7405580f234ec6bf8079019201543d48643000a326c17b901f08321d423d5c27d16cd1d46002861901120aec10c8d4d04fa19bc44286c90ea2359431d86f5222633cc68f4751857600c498d8d930c761d4220ccd7f000a01e406486430f52326c17b867d1a9a18643a2827d16fe1b5c2c585810a82250420c42f78c86186415d915c819301543d48643000a186415d87ab110e221480f86c90f7e091c06482f71922328c441915118fe1f9464142f7848e407c002861905760bdc8af8d1f1a5a220c8a88cad19ca1f9615a8db285ef001435b901f05ee091c30c82bb10e221f410982690fca455243ecd1f1996220c03990e519590bde30c82bb07c60b2c17b91551a3e220c0188cad250a4c6a438c6191a5a21c41659154848f1d243a2824690e3359466f888300e6439466047e58596190c33e87450e8e)) (q (ReplayFast.packedGroup 6 0x461c15d83e3262e21ec16280311b1600a48268003230e4c5c1f183dd0c7a21ec16288c905761eac0018f670cc60aec645826716cd00a61ee83e106c606044648d8b191e413433180291a3900c6001918b07ba0f841b18181230e4c5c1f1863d10f60b144648f670576353464d8b670cb20994692402984d22d9a002c03100f2000c7b3800500aa198c0148051220600ea014c029000601547b3865b0cc201e415d805710be11045b340578db235c202ac005005200c43348247000500ee01d8d1b04ce34ca028cd2904ce3542002c029000a000c31e85810b16029402a4029800618f4002856500521d2c21587492102363c26b8d6c805313bc00191b7113e18f40028565006219a47b383e300a20bc43338057010a00a202bc6ff0e2a015a042c0030062014431e80050aca098c1668d2080af1cf43a2874716e62e045bf8b5316ee16742e486bb081a145c6b98c7d0ee2134c3bf405189de000c8db889f0c7a00142b280311ece462c15d85870e8e162c32d855d1ada34ec6928d9500ca098c5bb87e117021c246a683b516c500ee13182791a3900c600280030062122c6c54031800a00c427780031ece462c02882bb07c246bc5ea803b00ae35bc6a586550cb235dc1cb8d2106e6307a02bc057030202840338cc705a9015e1ee83e10dee0d8a01dc003235e410c002863d0b16029408a4031800610cc2408cee800b01e4001863d000a04343998123006200ec32b8d432206366a01dc0031ece190415d8d711ade33ac98a91030ca619640168cb51a6e35cc01d8d208063048c001863d021a1ccc8c58357000a01e47b38641230e0a4c21582bb0e961d240188d711aea33ac98a91030c3600b465a811d1a6e09ec044866d1a422224445908110021eb46b9830525ce02141658cd319fa0e2494b4031821a13bc0018031113e015c8db40318432000c31e86f51a4a000c7b3918b0246086431e86f50cd200c408e8587085616043a5858d0da604341ab800500f2190415d805905ee021c3d6888b1b0d048e001800500f2461c1498f670c7a0aec10c8c9f19264c5488186570dea197463f8c8d193a322c650812304c6159c83e410d800a000c7b3863d08561d2c2c685870b020f8410c810d02d2324c64786570dea1b4c32e8c9d19160e5c6528373169905a608680050006461c1498f670c7a10ac15d874b0e9204740b486590cca42046ef8d6f1a6e35cc183904e82d3043408e80050006461c1498f67048a350c6b78d371a963484329827700b205a46b94245821a0474002807900063d9c32082bb0cd2377c15a9315048a32d469b8d4b1a4200ac35980590fc20b4c6bb865b1ae50916334811d00063d9c3209187052618f421582bb0e9616342c3858104321b4c32e8245056e0af46998d530076347215ecd2500b21f846a281691b510ad6001918705263d9c6b88d3f1a52197402c81691b45043603c82bc800b01e427780031ece115c0028bd522061b643298494800b115c27780031ece462c31e85810b16001432c8495235e04346ef835700a9043615d8b66800b000c7b3810d056a34f43298004856b0aec0018f67021a0ad403c86410e8e0d1c329865b1b36349c98a82b719761f8c3594347859a000c31e82bb0e961d2410c826109ae367463d8b66856b327432982b4821b043415a8669000601e48c582bb00b600c48ab811d010e00ac35c93150db1047603c8129023a34fc98a8cae859b135c695410d8cd201e40018f6723160aec32d810d00b600c41668d291a364c5409482b723690b36001918b0cd200c402d8f670cb601e417b8d3b057604a4166869c85ef19a4001863d057600b415b93151f7e33c43f087331aa10b3615d9156856f000c31e82bb0056480c3998244821b000c7b3865b0d6e109403c864123160cac8c382930c7a0aec39e8c9f18f232346458ca5262a084c131806518fe1f840918c8f06ae1ccc6518c830d9a4b6430d87fd110e2214166889d110241ac37186e509f61674294854f09a61a04434407980063d9c31e8219021a01e417b8419068e0adc6494347991a32741f186f50cba322c65082f104c646aa15bc003230e1a3c1f183dd00f20b1415d842b0c7a3d9c08682f70832327430c84390152323432087450e8e115c21f8c8b056e098c726865b0cde0b2c652888506ee1c1464280df068d10fe0868419000618f4215874b0e92420415a4439991a32743a5874919023884645866521020b5464944198006461c34783e307ba01e416284190872331a20cc003230e1a3c1f183dd00f20b1420c82d50873000c8c5805108560f842c582190871106600191870d1e0f8c1ee8079058a10fc20c8d72887f000c8c384811bea037c821441980f21a3c001918707c60f741628003083212048c5805108560f842c5821909b6334c21cc067025e02a404d9045225a4d340ac44198006461c82180df0f390bde00191870d1e0f8c1ee8079058a04347b3918b0cae194c15b848b229646bc06f80a303023cca16ac4d916bd01e608684ef00063d9c5ea80790916195c32982b799260ad626b8ca080f3000c277889f236e1c445ea918b08560f8c2c685810b16086403c82b5092a04d404880b3088d0ad603c8003231613bc44f91b717aa3d9c1ee858707c2015c24a8ae1209a1c5c38a926d252a019c1024247a09a462a03cc00309de) (ReplayFast.packedGroup 6 0x1c4d3809111d608d6284905481230244491801b0042081c48691590f1215b42f6917520f102462d68090814f001c4d380a711d6085e284909e814f279c10b89ed000e269c30586050d82029c216842b048a124411a85030d7626bc4bb934912ca36c4184905b21b6400a122c007134e029c246909e846b085c30586050d821e447e1421793da17244f38007134e182c30286c1014e184c2fe801b0c1e00843bd85ed091a140c28486ab135e23ac63d85a1042e08d408a923507ee04244bb8251242203d4744823b133108d67188119022612da10bc8eb135e1dec2fe801300421da435d8977246a08cc08a896501d63efc05f87291cc908567db8fa709b23a520e6c9b524c225b20a7c5cb0ab9029e05385fd0c1e1e442e785e9083616ac2d383f50dfa1cea08ac9af0d322592053c0a7213d031e00389a6814f001c4d383c3085a006c009842b0926142404d40a584de095c79740798b96157a032c14f032500ce2d685e8801315ec0fa400788ce18142fe867b014e001c00180130036119c08a809f0c0a17f42158fe9018e00247c68f2304c600ca004c1150026006c233809f0856031c0e681372616001c00185fd0c0a3fa405380a1046a0cac0de810b084211ac7978e791d26084c032865100f2097c7b981d7014a0d547638fbb1d6e14b4004407980f23a4a063c013000e000c00d85fd0c0a10ac2168fe9014e0454233809f02163e047cf8f2708ea098c3248f97261604dc73680791d1d029e009801b08ce045404f842d0856091410b8f811e9e3e7c0a084751f2d001e23386050bfa10b410a80070cf63e7a003c42d042a3bc42158f81007a004c00d811508ce02840de809f0216181423a8f972616050409b8e6d1e9e3a3c14c91b9014e1f4c3eb86c90f6621bc0638f2703d6094c1288eaf06d60b2c0e980071d850856009801b08ce045404f842b042a091410bc1cd02823d5c2358f4c842b119c30285fd0cf6004c00d811508ce02840de809f02161814216842b039a4c2c09b821508d638a47768e8d006a029c14c91b90fa61f5c36487b310de031c79191fb04a609440e9836b0596001c76042158c0a006c2158f8d1dea39e474982990e863cbc96a8252839b07347c3846b1f51073623784691f19045623386050bfa10b421581150cf651d20a7c6ef048d045610a842d08560454a3b8e131c3e1cac0a781cd056a4b1410b42b58c1618142fe860f0aa109e64f6877d13cd07360e68467042a10ac21694771c3e0454395872f1bfe1bbc378850b0bfa004c35482371ba609e46e08335130909e60128013256e064a127c4c32019091e21584311c910456216836f139e0454302842d039a13bc7128e13192e326412382150c1610c41278e270aba16f42e886c11c4627744e085270a5627b43b484dd22e61e5a127c42b085a51dc3ed8e1e822b17f4215842d28ee387c3058431022a15042bd85b10d56273c2ae87252912279a123c42b1c19085610a842b085a51d4122c4670c0a17f433d421788b2273a10ac42d1c2610ac84281cd02ea119c10a84590a1a16a44dd89ce842b10b4709842b1c1a42140e681750a0e085421a89ae842b11644e09277139d0736216842b039a383470984691c290736216842b039a11c423b8f80839b10b42158f8708da3e5a0e3c7872671066e39587ca82eb10bc21885e10bc6163a0b4c4791c21053610a82170f31048e18691f6823b026424841158b5e1f2a086c4f3135d02463a385cd1fdd021e2fb92f0810b01ac0cd40618d9241ac8a791168067191c085804300c2119c2378f87027a050409b8e691e9a3a3403c8f23010a3d94019822f046617dc8fb93ae810b1edc0fe403385263a340538f4d03fa010c03580a1037a225c75691fb0066031c3da87b110361ffc1d783ad06060cac1b582cb049d01e605387b880c3010c334821908ae02147c3848f1266021c033812f014239a407e912d004e3b0426b814d1f2222bc79180611eca02940cd8f9323f6186c56d8079251e08ba043c0851d1a13647c3408582823d3409e8e69026e3a342718f91014e191c021810b010a02447468d5d22b21ee47ff8f230cbe3fa2042ce8d0f723c8c32f806b275e4b54050407988ae01e47a6829302163e1c183919880f319a40a08d3080af016c01787d480ab0fe49a040518956478201dc2c3175500c609781d703f900ae25f8633089a14ec29b875b0d0a17842854029807a10f2002c5ab1d49000e0028d7f0006462c01486f70006462c01483571a9a0d748d791b70912121c23f84c1097e326c6c58d6d1b1a480c0e6827d240900a6001918b077e000c01491af090e362c0019187005246dc26083e307ba12fc16282f9235e128c243848905263d9c15d802b191e351c01882671916198c39b40319946186c32091530e6e221c32d889121da3282015c003005246dc26091af08fe353413e8d931ada32e430d802b114500a66a68003005211fc243848907ba462c1f0836302ea06047b3803100761c446c58c9b04fa198c54381c71b2635b46928cb919fe186c3ef403b800600a42438d8b000600a424484871bbe3d9c01886630cb611fc15d803b0be2221436480511a4235cc9748d3680a334ec442805b0d92363c8368d248077324c6468ca11916019444d4031800600a424382468053000c8c583dd07c20d8c0c08f670c7a))) (q (q (ReplayFast.packedGroup 6 0x46c45ee44318006345414d8da2885f2d0c22c8b46885b04f49d3442b84de0a6483a40d9800e033c06c4419800e035483d4377800e18dc97a42b7856e0ddc73784a91cd10dde25684af1f0d0ade7d58e7b09563e3a13cc1a50766467a127c28723d9024608192d480cb215441f40258b8e1d0428b85930bbe21cc45c885b0eda1dac2a983cd111d006e45c90048027174c2944007849e006c003806500260c3c1fb8091004a105c99c842d08560adc398848f026e124a012c06500260c3c30585fd01b649bc9188de30d563fe439982c280370194009830f07ee009400d91c303fa48540dd424f80ca0fdc0098233861e48e20cdc5d5022905d62bd93588027004c47540c78f1a1aa2009c013012218c44ee40218f1a51ba009c013012227741058922802702444ee817500ca130c009811d00360084955909100ca3f3404889dd03364b34063846b0986004c08e932b00363f9c80a93cb032e069429b89cf13da25dc2068999130a08ec38483151c01073634791ac80270194261860500260c24143854f26bd004e012801b00260084897411d8612400a08ac7830eed03ee3be926080cb03ec491806501222774104890c821b1e3499440fb8c1617f407d85b906ee03ec2dc9125021a093c07dc06501f649bc048863b13b903ee08a8091021a03ec287860b0bfa1ab408e8065021a009400d801300420504186813f0466250c8978de31eb20efc0c840fb8122043428583f9242a045404889dd023a019408686050bfa10b4012801b002610ac28780fb092604f46f1823304a606441df807b128503ee0cd860b0bfa1ab4302801b0026123407d825312863d643988f071c6609b47b1419b82ea09e208ec10d039a16cc80a813d027e066c2158431023a1504979872f115107360cd85b307f200849ae419b839a49bc2d9819b00360194009809b021a0244216842b244d073600d806524de004c04d810d0b660fe4048842d0856106c28881cd09250dbe156825b04ea3cf20e6c72f0f9505768a683e4825b1cac2a0407b917601ec135826f04ae3c6a03dc55104b248f2032c065021a024430586050bfa006c217842b00f6094412992d51fbe0b942bd92ab05ee5054243407ba59a116c032810d09de02444ee86130c1617f4217842b02ba0edc96a86a726663f7c0d285f101e60be41ec857b23c64aac3bd871f0be6143ca0f81e3099e01ec05a81cd025a11820e6d473018e1eec43c85de82bb019408680910c1617f495581cd06de5054356815d0a1d0736955845b0122277413c809113ba4aaca39810d09de116c96680c700ca177c4398875117222b430781cd0a76211447189d30416494448d841912fd14ee46c899d0416494448b841912f1073647989f10a76073410591791255183e4e489b7108a264a29bc0c7129624e449789370a6e21142c9825e8be30edc0d2839a89230b942484487a7ee143a230c06511d51066009802108310ad61de92c8818f170c2df89d480cb01943c680c700ca105400d802500260084186912f021a05042fe82330c16181435689431b9a3d6433d85050229019604889dd02ea031c086813925aa04340638141027e006c012801300420c3489782b5109e0f0c09c85fd04661814307806508c24b3438e873480cb0f0c806806503c91186261860b0bfa183c35686fd02ba001c08a8e971f923d047408f5908c238ca15ac09125560ad2063d2230f1a1dec086809113ba031c2828115135e25944f39261116621048d680c5078611a4491411d821a0244285410d885a10ac06385f1023a182c2fe842f021a10ac243945f0d5a4aac2f8c09113ba17c431dc8eb0c63083448645f1821a02444ee926f121a08244914491a862459a17bc3f922cd0436063842b085a123c30585fd0d5e043417b81151f550bde04889dd021a05d4215842d0922477c779860b0bfa1abc261878d0ebe0bdc3908fad0c9e3ec217bc013085600849328fb901de0bdc2f88e76821b024408689dc8c53000c68745f38c1617f435645f1853e255a2f3c0031de60a6c69c44dd87c613722f1cffb24c117862ce851702c643ba2e8cecb1dae09846e845519e1609747a3454f876e416a236cf8b1f3a11b470e45499e02098c76a453b93e2263492889c88a6f252c3be89468a57187401e826f202114a608182028a4f3ff4643450987ee48e227dc10327d9138e3c18892822b04544f3415d885e10ac0ae44dd80060b02261c60b0c0a116c36044bf8612355225bc78d2421121e30585fd085e10aca0a84c9099616d4356446b91d613fc4d7446987f2105a22dc09113ba05d6012801b02ea17543c38438888f040c8ac4175a2b2001c4d3817511d6082c21e892282eb182c302842d0856026408184930d8a05d4078443f88e6382a21ec787254110e61c68200884311642724419a2f203ac94743af8de21e3496543ad834a467a1cac6f726850dbe0bd836e86ef1abc8924065804a004c032436f885610c46f842d587ea0b521aac5b725690d1e76f8ed304c23762183c3c303c90c0e3bd81e085ef3e2c2578e7685ab0c7c1d88362859b0c7c1d88394857b170415dc4f30ec50ade48089190412268a12fd05d0bbd05d6392934a8123097c048874502ea12c4048425fa5760242123c2470232049472e42479bee047c6db4245821e044c6db40a79b72046471c4091814e) (ReplayFast.packedGroup 6 0x9c46a640858e56000c1f083dd06c235346c9833716b501860018061191e09ac6444061800609b413b8d0880bf000402dc3dd082d01660018d4d1a1e014619b8d928077000c01d8d091a2e0ce4671403b99ea0cdc19d8ce8805b01a4050400180be0214030800100c63664396872700b600b46b48d951a4a44443228d8f0fce08aa016c08500c2018c5b34001810a01840168d990076444403180030e5a1c9c02d805925c600046618d2f00a23462000d11100b60be41f182f100c6000c322866d110e000481f808b1a09000632283e305f20f7400182bf00da016c8888887110a40fc364886f0f82022408d80cd025246e48348cbf000241b2094c2130006345468b82d30cfa1b344a6888081130f8c17c83dd00060afc3a5874501121ab48cb85f706d23322066c0031a02344c0eb91b9085a32f202cc2f907c60bc40318ca10ace2d4a01dc061010a366402c872d00b6326c7d180451e4a018c17c80030b1a161c2c0858b1a1e19b44438885207e1b248dc8eef2676019c01d409d8006343c14d8ef91f4501660308085005a3664396872700b6365403180591935018e001826f04c6341202cc58b0b0e15740018059110e221481f86c900c6343469091b910de1f0465a8cd319fa04f401f806703ae0272031d06b0d920be40318d251dde33fc09b81d7106d022e8dc8cac810b0184042858701160e24100408b8116161c87d8c9b024a35a41018a1702064a5a045c00304de09ec644408585f2161c100806b07c60212030c0611a7502161c481d726a613ec0514061882a366202fc4871b1500b66cc802d082a34ea02dc0030c3e186c68b4059a39a19c43228d2e8063326c23d8d7e805b1d2c3a282f90062017c042802c80a346e4324917c805b00c4016805100b201142c392b3013a080c003804505f2017c3a5858d0e92161c2c08747020604bc07e84cd023608042288953175a2e1c9f985f7036a1aec5cd86cb17521c743848da880b32254016405784de095c6934051890e00c401680510c5201b4035805904ae0f8c17c806705de161c034805f0b16015c2af8b3f085e0b4466940518062014401640599a4e34842378d2280af0a6c6c64051808a161c95980a08077161c09784c6805b0be4018805f090e000c01d802d019a01447798d11091e3222028c0511a0609bc5a140519b02366c64e8d6f0252188c136847100ad00b617c805f0e961d1404282f9000601440ac8129005a344c6cd90ad1ae100b600381590252046c025800305363444686847b04f618648cc864700b64744442888b09ae00b43d6843109b2338c0458cc901520164682893100c23f4467c40598e961d1c32f82ed0d9500ee01884871b32000c066803b02b20164688829b1b3505660018c890536327a02ccd99090e00c4066803b05f2014423d827b16cd01462f38d828077000c01d80591de63254137861f005e084481f88870cda191402840598076000c17c805f091e12a4644403b80760334001874b0e8e34446c08d9b193a188c094826d005e41a43eb880b10020c141658059094643b47bc8d9c80b3001c02582f900be0f74228844f0bfe016466c807301524d04077405985960b448cd8d268077033417c805f0b1a1604266811b007636046cd8cbb095a2ec201dc0cd00b2046c17c8003007611ec64d411b8006046c2308d1282370a6c14c8cbc80b3115c17c80031de6325465b826f023646e421587d305961b2402c919b1a45016602c8cd4819b0be402f874b0e8a021631a86ac80bf000c1f183dd057e0d4c26e4031890e362c0188d7e80a31c9c6c4403185820be400183e30b1a0f742c08745006211d402f8051134a02140668cc7000e00fc1f0858b025e02a4767809c819b019c66340519b1e18a432184750b0e09bc028808922ee080a044c58d0b0e16042c5933a810b132497d405f993600c402f8129010a11d4001874b0b0e1d1c52485290d86116468a40858252017c23a82f90e961d1c8568a49010a1b0c1768148810b1d1c7ec8d7309b611640818cd280bf11d4001805f1a0a09bc5b3405f88ea098c5b340318006342c30f805f05260a6465980311a3e0214648847b005e0222042cd1f0006342c30f83dd0b0200fc7e08e2119a2019c097809d216a07640fa40318006342c02f829919660214648803f00d644f401880a0810b000c6858129215a11aa02fc0031a16187c02f8c9108f604a40178089215a11ac68f405f87c60be41ee800309560afc2c3803f019a358c0428d1f09ae355c03684c7021604bc02f8cd0810b001c01f83e10b16086c042806b227a1edc0ac80d6819b001c1f182f907ba000c15f803f0b1642bc261865f20a60214035913d019a4512263d2b30139130e68f80031a16187c17c83e305960bbc8248d571f7a3932255c0031a1612a61378b4a891f11ec5d542c1890e123c6af8fc10006342c6b0829b07c60be41ee82c11755123e2c0858d098e0be424380031b1a1884255863f098612a42478ef30bce00f4972448f8952000c23a848f1a1d12a600183e305f20f741608d111b020a6c2548bb08987001c2c0858d098e000c1f182f907ba0b043a587490c8218542618d111b020a6c25489548987086c3248fc11a4612a44cf44ab8e5a3662247c621007a0a6c45044878e623662235cfd91aad118614e8caa88b72fb435d8c6c88b3)) (q (ReplayFast.packedGroup 6 0x397476e8f1102423d4c29585131ebe09742a84513891a3e24289452b80324622095c60d0bfe1ab208fcff307ea0fe40e08011003e042c073860d0bfe1ab4095811f0216086c10c82471c96395c738850f0a22128c233848d091239fc73586490a55185610e821f0c270fdc1f2460f841223d2305c3fb1fe5181630686070bfe18449b5443984da095c6f541c1838224240e092090022008c0c884390c0e17fc10d80110032086433d80a11bde24fa21cc7910022006400f82170136173c21c93590bd251142c08ff3081e17f62fe8dff039637022fec1cf03923a9a2f9c7912455179ea0d9321057d10e63c280190046173c21c41c18f220f0c0b285ed0a2a181c2ff86110af6179c26981e503821cea122c60d0bfe3f3420186ab2835029e12280a68bcf004401185a70b5a064a2f2c78525891636384853a8b17169c2f245718a0617922b3c499235115764a788f702be24522adc77d1f31154649680bb122514ee18a8570864f0a1c179840307ca0c94193837701a20384013453789ee2922283cdf3145113ee27c8a0489bb175c8df8abe89af13cc52e44d3a4161bf2263c73f0b3a20821d4c5cf0751097e12f90048953040c0fe43598f1617a21a1c02924a1016602c8774839b0fe44cb81f51866131c522926f184e13cc0e6877b24ea107499c84d316c62e9496e900d06b204fc600822f24b507362638a4524de309c4cb81f518660d0c61683f9095221d441e88ad09ae30dc806878d016a073493244d7932e49449308c01174a43f406d93d10af607c410180890401134e61b877d1872208c15c41f587f216b48f384ab03e9131e1fc8997098e134c61985ad1b62479c22c81f4898f42cc2698c3286870fe44cb8fcb09b22ad42e78c3309ba131c4cb83f909b2175461c85cf18660d0c2548875115a49bc9f78c27174a49843c68c36898f265c1fc84d90baa30e42e78c33068612a443988b9200a2f647e58ab5047e13721a1c77b0efa0d0c61b44a987f2265c2638c2d09b216f425484d689b3080c9e981b4898f131c55a84d9184e49bc26ec20d148913662e0859324a5131e1fc8fcb259a4a746168c2f098e164c2df887509af177c2698a4524de13cc61344d387f2083455a8fcb259a30b461785930b7e4a74263887509f2177a263c8ad07f23f2c61689970786106c3c68c3724a230047f39179251e15ec6138203040249840548ba527a209aa261c52103621582168c01d002e0b42256c74109a6135c41088bd0ed512ae6d88459216512a62cb848fa7fa30da1bbc28705de3fc41bb82be890f17343c4877488f3151497b854088e71a3c892446b8b9600ca049c0970126009a230c7610af61dd47f9819488b302a4023800688630fd494840598cb640843418058885f01cc22f442d899642dc779442b8e8e055a1f0c5170b7e15521d4c5a90a0e17aa1b9c3fb26050d7e0cf81a901b10d4e02584c508aa18e43b24007800e3f4202ac00700a90c16003869e85e3001c43642d3800e5042168c00727290b06003921c8577001c9964299800e4df213bc00727e509ae003912c8497001c373422b800e399a113c0070495089600386bc8423001c35a41d9800e4dca0ebc00722dd06d60039340832b001c8734159800e4bd209bc0070e1904a6003911c8237001c0da4111800e40ba06bc0072061033600391ca813b001c06b4089800e44aa042c00721150176003908080b3001c0ca4051800e1852013c007004d00ee81c8601094100c628b802f8b3a43ba016c5c3057500ae022844e8053006c4554001805200b401d800100060f741f08d0f1a9a187c139802f1ada42ec443903f007233b489c836100a22d5a014c02d005600ec0008d5d1fb2000c6878d4d04e6187c3a487451ada017485d832b00a2221c80f903f0052468498f85250dfa18cc6c68699188d00be7ec802a805b00ac01d8031000200ec0158d4d005a1b5c001861b1a1e09cc0288fd90cd235b432390cd226e45f46b6846f0cd243340018d0f0b1a161c2c0858b044e089499d809d005d00b66a68d93005a00c67ec8fa2805f4e3469d402d800e000c68782730c3e086c3a587490c7244e430a8ced0c8245fa015c03b0002366402c802d010a00c46928d4d005e326c00183e30b1a0f742c3858107c2162c23c8d0f1b26357431c9139005621ec1af8ced1b1a0b1c99d8335053e2d02017cc9b00060f841ee86d706c201642398d0f1ada00bc028862701121f4c2ad86c921d633fa042c03b00022d9c02cc00300b202146844059800609cc1338d04805b00ec0008d99005a18a402c8897010a35346928ced00720cd43ec881b019a0dcc38f8d94819b0ea46a640598b0e0802016c6290076000402c80850cd216042c58d4d1a4a014432487370ab635b402e8d5d008a00b40e9854519da492401c8d8d207e221c3de4059800200ec02c806d0cd2449c39b40598002016401d408584e6097468e40599a9a09cc0288d251ada33fc0e28816807700046cc8d8b0e56016401d405180a2353202fd3911d0900ee6c58d9900be021439280010e5600ec1f0800307ba0d84314808987c20e5c6a68d250112365201dc00307c20f741b083e30b1a16043a28659271a4ebc88d867b058e0e643178897099e00ec6c6808b982e2e5c34c8c06810b021464d408984b20442042cd8b1b3200040018d0f010a) (ReplayFast.packedGroup 6 0x46f203fc423084a01fc23e4579a32614c22b8d0050b921dfa2acc2f110ba15522a8c6d70eae1a3c9a2450990ba136e429853089b3173c2d685ea895710a421287090ab111662d48570883349844b1436f813207721afc3711e4d0d1e2d18578864f4ff447042638ba648ca052c0a504c50c1636b90f485eb3df471782651e790bc6213842910410b86115916301650b5e0b5822a80b30fec2da805885a704ec14680b285830b046ff825b1dc50b0612c82651ba50ab602682e085330c5492f4087a4624af404392648497040c17a40118022092a02cc01100b10a4e008845881270044049427780220d7a135c011095509860088326848f004426c41f5802207d2115c0110831036600880d8800f0044003405580220152113c0110609089600882f0843b0044169421b80220b02108c0110531076600882768383004413541b5802208aa0cac011068d04de008822682530044112411f8022084208ec01103b1046e00881b4822300440ca40d7802204da04ec01102510226008811a80c3004408840518022035a013c0110139008e0088088803f00440284019804e004601181c1023a24fc08f821b0022006400f82470f1a0fdc13080608383070408f85088383047c00f4023823a24fc08f81c10e62008a0e0c11f048d062e2bd8200823b062c08e811f003e0fdc10e81c10bcd047608f801f05260474156426184c2026a156c11f1eb90a7e2068fda8483401c1208f3904b638aa120c27504ba37a210cc3ff01b9047e12082190b3e24fc18689730c1a181c362811f06de0ab435d877313d108662cf830f0bfe18340c586ad12c20c344b986070d8a047c10c8141026a04ec16b85510482181426d8fc9053e3c22302ce97053e3a1a120c59f127e0c344b9860d0c0e1b1410d8415082608747f989e90d7609022a8c59f027604d408f86051c76329c2a846058c1a181c2cf830d0d8a25cc18789610bfe062c3568141026a04ec16b811f09b63a0c65f855188263fca16bc21b04323bcc2a8829f1c6e39cc16b8e528aa33edc79582d71d21047e302877b0b3e181c2ff821b0432062c2f382170aa219ec49f811f1b9918163bd859f0c1a181c18686c501e1179e2f386048c171e7c7908eeb04b63822156c21904360ab4394879f086d0dbe10d82191e8a3c2412d8e34855b0dbc1568ed504d23c022f3c9e30efa27a22e8c597243249422cfc8e70316278c2e8859f13b11746105820d123e24241fc85d1259a4cac4f489cb137a3fcc3be85170b0245247f3815b005e260a2e8c3f90439167e3c881c1909e07022aec503213d15461df81c0848309046a982591a5514ce87d947e84971e341fd824a870351e4a2a4009801208021abc357070114ae30486ae8a2701bc84d8108897b167c0b3853281030204a1344b58d3212d2056c0ad097a417a23ac40727f5003e007800b03750ed60ad81ec844f0ed4113442b8baa10aa0b4c47502d1130e1d1929e80c301849e144398b4e4972064c041019110462e984c285a3003c16843e3839a2c521e4c6a3268d09060018d148427084c1204395a7a64dba1a8c3c928590d1e3319364852f171c14b433b881a4e9219ac40d1fa90cbe0c3924483af000c1a8411587c6075a02cc78300b20452122c7872589087e9d091870729047610f8961023a25ca10fc96107ee0be4a0d868f043a062c130824513c6247c98088ab1172087c17f893e843f4014477421d843a087c3a383e4853708ec750426f8e8a50aa08ec21b023a18543a3944284c318342ff821d0432179a12bc25704de3cf2123c615003d062e3a2860a82571df4422411f828217b2031c3152481016e2e1876e80af0cbca2d401f803e0f7420e8057003e1cc4011893e80af016c00f4023843608640118d3d1a0e097468d40238436086403180571a21007e10e821f003e0fec1f2401f9fe60fd41fc801f0382144a00fc01f1fe61044911401f92c2008c20b83f9023e24fc20f8219043601ec347860d0c0e17fc0088611003e19ec3c8848b091a04ac26580e70132091a095c9e30d3226b2011c11f087214ac20f83f907ea008c91181c10256086c10c83470e5e4f646e7412b825624ea011c023244615740c5874f130e24940af890e8317086c10c855111ea23f49ef833b04c1008e0088023244607040c5829b066909866ed82611da90a6e10d821905361d3c4c3894504463a6c74c82611b750a6e74e829b1d4515462a8829b0392376a2a8c1c91bf514ae20e8439843a087c1f2841107f20fd43bd821b043e086449f807b0f0e1c941cb843903c6065c295894f12a225a41d083151db64b344ad452b843608644c1899704460e842e844398022008c0c585fd1211047e7f9811f0872104449f860d0bfe086c10c86ad1eb110e6911852a868f0d1c21c8f1304b637e2295c3f503820fe4289412b8c1e244a08fcff3023e0fe41fa812b0822070491185138c1a181c2ff8611048f091c9b54335922a257410488f684c73b341318ef4848f2424104891e8257086c10f8219083e04ac46988cd048e01ec1d088d70e4a0e5a095c12b048f24fc30685ff043608643568ee71e3a095c7a4412b84360864095841f0c1a181c2ff86ad0e564bfc008802303163ae410c81cb11fa0cd419c8f04825701ec49f411f9fe60fe4008801f0216039c1fa821b0432070408f812b048e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9a181c17902f6156419789b913020c0c25c432fa02a15ec2df84ff0ab208040cb832f0a1e35f22aac559084610a421288ed1362277c27f85bf0b2a15bc0ad817b138614c42f38851016a02fc42d89670aaa100c0cb85a3831607da2b7cde30ab2277c2ca85bf09fe108c2148425084e02d42b2c4b31076216c2aa81970c41074603281d1068f3f2c96183d901aa032c1a345098ab2165c2d089aa868f4dc42d141d180ca118c0e881d5a01a4ae496e80cb02d6168a0e8c55903a216442b4856f28b23f9c1a389de83a315642118429084a15940ad817702d607444ef89c3095614242989159133621444f7885b0e12500a0e8c56502d605dc0ad842308521cfc0e8853110a2216c0ea45a3895615e60e081fc83ab05e40b581770ab2168c4c08579097207543bd92748b4705ac0bb842507c2065c2bcc4ab03f907462ac89b9095614248ac8991064e271c38481d08acb378c06a80cb0a870704310453f9eee1d5a1a3c55913720d1c4c0446380ca16dc2318355037f2c4c0b584ab03fa080c0d181bf038112ae08084aa8a134b5417884ab81fa0062231c06508c612ac27ec17b1f962c4c27e44ab895616fc29f850911c245e446a84b90ef60ae41534509895616dc2848fcd162625648a4901502d6034c0e0888d098a271c1938f9912e1142625585bf0a7e165c2df85b7084610a421284271626142229fc9c311da2c4c2c985b7084610a421284270a13452480a815b01a614c40e084f910a207f442380f309cd12ae2ac89df0ab2239425591791626260425c89b902f63f2c27ed2c307b2034c9b881c100324e640fe44c5823a07f225cc59d08f912ae2ac8302868f1cfc2118429084e167436e834688c74aac0324419884610a421385930af10d9e0e0888c80cb0194485435785e216cc0fe8203035e161411582e105750bc608082aa83a316fc214842528060bc43d083cd257d0196490861503a201940cb836707f206640fe820106ae15ec02a901513220e46098921486cf065c0fe835700aa0834470435780e6019c0e184251c250c9e4e1877d138d0a9e476877d11e1091e81283f924ca51bc158831107ca054c08e41d18c2a16fc0328429084a155442e88650f862484193877b24ea40941cf82f9048e4b2c932839128de4aa495c900d0dae0d5c347815b016a07442ed836712fa0a9c4ac4367a5724b2c211853f0aca3bb44a4896b0446262a123c9210ef60d4c4f5877d138618640c3824713110d4e3bd8622864f019430a8921084a10a42df85550f4221dc45f885d115a08341b3835324de0c9a1a9c425085216fc2aa87a1117e10644d488dd201a4ae406580510c1a040415583528833403405a85b9084a10a42df855510ba20f421184270b2a11cc25c43678b7e10642ef836711c249bc27989a8883316542cb85a286cf01fc2ea85b3202a0fe484988e927de49bc1158101055610641a9c9b3108a263a093c12722b101662ea8058865f1cfc2ff42bb80a243ca123c5c708161c240cc84ab07460c5492341bf8b0a0b82093c10109f901fe1fc824680cb156421484250c3e1d042e38463123a049c0df89df0b3a13144d5806511ca0d4c2bd85090402065c2aa854310c2189c41c807f134101962ac84c5135606fc4ef859d00ca15ec2c082bb130241bc23e86990ef64ce44af42bb8a4a46dc211842907fe36b419790950c1e2144298815b06ce07c41ef80cb27a60aea307c5c70852109442d860f0aaa070c31340658b3a15642118429084e43f44af869920de26041ff919d03ee056c05a853100ca12e2262c5b706a715640df89df0b3a171c2a6842308521094284914902b614c4428885b0c1e1554313819703fa10bc6b541bf880e16e4292900d098a0d4c3c686ce824f1564231891d0c3e108c21281270c523e04706806d037e166c2ce89ab13be101c06e93c88c63076499246298846356a093c55908c6247430f86290b3616744d589df0ab2109421392bd11ca070c093811325a118a62e38509884610a421281c3039214242aa45658b8e1d042118d5b0386150a231c61f084615946ad861f0aca14942a684250c6235ac2318629192d18c630f8565084a189c314c593084610a421281c3039214241f046279ad6120464b45658b2606fe2e38741084610a40df446380da118c2b241bf8c1e150c42881be8c43062c8a4461f8c42187c4f54623909e0ae2310c6150ef6108c2148425041a16fc2c98787125223c493789b309e6177c439887510b6214c2aa81bf837e14c230fc0f10d6e4cdc37f8429084a109c2e2855310c21e8c9c784ec8c2b15644ed460d911a403495c829322b1156630685588bcf108c21484270bcd183630a860d084a109c85986111b611866493927b133515662ac89cc8c2b13bc84f4611832e03cc968460f8852109c3a085c710cd183690489be8c0f1e440b246058852109421385c509ca4b3c2a942f18852109417845ff8b42150a2f5c7410b8e150a20cc41913c9179e2cd84b300ca14c22d1c9b124de23b22acc5cb0ab2167e2d685708ab3167c2ac89208b3f17cc47443598b560d622b8c7910bd1156610392cd1215150e21484250ab113f607e805106a9117e03080190896150a22ec45d08be17dc005845080ff13f403f455f8e8210a4213857088fb108c21492510dba41c21b4d0c70abe1c541b442f185e2) (ReplayFast.packedGroup 6 0x9145324661a38603cc7e68a33149a0e0e20683828caf4b3432883270806083432b877b0836196415c865f95aa1df45694657841a195c966824515a9195e10686570ca119662e9820103624f4c9e88085270e40546f185810691195e9668fcd154615bc55f40638746018a32ac6bb160a4012328d2cd0c96193e507864d84122812325c20b041a29da295c78d0bcd06461f2834f23b211d42fd852a82a7005c0058190803b00740a991b28aa3179c9558550848f4b742dc91490e8a1e349fe83af048e51540a881fc86eb0dd41774111880a0442323c0e1003119163c080f1266e1a9409446418f021014078933702531c2c0944425a16610946d8463fa0020ca231dc2870806183400484c5023a070431cd3db040500260ce816b001118de1fa92a286ff0dfc45f45e78bce31aa31ac5fb2269187e39a86170e75179e2f3861f0c6e18d42e783c30f22181c427920b1c9e16a46288c0f18ba499c5de46378c3e1e442f383c31e6918d630f85e707861e4493a8b308c3f31a452d820b0c3e2cc2314c17f03bd187e31a852f0bce187c30a8a5b0c4e18a231aca5b04162cc421e85e68c5b13142c1816b2285111622284ca8c532ef49a48c508c4f0f0c82d461f98d2187c52d820b1661187e30f862681c7038c80b460f8c1e0ca2313c5e70c470fe418892388c3f179c7e68a5b087a31442978c6d0ade2fb22a1c0d10a8518661848ff68bff17fc2fa46158b6e405c589914901a605ac0e084c48aef15dc8e9461184fa37b2307c6030c121b149a5460d82ee03846f14605a00a2cd2109d00518d9006e00d82128beb006c2fa45ff80361e6a2f3cacb0aa2179a2f5c3f7050e436482d45e794b6081c598455183ea15422edc4090a7515fe18a922e8aa31544634456f9fa621348024565a02e20a484980d303b213122afc555159515669c993c1289a0ca22a8c551159515561048b308aa3083452d452f8efa31b2290c5510ea914263c3923489db1e1c41144e78efa31aa25cc31f28c512ce0cb81fc88fb0c7c1e544638f0e188a126d297049a01d40fe4429a80a0062213c22307423baa212c19d0239108e95c829320190f461fc9216879b1e1c91143c7904e46b21e2c0f307890e0e35d84f324190dd60aa807503750c0e18483bf1f9d01ce33080728037006c30a820b11d20dd400d861504120c0c2cc81e7070624442af88fb0952004c0cb85eb120d0e0e1e18383078d08ce1fb8232878f0c0c00d86150b32079c4f5855f12e90e0e18684a92522040c04881a307b64fb21bac6150b82006c181859903ce10a4212842722b203cc3c380f1266e1adc38784ed0f4621a496280731af10c0e00d861504120c0c4f5877d06e90c0e3bd861500364b143a3820b0412177499b80f1111a456418186b70dfe213c1c181f9078d0c0e44681970ef64cdc37f8615258a176418143c787f64aac1f288cb26720baa1c1c60513a10dd648592ab13c90c0e18189cc86a70df4133838280e740ac232807322510cbe38d87788607006c2d2873f03ce10a421284270c590a9e2e98303238508160ec81fc83a3022410241bf8dfe1a2a071c0d301c600620c2c4410a0a15fc264417b809642520b9c3550b6e06fa032c283053d00b680b82932291006e032892103a218541ba89cd003600b496688cb0b2e1df42e185d3238601fc9e980f3120a12e447f811f120613fc2ef8873108e05ea016c173259a00b447c8403245900b60b98355259a240c3be802c82e71df42e1874102b606140278173078e0cbc1a98851079a22e43b782a700261aec47d417382e6108a0c2c15b07a20f1c0b981850847174c20cc4ab04050f462118d5b06a50f1e4828177054f05ac25592d2803727343be85c3041a0f1c2e991c300fe080447081b109722354153815b03060cbc08e885100362342153c5d327a601fc47084b911aa047c46e8597054d0f1e1e38de301aa0f421e3c3c7008e0f460658224878f056c937877d202a15ec2d983d11352470c00983c727a603f410843d1a02a16cc2bd815b0efa109c0db91c300264f4c07980fd04220f1c4c8897108161aec27991a6878f12e4197896f003621421bac065139a248419389e486a710a4213859d23260cbe21184290b3a14c2193c5d32386403495c8303852608020e8c06503a227aa0b8c521036205c48a341d1848a27320bdc425084e170427340659242019423181d1255605ea153c4f30846109c2ef876310ea233c41e8403256212ca0bdc17b0aaa14242ac8423084e378c05a82a711ca26ac18184f509650c0e2ac932b1372108c214883b107e22e442a852f0dae1b7421e898113c24a6416a877b108a2652153c17b1bc602d499585550a12108c21385bf06060c9c46e84f3096620f421e8875054e177a193c4f9229215ec21284270c42184410143038b7e02d42118429084a109c47089a909fe15920bdc5550a12108c213815b02f605e41978303016a15bc2df8375135213fc259883d10ea177c1a9832686eb15bc2df83f90a121cfc2118429084a14c420c885110a60f1c1e8885b10ea500c1f0837508fa177c27f897a86eb108c28484290a6221643d3877b0bba478c2f3898f12f60dd4956456f8ab226e44d584f50bcd0c0e0bc817b0aaa15641978303135626a44bd84b90ef61df415c89b2865f05e40bd855911ca238446a84b9087a)) (q (ReplayFast.packedGroup 6 0x403441e80b508e646b22f5c55b07f22f2415e84b718ed11d62aa82b70e8617aa0bdc47502f6124a37cc73317dd036e06d90fd061e378c2bd846927a6411c10045eb8b8616540e685eb07f213cc37c830d0a5212a439b823f25220dcc2c1857b001e2ef41df872d18d6452480a90a90a8202d421984b48e8715542ad86c507f21d0c908878d0e960af45fc474b8b861c9a3a1c5c30e851d265c7926117f11be62e1872717d91b1618681030df1156e1fc86c48aab15541048b3a8aab1554104855b0b7e16541f185eba4aa21122adc5bf0e4e2c0418685290952161c2f5855b287a2ce23a1c727171d155615b85548e7b4ff43584737861a0a1c38a4733a7fa2f9a37cc20303fa15ec37c47278b2a1c6e279825e8e3313cc38bc70900491c5608193f109511c36422900515ed1c1615e8aee8df30bc41ab81af04563f940a1804103e519ae96e90a925710ade15b8abf056e08343828a4c88031e3420042b78cd61c3415b85d30a521be419386fa8e230834387c209141d19ae3868705056e1c3c3358a0504164d2453b92dd15a51c3e3288a948e1b13cc15b866b041a082438286510bae143c50792dd0d62141c7d547058ba614a415b470182b649ca37cc77b258a197a37ac22328c90e069fe86bf07011bbe5759261162d0a3e14786c08dc30fe475a909304551b3e1118e9c8d67498457842b7848a0ada1e3c699078d156e15e8af089d7102435942b7856e156c2758a9b0412083457d8a2d064e05c42e981b717ca2f34367807f17a6018c5ef455b856e3162275c2b709d6194437089ff151a082c53883270ab62b02370c20d149913ae15b8abf056e0824275877d0dc2315a275c209056e13ac370c327164113ae10491c30ba608040d884ab01e606dc9e9840d0b860adc590822b0d76378c3b78041009a013c46087f90f461b8427582f905ba42e45ce823b168913ae2eb902508d2052c39884ea8dc30fe42eb830f0586052c275c4ef0a1613ac24946b384764e7a1c5c23b15b90ade15b8bfb056e0e2c315caa3041a28ca1c5c2b71546082458085d3064e06dc03f81710d9e2fe45ec8beb00c62f4215bc38b056e0c9c37a42b787160fe410685d3064e4f4c100807f036218ac3bd866526721acc427822b0d62378c82582b68c570e2c3158327041a1b843288a67057a28aa370c5d300fe0c9c0b88c7718ca195c60c462b836e0c9c10683f90dde1dec2ee877d0c561acc61b86c7204e2dfc35d823b1e590e2e3708ad523861be41fd86e10dde1dec2ee884f0716107453b86fb1556063c561830f026204e40b38f5b1c7d1bee53b820b14091be637086f58cbe2b54377d1c301e60e0a370c209041a283c10486e1167608248e180f307f61b9c3c686bf0d66519c1c185dd1de62bc45718223160d1b9e18783728dc3083410491c301e6283c10486e71676170c1c185dd0dc11b9e99c877b07062cea372ca6913e91b8e537820b13f51b86206877d15ca2bcc14182fb09321aec3fd46d994f2082c50346d5a4c21a6406283c68da72fec367c77d17f11b36206874121611b2e1fb86c5861e48522fad0410be91b0e5319261145118fe1f9863e8d732c0435d8b3a8d67107409c91c2848f4aac12341858b5e06121c4c389204d1a0627986b88807100c359453789f214da1a0c3eb06810d6e27c868086970d6c1a541118f0204422c6c40b0b1913b61fa84ec83af416c143830907ee075a256c5c9095911863c084608b1b06642c643ab84e60eaa330c0f3053d16c627c866089cb16542c98aba8833103435d877109ca1bfc92641d18b86097a0b8c5d302e2106406a80cb095607422bac73f0dba0e8c18a81630ae910662e98171030610621c5c5d30715146628c801a8717146c2d886f90dde11e4100418387fe060c0f84381870240321c4d19b07160e242b146bd84ea3b8232cc6d50cb109b613d826d1e011ae62e0922886db0cdc1b64261861212fc124826083af075c15f46b58af64352359d0930c8d1aae034806d246502960528ed91e1a09747ab46a39e2a3d8412e8ee084b73bcc114c2291bfa096c78b422984e208a229ccb810efa2dfa160c77d18ad0176160805d04e2099476642c185823c6217ac2f50a7238241348f208d3f03d419a469da6021d5c31fc3ed160d18e62bd8585099d12ee2cb8595158101761608de4802f0fdc25d84bf002e40047ff882d00b9005e14393ed0976005c31f41b9849206e487c4289851218e21a0c31502be0d0234dd41920c919be37d866e89d7115c27546858b32164c5954369834e174c1b4454580c21512341c9f3141a28040af8a368d0313cc526467f9e520dc47b5467d8e8e0a1c1f2467b89e6293a058c68901621282194c3290c06094a308c4f3149514e630882f4899314442648539099910fe38f872706c50d2e001834a82d3385c0b4843f1efd02260688088803f19dc33c801e8ce3462c8c88540807700ec2c7466f889239f2044c0e10111191e06886468cdb0fb491d466b8ba6080c10081b1023919a611d83788ccf08ec19d44d78bae135a330c4f314a1196604283e48caf170427985d08ca3174c0db865108063f3432b8287040608040828423011203849e881f10f9a01342c082c707ca47e48ec46578ca2100c19386570cc21dec20d865905721996532862b8efa298a161c2bf058618ac8fe46618cc2) (ReplayFast.packedGroup 6 0x103c20d83e724de03c435b82f9067a2f0c6388bf316f22cdc141873f03ce207c9d58c32885b3bcc93f842c8c87437c2fb90088ac30fb439f8752833f067ca1a41858882418c24e84cb280206121e2cbc317e62b3c619828327060f14639427f8a66158211ec23d05b6190c13f427184e22de23b9cf07082a3b9a138c271067a0c3c18686b128a61b1ca1c877301063c0a3b9d1eb230247a47e38e3104d23cfa3b8ce0303923aa2138c77104ba223419e830f088e1ac4a29915916f209c48f590511eb109c613a8271270a17dc1184771861e103a3b5c13922b1103e4468747082a103c8ac933701e20bae17587ee84bb04d48ac425984ba1dac13982591e711dae77f82671da109767bd8ee704ba3c7213ac76b04ea099c13e8de884eb3ce41328e2a84e31dc413a827104e638aa13ace0304ea3dea3b8cee71dfe09f46eb476b9ef6380c1348f1c8ed3520c70a4765809e114237ed0ff21e21bf20a2c145277e37323adc2bb240251b2373c13122b10cf6373833c8eb3003c86041a1a5a6068425547518382062a15dc5c7057518fe1f482830c7d1b161dd83ca8b1b42dc9b3451f864a05bc28f45138b8e163438481990a251abe14082ee89ab135485c45e585e207f43578146867b1afc3628c7307f6304c3c6833d0786478c9078b790106519c6198bf30d8e0e842f2433d8f1a4ff462f8bc318260fa43628c73159e058c5bc80831f8a12dc6198315067a200c3fa920f17e61aec27546c5a5561b120e2d0c32302050a0e1c1c3039e07146e541c39c0a070c75f47438d9a22f2385c3bb21d11c1628b83848de32fdc61a823b16f91b16122815c8d87146c23c46af835e0362350c5052689198699b80f10e164c3c11393b08cb742dc93f84ce8c8302642828144865f43fc197447d876611f21b4c36925a518fe35d829682db05b40ed45e58d763ba22e6cfdf25aa16f433045ab82ee07ca1e2cfdf25aa16f41e2459f90960df22cdc16d03c9023e0478018890f47d48c081e482db05b40be801888332b3c3208abf090e07d42e5859b0b56281485e8ad30f2226ec905884f0afa29dc5618aab017a12642e49267190e2a543e292351172211c20c8aa28b37179456a44a58b96167a243cabf241214542f38791140a2b0c569859b0a2e1cfc2438ad50b8e07d44278a77155618fc0f380bd0dba059c64387c50f921f3c4338855116e14d42528758890f14545698ac3140a1e442e68487253650bc2768a771556063c05e90b31b621b749338167001e2a5484683f71c8e1c8c20d45ab8b561e3c4dd46418be62b3a319d3cf24c113c62e292c08843171424c84f10841021e3c180868bb31aec18a86ea8ab70f6c146935c880b08ac0fb4381951608ec53e4357a43613aa182c7810bb10b06010846300a3046c202402182363164028811b080a4ae480692dd27fa00841d78373070242a409881fc80a3046c16085c3056e01442028c51184e211426181990e1222fc60387a1030e3fac6254051856e046c202820d0582314462b8a4d0b2e01442ad82f10d8a312c5d88be30bc2401460388bd07620c7c1ab88ad060910161048b20870b21140cc874286f71dec427434f8696066e14680188237066c3bd811b0e8a0fec1bd902524ea51bc93292cb2572403496e863324421abc0fe868707ca0e141a7437b856e066c08d837b02ba1dec2ec811181e24cdc32d85d507f61d149d584050222190486f828b27261d7ca2793c08bb34ce40ae437b82360fec0cd877b056e0824106841b16620e7c1df83b9141e08fc59d8b0707c60dec580411b83360adc350820d0bb2118c3bd927509ce199442783b9267219f429c81cd0332046c63b8c1717f21c2418a823b0d764a0a08dc77d17f6306408d8bc88d43066c104820d0ef614bc59c8a0f111a111c99c884f2756065c5808af1160e2b8c1f1811b8d32046a043d2a9010d19f61fc823e8bd70fd4908452f96761df459c44e789ce14bc6374461862a11822edc71324220ee4a18457385f64fa21abc3ff28320b4411584ab03ee15ec10142bb83321c247f5411b85060c541f4822308c20bec9d4880e80a30bc41ab80fd02360aec02883d901aa08ac0ec851e8a2740647f5437b862a0dea1e8c6dd1fd90e1e098900c856717549bf915884f706642ed419b841a0f440cd827b0b7e22340cb915901e617542ca84f30bbe21cc3c3868b01e21bfc35b8572833709ec15b815d0412118c3828b32810f0fe43a3878324ca4ae4806920f23fe021c86f82b30ee60f941c3928682bb17549e9888d22b21d1c1fd819b23fe0bac0ae43d184f60adc2f583f70e8e1a841e885d522b222349e981bb02aa19f428946a18412071c50745eba7ce09ea230c4090bd510161fe87470f021bc499484050d4211821e8c30f07a119a6187846888e70a348414085810a420a13dc47304f6135a2f5c3a50cd1135e1068a6484f711cc2f58247041a09ec2e1859509ae177c43a88ad0d851d2e4398875117222b44228a2324c2291a3a1c709249d09ee10682b70aa20fe42e185950bae135c2ef88730e8622e4184905b246a21142878731242a3d447d4940d142a09ec70a474390e622e48028a328e6721cc45c900517f112de1fd84b68bd711cc3884555841a283a23ac3b920b511ce2aa8475056e17ac06d8c6d0b7e16545e484f3057a177c63b88750b72))) (q (q (ReplayFast.packedGroup 6 0x70404a92cd01ba0f843c383c30d161ddc99c92230c861dac222858d0c2e05145ad43e18baa196a1e2c38b01ba0f141f044ad9556046c60343e188c6014455543c5803a49bc06e82b28717037460c838b003a03741f083c50466401445e88ad25562e5c6039261182d0f1606e838b07c2007411983c487c34aac0e843c581ba00749378b0703ce0e2c1e1900511821fe446286bb081a1d0406e8b9705060fbc412831307962d6c2758c008717037400e82b324de1812159caab04122c1a00ec0dd14760e2c00e82b30ef60f0c81142b38716007406e83c507ee4e0c446819d0baa4f4c8ac874705664dd41f286590c1d0f3e3c39236878b0374190838b01ba3f3460c856f180d0a2630682890af10e2e06e8a3b003a0374311832085170fdc2ea942f20c21e1c34585d50e8e4d3c1458558803b007406e846305b9054e85481532795007606e801d05ba3f34302432184162c1a0e8cc190efa305a00ec0dd003a0b720b6c4f9141d007606e860507f20ec480b85b710520074069914906a60c841dc824d06224094398816d03a2373a1a9c63106774ef40fe401da16e000c1fc90170b6e20a49c39149046e4b1c2c185f9003a4592190c0dd062211a416e42f580f646046ee42dd8dc608241068a0883a30bec17f8a208313182c8f582f482db284c1068a7e81bb13b406e818908fa07440b681a3033a065c7fb830f05f20ef41fa841b0ef64b340d086bf043e2cec9ab8c6d187210242df81e717922e0463b8c65050608ec39f82bd18b2036416e88731156177c98084f70d1e3124222864085bb145c2df87f510b6219c16c84df07c1074620685c302da065c7fb847d061e0be41de83f508361dec966821f03a21db416e88bf11821e843fc9331064230b20b6cff7077a07f407e8101026a05b2190cbb90d7613ac5b942dd8b8610343b688c10ff2116c6178b7704760b6c16e83cf01e612cc94141d183423fdc187821f0d7e4d5c20682f9077a0fd420d877b08fa0c843848c2d0a2e07441f186bb200a22f44608ba525b61fe426a4321881a170c7fb847d061e0ef41fa841b0ef64b3422d876f11821fe46178b7709d62ef2166c59903ce145c01281db895a154a0c4c0dd0312076c0ffc20b14c9076e0ed81ff049a082c94c92cd0a563fdc17c86c7081a1dec5228a1b0d764014384823b117e230432a8f4310221fe4079872505b607f479d83cf032e0d4a15dc67f1d890aae27b85de8313047c59d811f25564a643bd8ff705f24b3429581db03fe06242b988c10ff20aac99a820301e60aec1c18a0a857715bc19d838b1619062696692990ef607fc955852b03120aae50785731186215c27c82aa83130ef40c086f7266a3f8498281890ce50aae2df93570bbd076e1888ff6823f0ef47f3917902f24a3c0ed940a81bb0b3408f837b01ba29dc06e8b3b004203742e0840d07ea1afc1df84170d76401445e88c1118622b43fc885716720c3c578859705f20a0c1f890b905b61d5c57180f30d1e08ec10181fd0bbe0f8c2bd8585036606bc27780d90999037606e926f0ac103769378021075e037493783bf0cd2401445e88ad0641047e166837b0d7e0fd415d8ad514ee0ec450285c30bce047c25d84ff04bd047e0c3811f1f9a0aac27d8f99151e1c5c54542bb87ea0b0426b8555030e0e0408f85e70556401410688bf0f420f8c15d8a5487630e0415b42ab87624da415543818b6e452415381f6859b0dec35f864d04120fd41df8417061e2b5480288bd115a0b345698321952a03ec55f42cd95a6401446087f9117a22b435d840d07ea0efc20b830f0b3207a40f383f30eaa1b5c19083f5150e2a54275939f156a08e418f82d50d360b32190d005117a22b43aa86d70eae1a3c206874107ea0efc20b830f0b821b141908efb03121124255936d03fa0c4c18f81970f320a0c5458381078a2a42362c3bf07ea105c18783210dee470c0c484aa8c9b082c32646618042197a32dc7810b6a1982302c021155517fe0108aa28bc72fec4228bd8888b141408084ab01b211122b9c3e3108a2cc22b0c2c115a90ffe386860483bb18142f18b1e81bb170c53c83ff030e0374a2c871b158106867f3928f01aa032c3a8417d834205f40d081a7012a077227fc4ff157d134601f90b487834dd485243ad8e1221149009330845b2bd44228aea83ff0ff41e0831f075a08b49c980d683b705e4947919d01c203442bd81c103fe508c0ed445f94b22114520440f95662b443848ac885d71d1c078933722b20bac44643c58e12396a138c5a50e7e0fa4062827124c222ac45a881d0f4a49e21d3c3150812516c268431781220c5c91c43198b5e117a18bc3db0e290a7e13b851f01b109c634c80c527f2498211ec3f9212d03de07b8c1281f3430c32d40f7881e0c34a1c86c504e249bc18782f9067a275c5e18c7101062fcc5bc8b3718e60fa439f828303ce10342e49005103e0a7c45e88bf11820f1407b80f90fda1584a2d87e90ff20e9c2b986930d2e0c6418b823d018217fa1a2d2510dba059c1a2440f8d8a0c34138830f067a2de412e876b081e45643c380f1115e190c2c6860a8d8b304c186875304e249bc18782f9067a1deca1c86c7178631c40418bf316f22cdc1f482830e7e079c40f8c33077248441ec86c51f8a2b3c774815f0eeb47d47554753982609c4187830d0ef6) (ReplayFast.packedGroup 6 0x4aac591414d850610241384037806e22348ac80fd03820254966816d0bae02c2066c4f30932177c439884710b613a49ce9330806f00dc06692cd18b9033601b816d1bce319462580cd0b7e13cc12f8bea819b16fc169810301220c340a484ef0bbe21cc45c8845185900de0b68de7026e05f496685c1006e05340df81db019a4aac63592670e4e2e2a0edd2cd18a106fe9668bc118a6499c9558c6e829b04dc066801c806f1704109830707de129c279874102ce145c1f581e709ee2f8c2069005117a22fc3e3885325b605343d08c87097a14c424d81db0db61b7c01b81be894f1d040b38517005e079c2ef887310ea219c3e38853190e14c4253825f08774aac5f243ef8426059c28b802f0b820fbc43a85df09e631621f7c7c707de481c9558bca87df4aac62d430785a6040c1868149028613bc05a85df2036321a109c5170b8204dc00e82d30952040c048830d032e052427785df10ea084c1d692db09322ffa109c137173230243b192ab183505f60b68de7026e033406e85c102fa177c43988b9043d05f65928af5057a05f2066c2d30a5212a4081830d0b0e068c0ce8143019a0c1a0bed2ab167905b6342813702fa05b40f3820b04264e0c21d859b146e29041f792ab062a295c39f9383148245640798787244603c417c875d0d6e1404517443b82fa05b410592cd059b296c9558517059a059c0178a62859b04dc51d421382da082c0be8a5502fa05b495581370416084c27792cd14b6145c53182cd034a012c34793011162215451d86dd0979084e10592cd14b604dc10585bf1476174453141bf88761c1c2fa416d9656084c0be888d032e4b342ea80590bce05b42df81be8427084c59544dfa5562cb2200c4f91411084e966817d04260ebe95585e6842705f42df821325aa0edc0d2816d0bbe21cc45c81ff004a1bfc1cd839907b2459c80282e51601084e966817d255605b41668b3d0e2e2c5a0bec17d042610049c183af04aa22348ac80fd0382025409b83c30f0e06245b94401911a456407e81c1012a4b349c183af04aa100409b83c30f0e06245bb4401875e00740b38517005e22348ac80fd038202549c183af04aa4aac09b83c30f0e06245bf421382fa4aac20081e7075e084c63284df17720a0c35d85cd05f62dca26fcc65259a137c00e421388020ebc00e92cd0426152696a83b7034a078c1e58095064a12aa109c1670a9217040f38569185e2ef43a182128ad3059c28b802f07c230da2a4cc77006231b226fcbb9185a18fc62e41bf8bbe21cc42d81bf266110061d78beb25560ebc00e8167259a2fb400e8517005e2fe20bec3af003a100426f915927064aac0798b2b15e22ce492888ab0fea0f8c204817d15c5137e1d792ab16562cec80288bd115a00749288b3888032c041d7c2d30952040c18681a3033a03640a1421fa00a2c0210cc31507423b6a09bc1370b32164c2ca821f04320b0453881871575086610f81370b32165c2c88219030e0e148e0820d080229e21c2c32b069e007210cc21f026e164c2cb838504320ebc562820d14ad0e16195801d0b2616642b5856914e608348e084470026048c5978b27070a2c3a07fc2b7058221d445680ff09be2b521fec8c7164108b61168aee86ff12849c0404b8402012c1fe4137865600741a7813685ab0dfc422413789da0cac10f801d07ea15241d885c10aa2061c09b8579041a299452a870503990b4643988b9108a073209bc3bf07ea0c7c416813705a20b522bcc4fb15aa17042ef84df90e622e426f45498e221bec10fc32b077a15e400e92cd1fee49a425c84ed043e0b340bc8fe722f2378c2bd820311321522166c74d0bce07fc1668b2b141e0f8c27c8716859b16fc1058a4514aa0b3409541ff83fe2cea2cdcaed041628922bcc3bd0af205e47f391790b1b502c6f14579865600741a792ab1672082c53143c7878e03ea2b9c5970b322bca2acc06f27fd0b4e25481a3033a14a42c28091020602540e082d30335154e572820b1439152608281070b3514f6101828d214513fe3778b0c81ff2af45669261152102ce14680ff093e033c0594429a1f64ebc331856284930b94124842884af1a8c2a482570d4510c62cc859514e10d3e1df843085ab0fd418f925905aa0d84a0c834e89bf211455a430b86160f92238c4711f3d0ff60fe8201216a492a025d24b00961ad21bbc82d026d0a3e9f881fc8497040c12582ef0ca60a3a136c37704da4f5a1bbcf610d7a37ea0b4c4f702d1066e0cd93ec86eb28544228a1e86170f7c1ba4115820614f412582ef20023ffc32e8114849f040c185828707fa093c06f832306ed135e146911e89ab17ec2fb871c899b30dc3be8c3889771a1c35644b3a6a214da047c095011d0f162e184f704bd0aa645588b3103a1fc4189938b055105f614182fb24f903762798b20803b007406e83c517a2068423e817d27ca4aac7fb86d3061e087c5808bed0b7e2fec2f18bd9059a2faa1e2c01d01ba2f441e2811f16010f8642282cd8e1222fc3d082cc878b082c51940dd803a03745e883c509da17fa1e2caa304320e2e1048b0081bb18ac00ec5d7003a0e2c1e292cd22b2223407e81c1012a0374058c88d033a17549e991590e8e118c3c3906107864aac3bb821b016216ec9dd41458ed64de206ec38b0baa00741e293d3111a067406c915901fa)) (q (ReplayFast.packedGroup 6 0x2c0bf844b043a086c288803f0ce90186816809e80b706740e0811d0da214f2029c137160d00de67b81eb198900a6446915901fa070404a85d527a601840ce802901620c642d780d90896162407c8052805f00bc446915901fa070404a80090052175c058802f111a456407e81c1012a17549e9800900c2067406c844b00a6018410d92930a8d00be02d80cf006e00bc0048029068e02646118ba10daa2c4202dc05b006e033c0178099184e1b545d2405b806e016c067802f00121d341a38099163213fc45588b90e19033e0048029005e00dc067805b003a0d1c07580fb177a102c2e18c5124c222ac45c845b0edd03ee0f38bc118a605345f840eb95de077457e40cf806e016c00e8597019e211445e88ad08160c542df80eb24c21c6c5c740eb806e1cfc00e83ed00120d1c01788ad01d6079c3cc8be305062ec2075c6b31641033e01b802f00120d1c59d8c590daa2f22014d2d3020203f403081a706de00a201bc0370012123c04cc0910a9100de0048099006e4ff40c24037813200dc2e180cf0816002407581e700b603ec36688bd0eda1bfca1293fd18d503ee29292cd0df103ae04c8009068e4ff407d40cf801204dc00e801327fa304204cc02f00120d1c04c8037019e03ac2cc85bf25561c6c5d940eba7fa2bca067c009068e026420482cb003a0c5401b8845117a1d04a2d81e725562ce204cc099108a016c45e88ad005e4aac3a4843a8133002402d93fd17f9016e1868316806f4aac63b402f826e002401b802f259a30bc04c81730012009400e802f259a31b4206845b00b622f45de86cd03ce2cc204cc009259a00bc0128bec805f03ac0678137001200dc017816d00121d3409b8037036a307c1e18098836b165c1e2416d801205cc09b8025006e00bc00e83ed019e03ac0b681e70b2e211445e88ad0d9a3f8c3ab86d70d1e1a840da41db87421baa0dac3c5175505b62a6859702da22f445687570eaa1a3c36b86a103230f1458d40eb801205cc09b8025006e00bc00e83ed019e03ac2f18597117a230c45688571fc61d5c36b868f0d4216fc1558bdc81d716fc2a6859702da22f446188ad10ae1d5c3aa868f0dae1a841558af8819f04dc00480371872002409b8037005e033c012801d01d62f24204831503ce16fc1f685970e7e0a0ca2d881d10ea22ac7f187570dae1a3c35082ab189103ae0b98b3a819f00240128bfa806f16bc7ef92d505e206942c280fd053e147c07c801900c20254a25402f801200bc01b8025003a05cc06780eb200a22f407d81e7030a1b349668c30830b4b345df40fba59a2cca075d2cd18d9033e0048025005e00dc00e8173019e30dc42288bd1672079c3668bc6819f00bc63b4099813214140c2821d03c6033c0e04037804a2fe2017d3fd001100a628d8368804b14a425480b30b06068c0ce8318801300dc2318037004a0024311402581f613e401280370c2a00249668551026e00bca2c80eb036a06441f6802901f6175c0ed81f3108a22f4456853e83e74d245cf41db8c2a2ebc1fc8b69212e1bd20dac009004a00dc09b802f18c503ee0048025006e185409b802f01d64b342a88a251496295c07d88ab117200a422f4191946e2e4c6029349181903ae52c8c6717764d24627402f8c2a03aa012c009006e06440da802f255600940dfd2cd0aa1009601284f9003a170c2c985df0ba221cc45c8845037e3f7c96a857b078240520dfcbdb04262e9a017c1b50322002401b92cd0aa2170c2c9802906b60b442ef40299fbe06941dd80290af605dc85581f2804b145c0df80250cf6494401788ab02b622e442284f3147e0eeca2b4025837e170c2c985df0ba2293c3a580251fbe069496a83bb0dfe15eca18935a837f04dc5108a35057a28f20dac037001218543114191a59a06fc00480370aa216fc0c8801d255616c42e88c76832316fc2c981370b62177c43988750fda03ac0c885d114ce2f2c62d83e9017e12645c1830104460a841e983d509e1064609b8b9918120af460d40eb8e8a4ae496e900d036a101c075828d032106fe0048037259a18549558551003a145c2db8c77005e056c8a440299fbe0694316400980122ee401b800903b606fc00e817307d24aac6328029059a03ec63142cda8b214fc62641db837e2faa004c03703b606fc96685c102e600245de801d05a64aac1704009806e06fc00e92cd00120b349558c6d068631aa004c03703b606fc00e85c102e6002418392ab04250c1e2c981bf003a17040b992ab060e211445e88c3115a215c92885df09e6315a183cc59057a31da004c03703b606fc00e817300122f4c955865717b5002601b81bf07f200245fd83ad032e18840fe817709550b862c982e1200a097c45e84f3115a49445d942e19796195c5da42d397222e2438c8b84859b06fc9668bec8427164c16684f3057a084a166cc2b068630a2109c25f1875076e0df8fdf05e20eec2bd83cb07b20c9420241bf8a5212a4081857b0b0a068c0ce822b05c216ac00c417d8f0e42fa0b6c3ff0e1a2bf206ec3b709220e6a01bc03701ba166c0b680ed0bae05f41058a4b0c220314955850f0d62141c738417d806e03742cd816d163a28349a484de81bb4b3401b80dd04160b3206ec5c1006e05b409b817d037e4aac06e85d1167106fe09b8ae908021d8c9558b0882fb2c0c50584f90ba2) (ReplayFast.packedGroup 6 0x6bc0ec83db01b2112c8f6900b099d033602880570d8e079c1f685970e7e0cac01b819b15aa2a8c35d840d200a22f4456869d0eaa1a3c0668a950c7e516c55a833106660cb41dc87751dd103361fb830f0d96037c1628ab505020a5a02bc19b14ed014602880570baa153401b85b50c8a089c3c0934f01e2182424e92df0856148a028c0370336014495e8ad280a30cac0cd805115ae29ec3c693fd031e2b1c0b38ebc80af066c569405183362b4c3a0832b0b7e00dc0cd878d27fa12dc06383fb241e106ca33818f019a0e7c75e840d200a01446cb8efd00ae22f203bc63f152901a695e803680a32a2c2ec8a7c806f024c0858037061a007402881e9041e1f4480f84630336024c55f819b01260c3c186813701f62a8c034819b01260c3c09b80fb022608f429285b31d6a1b8403f80b5027e04c409d858301de3bcc0fe8433264e01dc0b4812d08d903ee1c381fd27fa19aa028c037061e066c15b809300a20574373876b157e024c08986b115a62a547ad947c80a3066c1868050819b29b45528a9d07c22a62046c031158501a604980fb0b82044c034871b15ad00de01b808d08c6066c1b9809302260adc2e083f901f6485406d80ff0bbd023601b819b0126023400e834f155502360cd8093011a111c1b981a8811b066c15b80930bae06d42719159111a03cc07e8101032e033404683f72726453420b40cd8b7617543a384a106fe0e54215832f0a45023656580930226170407d80cd00d20232066c09315761744560408d819a2b12034c5d10ec62a3a01bc03703360adc04985d7088e14a425485830af6044c08a81db27de3ad437083f901f219f405a81a10ab201d4034850b1ffe0234125817b0e5a068c2a041dba7fa066c0498447035304f455f8ad315aa3d6c1e38a94827b1b2c39b40378336024c00e85d7022600dc9f78eb50dc2409423480b503420404285813d03fa01dc9fe87310926068e2198abf01df2b4c25a8a94806f06d40d4888d032e456407e80f30baa138c0cd8095056e024c9f387870d16095400787592672107c07886ff0e5203bc117839f0d6e095c01b81a3150106d60cd8051835215840cd809300a21704089825e8353066c0498aa28347068c0f381a9050603141388e59059e397a0d4ca8b0d020c54204859e8347068c5354037952e2adc53c81e7006e0e9a0d1c681207649820d0c10103fa01a40a4419b846600220cac6bb030906262778520830b0c540ed417f8e120b520b9c3b30971047e0d0811e82df0fac1a2416d8b3a0a620aed2ab02b905361fc83b0823716741e8411389ba106207dc4e508310146028843081f30fe494840cf87f20e0204ec09108f9026600e8bce812b0cac00e4021837a0082049c1bd05810206251811a80a306f402840178612005a03dc3ed0ae900660498fd70031019e38990c50bb60e5c0d482e680c3059c018405b87d2088c1d0833e80a72c2c1118ae6805f0eec84e819f003100260299159005e17540309375003a223402d800925564b349c181370bae143c1ad86b1265603b41e187870d163ee473b80811ee2141c08c82371c3a3bcc9928a8480c305f4029405b80a6002401785d70e8e17549e9888d033a016c28e858907861e1c345817d010202749c387f680b716bc2c7849f0631014e0178053259a0eba029c0092656016c105805b00a64aac358802f06b6175c28780ed0a0e39c452680c51451016e9558053005e283c5908af126922ce2029c00909fa014c96a8fdf0b0a160c1db81a5001216bc01785d7255602540f180eb00b5014e030820b00a600bc522406187864aac00480530b5e00bc2eb809507c606947ef92d503c603ac2c1858500b742d403387f725c21ab4300831104a21a9a029c05306d600bc00481370bae4aac1e1809500b6018436b92c70622093479a872b00f6154c7f188ab1172082c1ba406180b600bc9bb85d700120f0c04a92ab06d616bc03081fd0402078c85a858300ce1fdc73e92e116aa110435685370c0240d415d406180b6007418a802f26ee175c00483c3012a4aac02985af032e070404c923907ba018422085410b064e1c3fb868f041629944228edb117a0e8445693010aa501861f585990b5e04dc2eb85110a6e398477980f900c207ec05484c906da3acc0f58e74813300bc02d831080c3080c2c191071cfa056c22481ed016a018202dc5d7001200bc1e1809500a60dac2a6813701d6068c0ce81c1023a0a3426b8203016a160c2c380990dd2016c07d819b0bae002401783c3012a03ac0ce811d0406160c0d1836b026e104c39c80cf0cee40b412981d30312082c50d40fb832a1c7204cc3c30012014c2cc836b005e04dc8838e7d02b6110404c923907ce07b407cc7c5117221140ff40998c3e104c04c40cf8bae144429b8fb281330f94194943280a700bc0298b01141e2cec7cc8af080c31fdc25d911e80a70024017836b0a9a175c1e1809501d601842eb8009005e0f0c04a80eb033a047410185830382135c955805306d615340678099045a15cc57986d70cda22f2075c4c502de077a030c1a3033a4c9408e82030b060182067c5d7001200bc1e1809500a60dac09b81e3033a070408e828d09ae080c2c18099258e016c1478ae30826109a04cc197062a04dc73e90b70882130429b8ef31f5e0cdc7458edb1bfa044c5084095801a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c3a680090ca2179c01690330c1a3f340a98289003a03cc08a815b006205740898bdf16d2313c0ca8c20822700a4089838317d505760148153033604f60d283b71fbe15ec80a833b03c504562a18de280d307f41008105020e160c2bd854480a701a402981151672083456985c3005200248198fcd28b204f427c87330bbd0456034820d022a4aac53b4115822a01a20a9c0290c760022034c069167201a4507926b0052066c02984b7003a01641f18a7716022cc480291d7117e065c408846115c501a6034807714c501a6034824680a700b463b8053041a00b40a992ab14f5054e02981158216091a029c02d02ba054c0ae8385005a01a4014819b14f60fec01b85b51616031c9fe878d031e045493880531d3905760168a67048e28420a9c077167905161dd8144829b063c4fb89f50d061b3a0a2c1a501d718a4075414187f2159209ec0290c4e002209dc013159504d60149004825b4b340a641278b6e0fe480b91491052054a08ac16302be2cba02cc02900b1044e0168c6481ff00b459d40fb805a2b52049c02d14c902062df80290ba101a60148068805b1e1c0168061010100b60408509005a118c0498029026e00b451d4093805204dc190402d8102142407d8093041208340168a0e81f700a40049159111a175419580810f0e091423193ab0d161d7420f800f0e5245ec372822f04d900b68ac85b7005a2232040c01d01021e0c1fd832b266e47fc271888d22b20bac0fc872304de0ac43af4081803a03ec04980ff24de020408982451661044e10480fa810300a407d809301fe49bc0de87470a9a082408985e10baa1e1c9d5868b01e24ce49a786ff0d6e1a241ca85af16022b7c587808115d9044e07d8209012603fc9378b3881ff03ec10680fb08c61c3a07dc0fb038e03ec00e832b051503ee2318029001229dc1058a0500a2091456540cd805200245694077819a00a61bd802901f6091c07d92ab00ee0aca07dc0fb00ee0744231832081f701dc0148a3a80ef00a403b824701fe083407f80fb214104460b18b2a81ff03ec07f407781f601dc0148665041a197a07dd2ab0ef60f0c93a807700521994105852e81eb0c5455740b1a07a2c8405d8bb080ef00a43bd824500ee04440ae407788c601dc32580fe80ef00a43bd80f12756456407985dd0d6e118c1e7817d24460f9c1fb82f90162082c07d80f516022bc439f8315081201da058c0b103ce283a07fc0290c9d03ee1058b3881eb082c1f140b19452298c5228a330e7e0c54280408186ae019a03bc0f505060bf42bb82de80cf0e842bf40298ef600a4058841e805300a404082b700ee019c3bd83bf03a22d6c1fd86a90b6a519c3b0872f016202949078388816301dc186801c810f470c20882b10dd901de3bd8077241e0fec0148081056e16d43b0832b0d521a9411885dd01621cbc1c480fb010e029207dc02901020adc9378ae304122a1a058c77b0835021e39783891bde0504a144081a55601de033802900ee49bc2978209259a197a03bc029259a0ada014c02900ce139c3bd85dd16ee12dc35f920f07f64ce4955824d08b61b1ca33841d083601dc2da87610e5e3eb40a08dee80ef0084565407385f60a0c1f5822305461fac3fa84eb04122ac2033c06700e649bc12280290abd019e03982450ef6488c1e1929908360f64033877b061a48fc014830f0bba1dac12e814504b62dda039c245005201dc0398c5080ef1dec2eb9223048a456412e80fd016101ce0408aca80531dec0148061861a08fc20f83db07721c52014c01d010e0fec3bd9211010e4ff4039802900c203ec1048061005201cc07d81e70ef62ad45518ad5267201da07dcb3b07c629dc2898b2a810f0184039852f0052082432f4073a7ce0074014809500c215343bd9339060a4cdc07882eb22b2223437f86b707ce03cc0cb807307162a8a039c073156a08241f14073881216fc2ee807303ce082454a8ad3150e013e17d804e80e7021c53b4067876e019a014c77b0052478c1db83d9079500a600e83c30052093495586d30a72133411d83a11e3100a63bd85dd0051013e11182830e7e102418a83a125021d3c1eb4029a53215342eb93832672007499b80f104aa45644468029269e01cc0ae92230786445407e8135026204e40ce86fd0bf202c41b384cb046210b4222804f04b60db47cd8b66816b145c210843509b62122043c53b102620543d188630aad01ce039933680c31dec03080fb0b724994347926f010e48c480a9149004202d40ad80ff096e2ad404a84ad152a2a1c9578aa281ff075407dd26f253a198403080950ef60ae2046c57b03ed01863bd867c80a7014c57a405980a20074104854d006e066c03087470baa016459c85e101f62caa02cc06100b200da030c051003a082458085bf006e2cec8028061117a165c2f083ed115a097c0c8818916550186028801d04122cec59c84c3096e0f8a028c19b00a200745558057806e093c09b4051806e066c028805700c2049c1aa815b0119018602b844700ae17543a380510a9a00dc0cd8a7700c22b0c07dc5af27ce0e5424e8787269d015e02b80cda4de00da02bc05107da1d3439f85bf006e066c02b81e700c20334254819702062b54561830d01de2ad418a840b108a1c2472d88bd04721abc3cc40ef827a0c3429485850af612a405982f1242a) (ReplayFast.packedGroup 6 0x2b460c80590f2a2f4436386bb1d7502b60458aab017a303c2ce80590b9e1d1c3c280f10d6e22349e980d3071a28ec0a883a9046a02b46038c03016a2c1a069c0590f0a03c43a3808b1556173c44693d3071a05440568207160d02b62e785ad09b2055c0568ff4817b02f4583805901a6022c555922b01bf081c51d40bd81a6037a045c0d3041e302c9668c0f0a2e0164859820d147607d458381e70b3a1d3439f85cf0bd217b42d484ef180e02f410980f11832171c95183f70116159a109c0f30d6e171424c886b2875083e02c80d30fe508362f9805880130024207420b801250e2104c0090de103de00480f683ff002419e41fb801210620fcc0091f89020e004808283e70024a2941e180122a4a0eec0091485076e0048a3083ab00245c641d180122a820e6c00917e9071e0048bd6837f002460e41b5801230d20d6c009187d06a60048a52834700245f441a1801231820cec0091881066e0048c68832b00245ca4193801228e20c8c009182906260048ad0830b0024567417d8012289a0bdc009174505e60048bb682d300245ba416380122d620aec00916a1054e0048b48829b00245b0414180122dea09ec009165104ee0048b7c826f00245b8413580122daa096c009143104ae0048a028253002452f412780122f8208fc00918a904560048c328227002463a40ff8012298207dc00917ed03d60048c4281df002462240df801211ac60940d380121e4460940b582c202d2066c7850cf2033499b8729046a3cd205fc0d315b202fc56e40d3817602f45a240cd8f0a473c094856c818f035c2f84051801201445eb409380122cda02fc70b090a06b2029c4c1237500c63b480311f5211dc7c6403188f64f1a017c1bf0033014c00c817922f23f9c30c83bd0b19006695280091826002400c83f9265600bc84b8031078610f495084690ef600a404980c70b6e45240ad805f039a0e840b68c5e80bf00241f68b6116e2017c5be40c780120be43a686b128a6025411182430ee60e84612409580122d845be863316d5024e00483ed17462edc5e2805f8dba1674033402f8c4e014a00cc05307f215342a782f723c60edc84b8093012a00dc11180c70b6e405c58980d3229200bc0b58725049200646e6851100bd031e004874d280e1ac48b840958012153c5e14093801212dc638408780120782040c0091785014e0fa800900a6047c6094073801231c2033d3cf0ea901660048c1280a707d402940518012014461a405785fa0a0c34f40538012014c0f4843d00520784995877b027a0f8c0088845117a22b4928801c80a707d401840518ade309201bc00916f100c600492ab18e100b60fa802980122972010c00917e500760048c5e802f0a0c19a401198e600260088021001200a400b820900a204ea008c0170412002455180090042005c104802900a2004456581b7005a00740f39005117a2ad43668a948023005c10480091546008499c830f07ee105c39686cb005200dc06f802d0012005c104801d012a00441f9873f03ce103480288bd115a4c04928868f052a0b148c58281272e1e6473e80f4805b00b4004801704122b52010c0090c9a005a004c0290012189c00b820b0052066c51980290336008400480170416194452d8011003a07a450d81350d7606140a98a44804300a400b819b03d2044a008c017004200c410480290022004c028926b1599004600b80210062082402980cd00520824028801d012a00dc016874507f616d43c684b700220dcc89287610836180c3478723010e2a7c22d8a9100e62a0a029c029006e031c56940318412082c0f480290db20fec018878d0d7e4ff491a82dd28ce0532018c209041627e404a81e900521e3425b93fd13fa063c34186e5049a0a6a010c0170052082c0cd92ab14c5005e0298031002e00840408059160e00a402b40598102008402c8013166200a42f080ff09860f8c0168029006e1d340778b2a80b3020401080290026014453a4021803a2c0453b808101fe01641f6802d004202542cb8029200a22f445692510eaa1b5c59891d700ce2caa040c55514ed019e2d786c2802f00c4029801700cd01de03a84be802f01dc0168029002e00841068fcd026e28ec016802100ee1d3409685e7041a00a42f08093098629540a081cc802f00a400b8fcd026e2aac00b83f9105201dc27d874d025a179c014808101f62b0c0a09093098a065c54382190399005e03b802d0052005c0938137151227ec5568115154d049e18184ac802f01dc2eb850f09f61d3409685e707f250341958081002e425c77981270b663ad403f855b26ba4d6ca0b858703fa0f949aa914d071e08a45434127805a2aec5008ac7151e045605f83c6802f0fe40168309242a005c08380551585019e018805300ee02543a6802d025a00742f383ed0b7e019c010820d024e4ddc0498115026a28ca08ac597005222f446188ad10ae1d5c2ef868f09de12ca033c12d00ee03ec55184fb0e9a179c2df85970052097a018c0290012189c0298031160204540ae801d005200240cd874d0ca2179c57183e302561c2445f881100cd0576014821f02a70edc014800907960f7c7ef857b0b06066c96a944d26ea069400e83ed06560fdc2cb88bd115a1d543ab86d70d1e077c0f18193067615048c582c6822b00a40cd8113805a07fa018c0290336)) (q (ReplayFast.packedGroup 6 0xd22023d0250ef611a400392cd019e07ec2e9820100fe0c9c0db81f507f207cc35883bf0e62425c299824102c605340a08063026d002608580070ba6080406781f5011200242878afe801300240fa83090041008e020803f1bc5005e6db81211c31002616587670216001c8e180f30ba6080403f80cf036e4b340fa83f926ea4d649c380af03e207dc85485810692105c20d82f90ef6014432a823b00a9001e0fa80230aa200640238077000e005c9aa93590baa01c40e8812b0312002402b81e080e301dc02380230aa207d4038807b03ba076c38486bb28da1d6c45f81a91022061c13d819280f701c403b80230aa20064023801726aa4d642de819703ea02343bd807b0132071a03dc08d0ef601c40038047004615440fa86bb1f3205ec261875b032a061c055407183ea01dc01185510032011c00b935526b217540084017800e01dc02380230aa200640fa81fd040222342bd9015214e0cec038807b002e40943bd8095015206d40cc8084815307d40118551003201dc003888d00f6005c812877b012a011c05481c71f3205ea04ac1d103123e640f0401783fa03cc446800700ee011c0118551003207d417c809503a20624004801703c1025603b8023040215ec80a833b111a07d404a84150d8e082c0e140a98152008c2a8819900f608042de800703ea1c242618845117e1e847f580ab030e3e640ca40ab9f3205e2054c0230aa2066410085bd111a01dc0fa80fb01331c242618845013222fc0c387a11fd6068a04ac07b011b07d40434085841204ec03e8dc880f707f4079888d000e01dc02380230aa200640fa83f9025607740be81db01fe02a414187090ef64a2419a4007808e008c2a8801907f2001c00780e10b45001e011855100323f340fd8077008e07d41fc807b08361dec126809526aa4a54042819703ba076c09683a5276608ec0bf80ff039245640038e9e810b07d41fc808502a203c4069808c810b03946f1407b80463f3403b808507f2011c06a80d10046154400c8fcd03f601dc0fa80ab0526108c037914901ca04a432384030b2207740ed80df03521024140807b077e064a055c3f9008e0354011855100323f340fd807703ea080c8ac857b2292054405582af204a1dec02880d3015301dc02380230aa200640fa81db015203fc35d8187019502ae1fc804701aa008c03b82030af645240a8858722b20e7c2a880191f9a07ec0fa83e50626034c10580112132077203bc04707f202ac82d828701aa038406880df098a191c08e80768157011c0118551003207d41fc81e90156503406d841b0ef603bc07e801107c6061401b84c30e120e9403e80591c0e50dc26a871f06264db207ec023005903be02380230aa200648ac888d00de0414171800f01be06ea06dc02303ea02b620a80ac81ab07dc083857b27a502ae23483bf0155032e3ad81a8815740943bd80470046154400c81f503d2118c0c2801100b2130c1f140a9825607740c984c301fd015609a856f02b9011e02a888d004607d41fc80ab1f9a011c054877b002200840408f99005102a6188841c808f01540fe82010af640540548621008e0fe408e80df05c64852055c055012b07f4100857b202a02a4310804700460fe49ad8085023a0a1c06f408583ea08041fc81fd0af64d6c80a944d01a600a202ac0230aa200641fc81b327920fe40118551003206cc02a82030b0e15ec80a9149008e07640559083215206bc32380e30e7a06bc0d980e303ea008c2a8801900aa0fe4101857b202a191c2c39149008e07640559083215202149fe81f2810b0fe40118551003206cc02a82030b0e15ec80a9149008e076405583e5229a06bc07181f50aa200640fd8085039e3dd2042c50f1b72386408b802880ab008c2a88019035e06cc07181fb03ea108c02a8de30c8e22641dc81f30d6201d63b881cf0396371202ac3b907f20a4c03a808503ea008c0d985510032152c02a802903f22aa2042c1f70b0206cc0d78183010901d60fa8023035e06cc071842300aa1ac40f98fab017a00a202ac1b3004606bc07181f50a1d008e1fc8055024a008c0fb857b040604e490a405581fa01d40fe862102020b5c02a407581fa032c06a80db24de07d40ff81c100aa080c8ac857b229205449929257037601d4077813f08d240943bd8731077e07140f986b1048205040b4809502a503be0ff8149061a1b1c10581f30d62085202ad26f03f603f406580d501b607d40818101026204cc02a8899095611a481280df052217e422a84630e624b5c018820b033a03bc0df875b035903f61fc81f103ee15ec101820101fa001c0bb800e804707d41fc82f1024a07c40fb857b0406080407e80230422010407b814a824b0fe406a80cb07220812083c1f103ee411c0c5405180a20772078c203000e0802072c10b01a205d48a440df87f2037c101820102aa001c1f285812291037e1fc857b0b0e1f748a440d381ca042c04380d101c20894295801903f60fe432393d30af6161c2ea91490a1e02f406980df082a03c4143810704c20c2c26240f1844a042c363820b06a63d540928e1a81bf416c363820b1edd034e112839f039e416c363820b06a6386a05ec4f5023d02d618a815f288102b604380288117122c022845280b301640458515182d022e02c920900b207d4605808b15562c1c0c7816101be) (ReplayFast.packedGroup 6 0x6bc36b843f28324db4337818c805f0ee4017877b010e002403e80f7083d01f6043809d001100be017809d00120c7c1dc9383266609e48fb801104721bfc17c93b5000500be01780f705ee0164017802907da1cfc07b83b90126079c2d286cb079a00fc040801100421b1c105840d200a22f43e388ad28b64c047f18333065a07b414e8f4a805f016400480870f0e012c008802f01263f7c96a85830af603cc03e80810a9e00dc01086c726ea401417f856f117a195402b88ad04720f2492893010be2031c00e868f0e4a19c4379407d81763e6401081450a4e0072038c07d03f501a68b5806900e2384a03fc285031d01f60c785fc80ef0c348f8803f88ea00dc01f877b00c100fe01f812307720c3403b843705ea0e4c25440778122048c0fc403f87720c3401f929107b647b201fc30d083e0c3494883d9072e0e64176807701661e4403e84470bca141401f407d84ee067c047814280ef1e4403b407b80ae2d2c34c8b7e80ef0c3494883fb07ee1ac40f9812307b20e5c17681c501063bda02ac05902be015203ac8350bd101ce1878ff880e311bc70f406988f611c2033c1390405018e1f980570b421cfc0f9808126020a0c06288b50e020aa202dc23b04163c7a02bc11f0f22047c02d80071642015c10381fa80b748ac004405780b6015c02c405b823e016c9098c2680b7047c28a8c57000e2c842d283eb023e17cc90492a30012312c1fb81670dba2ec405d81ed0f92201c02d8b6c80af18dc08f405582220162014c1ff00e500260048a6300521e2c01480090962298a004c05700b2015450280290e9a173c3c8920914aa00245229211036e0fdc52d8a2920de07bc6f9400980ae0164014920914aa1b743c88007141e0154502815f07e616946d881970e9a0e8c00483150682200c404880d10861e9408d8c8714b64b144dd8a650b52102c526850706fa0de43488695095e030c05c92350e0614d428c8a3280af010c01440558052015431b805880ab001c50780290f224a8c904816507ee29542d48a2924ce2932025c7910f1a01ca01fc4a902060bc40d7803f0292012c0a1403f85e214a42c2857b020648541ed80a105e60bbc01f80451ffe40040ac8147099e142a025c0d90a1501262be908e80871e44427401f803e0b94859401f8612121c84f87910216059421285a90a1a025c02e4017810e1dec0338edb0dae065c0344003809200841848017006e02040218051010e1dec00f8003061a0c2417c8185010601640398243023e015c08a806300aa4b540d2868f05c60ba406e804b0d1a1c7c39280d708861442031c30d003216dc2f3914902d606e4071405780e6021c3bd83a100ae4cac2db801d2292056c0b64057862a01cc043877b012605bc966801d0a561e1c0088edb032e03aa021c051010e1dec00f8003061a0c240c2807307e2010c0f99179012602ec96681730a56045402b87870021015e2d2884500ce22f436b87c7076a0d92021c07300a20614043877b003e000c1868309008604543c380570022024c98092cd11564f342954057a2f23f9c15a801903e61ac42be857b0e561c7c2f3827f04b101461038007012501260288017802e0082021c3f5063e0ddc1b0401f861a02b2001c30d015a0c24001927f218647ac8fa9181238e005c0438413212e007c01b80810126016405d804302ce0074a35941303e5010e7218e3d04fa36aa00fc0170612000c8c091eb218649fc01b827505ca029a00bc30d0051000e186802900c6015c1fa8309230e0c3400380170006007c01b400380065204024918526c2039c2fb85f922b20a3423986c126f5007e00184cb0a22119c31c820305c60b94174807106460d2c1f2868d00860d34a07801f00ee01d472a8db504ca398a03ac2e500ea09f41348e5080eb000c038804300ea36ba03bc00300e2010c17183e5069a0d2c08c807700ea36fc0f5809280ef370c7078e2d03d614b409e407584ce0cac00182e305ca01c41a583e500860d346f58dbd073a3782038c2e32772047200bc1f3006e03b405e850f002e39c47b691dd23be043c2fb8fb51d220b241338f2a80c7043402bc3f508361dec986931503e20c243478221061a0be435f8055810200a4039809301760a9498040518f1a021a026c019094a179a023c5f727e900b61fe8af08047141c945802880130e8c18a86dd23e5001e02680070ba608040d893d3238607d41fc800902e212ac11580f70046011c0fb4009801200b2026c00903ea00a41fc80070ba6080404481f10362470c0678327036e07d400984ab061e093402682c3014a00da004c007048a07d402a80870ef60fe400385d3040202240fb858103e2002408592cd019e07ec03f93d323860c9c0db81b502260684031819100a24f2409d807d03ae09349d980fa80ab07d40438007019e042c8e185d327a60c9c96681f50ef6015416581f30d624e1c9ba809b002d015602a800703ea033c19391c300e20894011810b259a07ec0f986b10a1e02f475881c91c31015600381f5019e0c9c8e18071044a008c15381f30d62005a004c10b000e174c9e992cd07f24f2400392cd019e07ec19381f50012015402b81f30d6201d415380178216143c05e8017023239c2038c105024e07349a481d480af1054043405587f2001c067810b238600249ad80478afa011a028c211015e))) (q (q (ReplayFast.packedGroup 6 0x98c391847f00d10016028851b003601f402b800b077e0004019801f000a11e401a87230041000e00b80028017014400b8029003600cc00f805b008e01ec0408043083601c41fb8023003a000e05880088003005c00c8001001600ac0124001800210bc00640018036005c22b80030022006400a80170a1a000200cc0170032009c286402f802e0022015c3c3014500a600f8048804f009c398806e8007000c051401f80b2018c00f80170016025c01483f700ee0c42014c01b246d002e023800a803f0f0c0f281e3000a007a010c47f00990076358802d1cf5000600e800100490056013804e801b4794030400b802e1432000c02108ba01cc3bd80010a36004402b858f002a11443b2800b0019008682c844d0056113c2fb90770049007e00d801700b20084286401382323902001c01300060162009c3c303564b4a001c3c3000601049d14003834e004c00b809f091a12141e181df00060d74017801f00523da200fc017003e027a017c02f1f0618947d2402f8c3a186c7c240299e4e3e7c32482671d8600dc8754003802e027c242848d00523e7c001848500260f0c0de801f1ed2158c7c0802f007a0eac38f8fa0805f0d7c7614029890a3bc200fc05f0851004e008801700260174355918880270114009863d00ca00a2009c017005e3bc400b802f07863da400f8017005e01140de8f9f00723abc0e980791d86004c244918900a63f740358e6d1f4200c47934039802e00bc00f8f9f04e601141e1815b0072463481f92ec805f01140368481013d003602b802f001a00ea01ac51b010900c601a8371075500663988018800700c4001407980f2000a017c02f000502168ad800280430084001403f807e000a002c0050005020e22c800280ff01fc00140818a2a000a03ec58b000501ee90480028087010c00140298052000a03bc425000500ce019800280eb0d6400140738872000a037c165000501a6809800280cf36c4001406590fe000a031d079000501868a0800280bb432c001405ba166000a02cd09f0005015e2d3800280a3173c001404f8bd2000a026c14f000500b601682070a0d012e00185870b0215c200ac5f70096005481c404b8bf21124250404983f6011e00185a90c0d00fe084806f1b6100de3648885275900c62e585ed0bd212149cd402f8b4e511a002c2170009008e09784d0803f18bc04540198bda000a003c2870c25001600280c90032001c24980250a0645a2003c79108ca1ce41e183bf000e48240c740198f221cec1e183b9077e008a002c0cd0192157400f8721000a00bc02687210f2200143949037019206944278f3504d64b341568e4f0032002401b805d00f500be394855d0f22001c427920900e1007e00f83c307720efc3978023800e063c3ac85a70d85007e2ae80c9019a19e43c8873506ba00c4727927501da173c4278515216648242f6841f09a61ac440c8483031e512401785e7004600dc00f807a806f3d6405f8e7a80631e4479a402f8b9601d2011c0231eb23efc50f8709142900a62f790c8804f16a4001401d8062125c00e4025892a01a400ec0f50f2248ac00e8ab9000e2c6c1038008804316a40b2401d8006427c00d92230b9e019c953816480371e440014019808e18d438e40178be6000a009c049000500462e580038022021c001800926720202008c7870021000e00880070126079c01781150006061400b83a3010e4cdc00486ff00520064223873f074e0082008c017000e024c1f581e7005e0454008877b010e002401493390102018401b804f0041004601781150022102c3a08017000e024c1f581e7062a0cac00181850986066c2e980130042401445e88050f321b3405a8281010208841fb805104024f4c00481b1004e03dc15f40138022005c0018185005e0454261819b00260144004401780060614017811500b2005c0048037074a0efc276834f0d8e0084126805a8033000c0c2802f022a065c0cc91d70335005e02880038786005c00c800901ee13b4001401980061e1c0434017879a000e012800300224b340cd801b00320094010802f022a0024043877b108a22f445687c701263f3c82d841700b202041f383150176012c64385a50eaa00740f68339002d009600892cd0336006c00c802f022a0024043877b108a22f404981e7007e0be4012403f805e045491c8ff707ee00fa012c01b0012021c3bd92cd033600bc08a8011108a23043fc8667006d006e00d877b00c6213c07b401b805207fc966819b005e04540088845117a22b400d802124d203e482d805901264944980801d004a07ca00dc01b00e6020200dc02f022a0044966819b108a23043fc88bd115a1f1c01485c708161d0414183f10c66015c937809303ce16949808fe30f321b3434b86930dae0c4c18e831b00b20fd41b1815b030207b400e80b7053a030428b801b098e0b6427082da80c71dec911403f80b21b34040402f805e0144004802900c601641f680f70e7e06141dc841f0d961e1c01f84690ef602040088021012610340f3815f0b4a1b1c1059005117a1f1c456945b03da4c047f1829d065a3d2a028c0510309018e014873f03fe0c7c01783b900ee0fd42f591f70d961e1c010877b05f20204008840d05060fc4003820b0b92024c802806503ce018c45e88c101e622b43cc87f9040607f47f183510b06) (ReplayFast.packedGroup 2 0xc00b86b1005a3912008c005001b014400f800b077e006c0198001010601540fd400980a2007c00d803300160efc0028001010607ec02a8051002e007c005805b22324e1c0008245003600cc1df8005031e020c0fd8009002600ba004c0170d8e371c00482070d710016028800b0002006c03e8005219e)) (q (ReplayFast.packedGroup 1 0x1ec04093d3009601fc9aa800f229a00fc074800d000e000a002c051002e007c00d803300160efc002818f0002020c0fd8009002201d491a80ed0007) (ReplayFast.packedGroup 0 0x51002e007c00d8033001600041dc83bf010607ec002805b00ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28779 : (runProg 6 (evenMask 217) (s28779,get4 s28779 0) p28779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h79 h80 h84 h96 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),Z4744,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨(R u93 Z1533 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z160,Z3767,Z160,Z160⟩,⟨Z1042,(R Z4943 u84 84),Z1042,Z1042⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨Z2705,Z7030,Z2705,Z2705⟩⟩,⟨⟨(R u79 Z331 79),Z4084,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1213,(R (R Z5111 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2048,Z6276,Z2048,Z2048⟩,⟨Z3011,Z7556,Z3011,Z3011⟩⟩,⟨⟨Z501,Z4451,Z501,Z501⟩,⟨Z1385,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1385,Z1385⟩,⟨(R u109 Z2316 109),Z6608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3291 124),(R (R Z7734 u44 44) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z4800,Z883,Z883⟩,⟨Z1659,Z5673,Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3848,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1116,Z4974,Z1116,Z1116⟩,⟨(R Z1920 u103 103),Z6016,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z7226,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4175 u56 56) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1286 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6416,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3080 124),Z7587,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z542,Z4571,Z542,Z542⟩,⟨Z1415,Z5448,Z1415,Z1415⟩,⟨(R u45 Z2337 45),Z6668,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,(R (R Z7779 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z953,Z4842,Z953,Z953⟩,⟨Z1749,Z5774,Z1749,Z1749⟩,⟨Z2575,(R (R Z6910 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z264,Z3884,Z264,Z264⟩,⟨Z1143,Z5027,Z1143,Z1143⟩,⟨Z1963,Z6092,Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7355 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z398,(R (R (R Z4299 u56 56) u84 84) u120 120),Z398,Z398⟩,⟨Z1330,(R Z5314 u84 84),Z1330,Z1330⟩,⟨(R Z2183 u108 108),Z6480,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7626,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z567,(R (R Z4660 u56 56) u120 120),Z567,Z567⟩,⟨(R u124 Z1455 124),Z5498,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6757 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3427,(R (R Z7826 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z995,Z4897,Z995,Z995⟩,⟨(R Z1814 u103 103),Z5846,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6984,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z4023,Z290,Z290⟩,⟨Z1173,(R Z5083 u84 84),Z1173,Z1173⟩,⟨(R u39 Z1993 39),Z6164,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2967 u60 60),Z7511,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z472,(R (R Z4354 u56 56) u120 120),Z472,Z472⟩,⟨Z1355,(R Z5358 u84 84),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6552,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3207,Z7677,Z3207,Z3207⟩⟩,⟨⟨(R Z615 u108 108),Z4707,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1495 93),Z5554,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2469,Z6808,Z2469,Z2469⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z790 16),Z4755,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1564 29),Z5624,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6838,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z165,Z3795,Z165,Z165⟩,⟨(R u93 Z1076 93),Z4953,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z5976,Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z7103,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4106 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u96 Z1229 96),Z5125,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2074,Z6360,Z2074,Z2074⟩,⟨Z3018,Z7563,Z3018,Z3018⟩⟩,⟨⟨Z505,Z4463,Z505,Z505⟩,⟨Z1394,Z5422,Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z6624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u96 Z3300 96),Z7742,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z907,(R (R Z4809 u56 56) u120 120),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5678,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6868 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1120,Z4986,Z1120,Z1120⟩,⟨Z1936,Z6036,Z1936,Z1936⟩,⟨Z2780,Z7243,Z2780,Z2780⟩⟩,⟨⟨Z372,Z4187,Z372,Z372⟩,⟨Z1304,Z5173,Z1304,Z1304⟩,⟨Z2146,Z6432,Z2146,Z2146⟩,⟨(R u124 Z3087 124),(R (R Z7605 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z546,Z4595,Z546,Z546⟩,⟨(R (R Z1435 u32 32) u60 60),Z5467,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u109 Z2357 109),Z6696,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R (R Z7797 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,(R (R Z4864 u56 56) u120 120),Z979,Z979⟩,⟨Z1755,(R (R Z5785 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6948,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,(R (R Z3958 u56 56) u120 120),Z270,Z270⟩,⟨Z1147,Z5042,Z1147,Z1147⟩,⟨Z1972,Z6116,Z1972,Z1972⟩,⟨(R (R Z2838 u103 103) u120 120),Z7489,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4311 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1336,(R Z5322 u84 84),Z1336,Z1336⟩,⟨Z2187,Z6496,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7638,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z576 16),Z4672,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1473 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6766,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3454,Z7845,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,(R Z4905 u84 84),Z999,Z999⟩,⟨Z1819,(R (R Z5853 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2628,(R (R Z6994 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z295,(R (R Z4035 u56 56) u120 120),Z295,Z295⟩,⟨Z1184,Z5089,Z1184,Z1184⟩,⟨(R u39 Z2001 39),Z6192,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2975 124),Z7518,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z483,Z4366,Z483,Z483⟩,⟨Z1359,(R Z5383 u84 84),Z1359,Z1359⟩,⟨(R u45 Z2297 45),Z6572,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3216,(R (R Z7698 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨Z671,(R (R Z4718 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1505 29),Z5567,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6813,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4767,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1645 96),Z5641,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2519 113),Z6848,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z174,Z3811,Z174,Z174⟩,⟨Z1091,Z4960,Z1091,Z1091⟩,⟨(R Z1866 u108 108),Z5992,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2742,Z7147,Z2742,Z2742⟩⟩,⟨⟨Z356,Z4119,Z356,Z356⟩,⟨(R (R Z1250 u84 84) u120 120),Z5132,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6380,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3031 124),Z7573,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z509,Z4487,Z509,Z509⟩,⟨Z1402,Z5430,Z1402,Z1402⟩,⟨Z2329,(R (R Z6641 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u124 (R u96 Z3309 96) 124),(R (R Z7750 u44 44) u108 108),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),Z4821,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5696,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6874,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1125,Z4996,Z1125,Z1125⟩,⟨Z1945,Z6060,Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z7267,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z382,(R Z4274 u84 84),Z382,Z382⟩,⟨Z1316,(R (R Z5179 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2158 u44 44),Z6448,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3096 124),(R (R Z7613 u44 44) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4615,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1440 96),(R (R Z5477 u56 56) u120 120),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2361 109),Z6723,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,(R (R Z7801 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u84 84),Z4875,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1761,(R (R Z5803 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6960,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3995,Z281,Z281⟩,⟨Z1154,Z5050,Z1154,Z1154⟩,⟨Z1976,Z6132,Z1976,Z1976⟩,⟨(R u113 Z2928 113),Z7496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R Z5335 u84 84),Z1344,Z1344⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨Z3173,(R (R Z7660 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R Z589 u44 44),Z4687,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1478 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2420 109),Z6795,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,Z4912,Z1003,Z1003⟩,⟨Z1825,(R (R Z5864 u56 56) u120 120),Z1825,Z1825⟩,⟨(R Z2652 u60 60),Z7011,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z299,Z4047,Z299,Z299⟩,⟨(R Z1196 u95 95),(R (R Z5098 u56 56) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u39 Z2031 39),Z6216,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2985 124),(R (R Z7532 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z491,Z4395,Z491,Z491⟩,⟨Z1368,(R Z5398 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z6584,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3237,Z7711,Z3237,Z3237⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4732,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),Z5576,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6821,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3582,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4794 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R (R Z5649 u56 56) u120 120),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u49 Z2523 49),Z6858,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3823,Z185,Z185⟩,⟨Z1107,Z4967,Z1107,Z1107⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6003 u44 44) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,Z7202,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z364 16),Z4152,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1261 29),Z5137,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2090 45),Z6396,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3035 124),(R (R Z7581 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,(R (R Z4500 u56 56) u120 120),Z522,Z522⟩,⟨(R Z1409 u95 95),Z5442,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u45 Z2333 45),(R (R Z6652 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,Z7770,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z4833,Z936,Z936⟩,⟨Z1733,(R (R Z5704 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z6896,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,Z3880,Z256,Z256⟩,⟨Z1135,(R (R Z5017 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1949,(R (R Z6076 u44 44) u108 108),Z1949,Z1949⟩,⟨(R u39 Z2801 39),(R (R Z7273 u44 44) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z389,(R Z4292 u84 84),Z389,Z389⟩,⟨Z1323,(R (R Z5188 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2171,Z6464,Z2171,Z2171⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7618,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z558,Z4655,Z558,Z558⟩,⟨(R u124 (R u96 Z1446 96) 124),(R (R Z5490 u56 56) u120 120),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u109 Z2365 109),Z6743,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,Z7811,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,Z4888,Z991,Z991⟩,⟨(R u39 Z1770 39),(R (R Z5813 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),Z6970,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z4004,Z286,Z286⟩,⟨Z1169,(R Z5073 u84 84),Z1169,Z1169⟩,⟨(R u39 Z1984 39),Z6148,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2952,(R (R Z7505 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R Z455 u77 77),Z4343,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1349,(R Z5347 u84 84),Z1349,Z1349⟩,⟨Z2215,Z6540,Z2215,Z2215⟩,⟨Z3183,(R (R Z7668 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z605,(R (R Z4694 u56 56) u120 120),Z605,Z605⟩,⟨(R u93 Z1485 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2445 16),Z6803,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1007,Z4919,Z1007,Z1007⟩,⟨Z1834,Z5874,Z1834,Z1834⟩,⟨(R u124 Z2668 124),(R (R Z7016 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u39 Z319 39),Z4063,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1201,Z5105,Z1201,Z1201⟩,⟨(R u39 Z2039 39),Z6240,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2991,(R (R Z7548 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z497,Z4424,Z497,Z497⟩,⟨Z1381,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2312 45),Z6599,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3263 u95 95),(R (R Z7717 u44 44) u108 108),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z722 u77 77),Z4737,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5582 u56 56) u120 120),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2507 113),Z6826,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),Z4746,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨(R u93 Z1534 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6834,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z161,Z3773,Z161,Z161⟩,⟨(R u29 Z1044 29),(R Z4946 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z5964,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z7033,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4087,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1222 u32 32),Z5118,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2067,Z6280,Z2067,Z2067⟩,⟨Z3012,Z7557,Z3012,Z3012⟩⟩,⟨⟨Z502,(R (R Z4454 u56 56) u120 120),Z502,Z502⟩,⟨Z1386,(R Z5417 u84 84),Z1386,Z1386⟩,⟨(R u109 Z2318 109),Z6612,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u96 Z3294 96),Z7735,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z4801,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z6865 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3854,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1117,(R (R Z4975 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨Z2770,Z7237,Z2770,Z2770⟩⟩,⟨⟨Z369,(R (R Z4176 u56 56) u120 120),Z369,Z369⟩,⟨(R u93 Z1287 93),Z5163,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z6420,Z2133,Z2133⟩,⟨(R u124 Z3082 124),(R (R Z7590 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4572,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1416,Z5449,Z1416,Z1416⟩,⟨(R u45 Z2338 45),Z6676,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,(R (R Z7781 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,Z4844,Z954,Z954⟩,⟨Z1750,(R (R Z5779 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z6911,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z265,Z3885,Z265,Z265⟩,⟨Z1144,(R (R Z5038 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1966,Z6096,Z1966,Z1966⟩,⟨(R Z2835 u120 120),(R (R Z7363 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4300 u56 56) u84 84) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1332,(R Z5317 u84 84),Z1332,Z1332⟩,⟨(R Z2184 u108 108),Z6484,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7628,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z570 16),Z4667,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 (R u96 Z1458 96) 124),(R (R Z5499 u56 56) u120 120),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u45 Z2385 45),Z6758,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3439,(R (R Z7829 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z996,(R (R Z4899 u56 56) u120 120),Z996,Z996⟩,⟨Z1815,(R (R Z5848 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6986,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z4028,Z291,Z291⟩,⟨Z1177,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1177,Z1177⟩,⟨(R u39 Z1996 39),Z6180,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2968 u60 60),(R (R Z7515 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z475,(R (R Z4355 u56 56) u120 120),Z475,Z475⟩,⟨Z1356,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1356,Z1356⟩,⟨(R Z2239 u108 108),Z6556,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3208,Z7681,Z3208,Z3208⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4714 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2475,Z6810,Z2475,Z2475⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z792 16),Z4759,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1566 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6840,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z166,Z3799,Z166,Z166⟩,⟨(R u93 Z1077 93),Z4954,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5980,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7120,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,(R (R Z4107 u56 56) u120 120),Z353,Z353⟩,⟨Z1230,Z5126,Z1230,Z1230⟩,⟨(R (R Z2077 u103 103) u120 120),Z6364,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3026 124),Z7567,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z506,Z4467,Z506,Z506⟩,⟨Z1395,Z5425,Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R (R Z6632 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3302 124),Z7747,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4812,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5679,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6869,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1121,(R (R Z4987 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1937,Z6048,Z1937,Z1937⟩,⟨(R Z2781 u120 120),Z7244,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4188,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1307,(R (R Z5174 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2153,Z6436,Z2153,Z2153⟩,⟨(R u124 Z3089 124),Z7607,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z547,Z4603,Z547,Z547⟩,⟨(R Z1437 u60 60),(R (R Z5469 u56 56) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2358 109),Z6714,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,(R (R Z7798 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z4869,Z980,Z980⟩,⟨Z1756,(R (R Z5798 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6954,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,Z3975,Z275,Z275⟩,⟨Z1148,(R (R Z5043 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1973,Z6120,Z1973,Z1973⟩,⟨(R Z2839 u103 103),Z7490,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4312 u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1341,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1341,Z1341⟩,⟨(R Z2188 u108 108),Z6500,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7639,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4678 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1474 29),Z5508,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),Z6775,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,Z4906,Z1000,Z1000⟩,⟨Z1821,(R (R Z5858 u56 56) u120 120),Z1821,Z1821⟩,⟨(R (R Z2649 u56 56) u60 60),Z6996,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z296,(R (R Z4036 u56 56) u120 120),Z296,Z296⟩,⟨Z1190,Z5090,Z1190,Z1190⟩,⟨(R u39 Z2002 39),Z6200,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2976 124),Z7521,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z486,Z4367,Z486,Z486⟩,⟨Z1360,(R Z5385 u84 84),Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R (R Z6573 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3232,(R (R Z7705 u44 44) u108 108),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4719 u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1506 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2485 u80 80),Z6815,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4786 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1647 96),(R (R Z5643 u56 56) u120 120),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2520 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z176,Z3813,Z176,Z176⟩,⟨Z1095,Z4961,Z1095,Z1095⟩,⟨(R Z1868 u108 108),Z5996,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2743,(R (R Z7152 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u16 Z358 16),(R Z4126 u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1254,Z5133,Z1254,Z1254⟩,⟨(R Z2082 u120 120),Z6384,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3032 124),Z7575,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z510,Z4488,Z510,Z510⟩,⟨Z1406,Z5436,Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R (R Z6644 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R (R Z7751 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R (R Z4822 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,(R (R Z5698 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6877,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3877,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1131,Z4997,Z1131,Z1131⟩,⟨Z1946,Z6064,Z1946,Z1946⟩,⟨Z2785,Z7269,Z2785,Z2785⟩⟩,⟨⟨Z383,(R Z4276 u84 84),Z383,Z383⟩,⟨Z1317,Z5181,Z1317,Z1317⟩,⟨(R Z2159 u44 44),Z6452,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7614 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4619,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1442,Z5479,Z1442,Z1442⟩,⟨(R u109 Z2362 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,(R (R Z7802 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R Z986 u84 84),Z4884,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1762,Z5806,Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6963,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3998,Z282,Z282⟩,⟨Z1155,(R (R Z5052 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u39 Z1978 39),Z6136,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2933 113),Z7498,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4330,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1345,Z1345⟩,⟨(R Z2210 u44 44),Z6520,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3180,Z7662,Z3180,Z3180⟩⟩,⟨⟨Z593,Z4688,Z593,Z593⟩,⟨(R u29 Z1480 29),Z5523,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6799 u44 44) u108 108),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,Z4914,Z1004,Z1004⟩,⟨Z1828,(R (R Z5865 u56 56) u120 120),Z1828,Z1828⟩,⟨(R (R Z2653 u56 56) u60 60),Z7012,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z300,Z4048,Z300,Z300⟩,⟨(R Z1198 u95 95),Z5100,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u39 Z2032 39),Z6220,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2986 124),(R (R Z7539 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z492,(R (R Z4406 u56 56) u120 120),Z492,Z492⟩,⟨Z1369,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z6588,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3259 u95 95),(R (R Z7712 u44 44) u108 108),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4733,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),(R (R Z6822 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5652,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z6859,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3830,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,Z4970,Z1108,Z1108⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6004 u44 44) u108 108),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2755 u56 56),Z7203,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z365,Z4168,Z365,Z365⟩,⟨(R u29 Z1266 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),Z6404,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3038,Z7582,Z3038,Z3038⟩⟩,⟨⟨(R Z533 u15 15),Z4507,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1411 u95 95),Z5444,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2334 45),Z6656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,Z7773,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z4834 u56 56) u120 120),Z941,Z941⟩,⟨Z1735,Z5707,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6900,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,⟨Z1137,Z5022,Z1137,Z1137⟩,⟨Z1950,Z6080,Z1950,Z1950⟩,⟨(R u39 Z2807 39),(R (R Z7274 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z391,(R Z4294 u84 84),Z391,Z391⟩,⟨Z1327,(R (R Z5189 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2179,(R (R Z6468 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7619,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z562,(R (R Z4657 u56 56) u120 120),Z562,Z562⟩,⟨(R u124 Z1449 124),Z5493,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2381,Z6750,Z2381,Z2381⟩,⟨Z3395,(R (R Z7820 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R (R Z4890 u56 56) u120 120),Z992,Z992⟩,⟨Z1789,Z5816,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6974,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4012,Z287,Z287⟩,⟨Z1170,(R Z5078 u84 84),Z1170,Z1170⟩,⟨(R u39 Z1987 39),Z6152,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2956,Z7506,Z2956,Z2956⟩⟩,⟨⟨Z459,Z4346,Z459,Z459⟩,⟨Z1350,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1350,Z1350⟩,⟨Z2235,(R (R Z6541 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3195,(R (R Z7670 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4695 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5530,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u16 Z2451 16),Z6805,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1008,Z4920,Z1008,Z1008⟩,⟨Z1837,(R (R Z5926 u44 44) u108 108),Z1837,Z1837⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7017 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z321 u15 15),Z4067,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1202,Z5106,Z1202,Z1202⟩,⟨Z2041,Z6248,Z2041,Z2041⟩,⟨Z2992,(R (R Z7549 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z498,Z4435,Z498,Z498⟩,⟨Z1382,(R Z5410 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z6600,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,Z7718,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z768 79),Z4738,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5583 u56 56) u120 120),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2508 113),Z6828,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R Z4747 u56 56) u120 120),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R u93 Z1535 93),Z5618,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6835,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z162,Z3793,Z162,Z162⟩,⟨(R u29 Z1050 29),(R Z4947 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1851,Z5968,Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4095,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1224 u56 56),Z5122,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2069,Z6352,Z2069,Z2069⟩,⟨Z3015,Z7558,Z3015,Z3015⟩⟩,⟨⟨Z503,(R (R Z4456 u56 56) u120 120),Z503,Z503⟩,⟨Z1389,Z5419,Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z6616,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3296 124),Z7738,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4806,Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3861,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1118,Z4978,Z1118,Z1118⟩,⟨Z1930,Z6024,Z1930,Z1930⟩,⟨Z2777,Z7240,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z370 16),Z4182,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1292 93),Z5164,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z6424 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u124 Z3083 124),Z7594,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4574 u56 56) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1421,(R (R Z5450 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u45 Z2339 45),Z6680,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,Z7784,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,(R (R Z4845 u56 56) u120 120),Z959,Z959⟩,⟨Z1751,Z5782,Z1751,Z1751⟩,⟨(R u49 Z2577 49),Z6912,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨Z1145,Z5040,Z1145,Z1145⟩,⟨Z1969,Z6099,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7370 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4306 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1333,(R Z5318 u84 84),Z1333,Z1333⟩,⟨(R Z2185 u108 108),Z6488,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7629,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z571 16),Z4668,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1470 29),Z5502,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6759,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3451,(R (R Z7831 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z997,(R (R Z4900 u56 56) u120 120),Z997,Z997⟩,⟨(R Z1817 u103 103),(R (R Z5849 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z4031,Z293,Z293⟩,⟨Z1180,(R Z5086 u84 84),Z1180,Z1180⟩,⟨(R u39 Z1998 39),Z6184,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2970 u60 60),Z7516,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z476,(R (R Z4356 u56 56) u120 120),Z476,Z476⟩,⟨Z1357,(R Z5373 u84 84),Z1357,Z1357⟩,⟨(R Z2240 u108 108),Z6560,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3209,(R (R Z7690 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4715 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z5557,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R Z2482 u108 108),(R (R Z6811 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z795 16),Z4761,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1568 29),Z5636,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z167,Z3800,Z167,Z167⟩,⟨(R u93 Z1082 93),Z4957,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z5984,Z1863,Z1863⟩,⟨Z2731,(R (R Z7130 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z354,(R (R Z4108 u56 56) u120 120),Z354,Z354⟩,⟨(R u96 Z1235 96),Z5129,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6368,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3029 124),(R (R Z7571 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z507,Z4468,Z507,Z507⟩,⟨Z1396,Z5426,Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R (R Z6636 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R (R Z7748 u44 44) u108 108),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z4817,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5689 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z4990,Z1122,Z1122⟩,⟨Z1940,Z6052,Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R (R Z7250 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z376,(R Z4254 u84 84),Z376,Z376⟩,⟨Z1311,Z5176,Z1311,Z1311⟩,⟨Z2156,Z6440,Z2156,Z2156⟩,⟨(R u124 Z3091 124),Z7608,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z548,(R (R Z4606 u56 56) u120 120),Z548,Z548⟩,⟨(R (R Z1438 u32 32) u60 60),Z5472,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2359 109),Z6719,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3357,(R (R Z7799 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),(R (R Z4872 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1759,Z5800,Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z6956,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,(R Z3986 u84 84),Z276,Z276⟩,⟨Z1149,Z5045,Z1149,Z1149⟩,⟨Z1974,Z6124,Z1974,Z1974⟩,⟨(R u49 Z2895 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4315,Z406,Z406⟩,⟨Z1342,(R Z5328 u84 84),Z1342,Z1342⟩,⟨Z2189,(R (R Z6508 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3158,(R (R Z7645 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z579,(R (R Z4679 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1475 29),Z5512,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2411 109),Z6793,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z4907,Z1001,Z1001⟩,⟨Z1822,(R (R Z5859 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7002 u44 44) u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z297,Z4043,Z297,Z297⟩,⟨Z1193,Z5095,Z1193,Z1193⟩,⟨(R u39 Z2003 39),(R (R Z6208 u44 44) u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2983 124),(R (R Z7524 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z488,Z4368,Z488,Z488⟩,⟨Z1363,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1363,Z1363⟩,⟨(R u45 Z2299 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3234,Z7707,Z3234,Z3234⟩⟩,⟨⟨Z696,(R (R Z4720 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1507 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6817,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4787 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1650 96),Z5646,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2521 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z3814,Z178,Z178⟩,⟨Z1102,(R (R Z4962 u56 56) u120 120),Z1102,Z1102⟩,⟨(R Z1869 u108 108),Z6000,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2751,Z7163,Z2751,Z2751⟩⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,⟨(R u29 Z1255 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6388,Z2083,Z2083⟩,⟨(R u124 Z3033 124),Z7577,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z511,Z4495,Z511,Z511⟩,⟨(R Z1407 u95 95),Z5438,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2331 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R (R Z7753 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z4829,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,Z5701,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6880,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1133,(R (R Z4998 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1947,Z6068,Z1947,Z1947⟩,⟨(R Z2786 u120 120),Z7271,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z385,(R Z4280 u84 84),Z385,Z385⟩,⟨Z1321,Z5182,Z1321,Z1321⟩,⟨Z2161,Z6456,Z2161,Z2161⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7615 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4620,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 Z1443 124),Z5480,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2363 109),Z6725,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3376,Z7803,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,(R (R Z4885 u56 56) u120 120),Z988,Z988⟩,⟨Z1763,(R (R Z5807 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6965,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z3999,Z284,Z284⟩,⟨Z1158,(R (R Z5053 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u39 Z1981 39),Z6140,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2934 113),Z7500,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4334,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R Z5340 u84 84),Z1347,Z1347⟩,⟨(R Z2211 u44 44),Z6524,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3181,Z7663,Z3181,Z3181⟩⟩,⟨⟨Z594,Z4692,Z594,Z594⟩,⟨(R u29 Z1481 29),Z5526,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6800,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,Z4915,Z1005,Z1005⟩,⟨Z1830,Z5868,Z1830,Z1830⟩,⟨(R (R Z2654 u56 56) u60 60),Z7013,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4058 u84 84),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1199 u95 95),Z5101,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u39 Z2034 39),Z6224,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2987 124),(R (R Z7546 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z495,(R (R Z4407 u56 56) u120 120),Z495,Z495⟩,⟨Z1370,(R Z5403 u84 84),Z1370,Z1370⟩,⟨(R u45 Z2308 45),Z6592,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3260 u95 95),(R (R Z7713 u44 44) u108 108),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4735 u84 84),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5579,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2505 49),Z6823,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4797 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z5667,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u49 Z2525 49),Z6862,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3843,Z189,Z189⟩,⟨Z1111,Z4972,Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6008,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),Z7214,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z366,Z4171,Z366,Z366⟩,⟨(R u29 Z1267 29),Z5158,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z6408,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3051,Z7583,Z3051,Z3051⟩⟩,⟨⟨(R u79 Z539 79),Z4508,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1412 u95 95),Z5445,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2335 45),Z6660,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3326,Z7775,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z4836,Z943,Z943⟩,⟨Z1736,(R (R Z5757 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z6906,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨Z1140,Z5023,Z1140,Z1140⟩,⟨Z1954,Z6084,Z1954,Z1954⟩,⟨Z2828,(R (R Z7277 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z392,(R (R (R Z4297 u56 56) u84 84) u120 120),Z392,Z392⟩,⟨Z1328,Z5192,Z1328,Z1328⟩,⟨Z2180,Z6472,Z2180,Z2180⟩,⟨Z3105,Z7622,Z3105,Z3105⟩⟩,⟨⟨Z565,(R (R Z4658 u56 56) u120 120),Z565,Z565⟩,⟨(R u96 Z1451 96),(R (R Z5495 u56 56) u120 120),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2382,Z6751,Z2382,Z2382⟩,⟨Z3417,(R (R Z7824 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,(R (R Z4894 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1812 u103 103),(R (R Z5839 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6977,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,⟨Z1171,(R Z5079 u84 84),Z1171,Z1171⟩,⟨(R u39 Z1989 39),Z6156,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2965,Z7507,Z2965,Z2965⟩⟩,⟨⟨Z465,Z4350,Z465,Z465⟩,⟨Z1353,(R Z5353 u84 84),Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R (R Z6544 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3205,(R (R Z7672 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4696 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2455 16),Z6806,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3496⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,⟨Z1009,(R Z4937 u84 84),Z1009,Z1009⟩,⟨(R Z1840 u44 44),Z5938,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2682 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4070,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1204,Z5109,Z1204,Z1204⟩,⟨Z2043,Z6260,Z2043,Z2043⟩,⟨Z2997,(R (R Z7551 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z499,Z4443,Z499,Z499⟩,⟨Z1383,(R Z5411 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R (R Z6601 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3267,Z7722,Z3267,Z3267⟩⟩,⟨⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z4739,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨(R u93 Z1531 93),Z5586,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6831,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z788 16),Z4749,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1536 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),Z6837,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z164,Z3794,Z164,Z164⟩,⟨(R u93 Z1070 93),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z5973,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7094,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4099,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1227 u32 32) u56 56),(R (R Z5123 u56 56) u120 120),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2071,Z6356,Z2071,Z2071⟩,⟨Z3016,Z7560,Z3016,Z3016⟩⟩,⟨⟨Z504,Z4462,Z504,Z504⟩,⟨Z1390,Z5421,Z1390,Z1390⟩,⟨(R u109 Z2320 109),Z6620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R Z7741 u44 44) u108 108),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z4808,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5676 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,Z4982,Z1119,Z1119⟩,⟨Z1931,Z6032,Z1931,Z1931⟩,⟨Z2778,(R (R Z7241 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z371 16),Z4183,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1293 93),Z5172,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,Z6428,Z2144,Z2144⟩,⟨(R u124 Z3085 124),(R (R Z7598 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4576 u56 56) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1427,Z5452,Z1427,Z1427⟩,⟨(R u109 Z2356 109),Z6692,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,Z7787,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z4847,Z960,Z960⟩,⟨Z1753,(R (R Z5784 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z6914,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z268,Z3888,Z268,Z268⟩,⟨Z1146,Z5041,Z1146,Z1146⟩,⟨Z1971,Z6108,Z1971,Z1971⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7377 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4308 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1335,(R Z5321 u84 84),Z1335,Z1335⟩,⟨(R Z2186 u108 108),Z6492,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7637,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z573,Z4671,Z573,Z573⟩,⟨(R u29 Z1471 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2394 45),Z6760,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3452,Z7833,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,Z4903,Z998,Z998⟩,⟨Z1818,Z5852,Z1818,Z1818⟩,⟨Z2626,Z6991,Z2626,Z2626⟩⟩,⟨⟨Z294,(R (R Z4034 u56 56) u120 120),Z294,Z294⟩,⟨Z1181,(R Z5087 u84 84),Z1181,Z1181⟩,⟨(R u39 Z1999 39),Z6188,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2973 124),Z7517,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z478,Z4363,Z478,Z478⟩,⟨Z1358,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨Z3211,Z7694,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4716 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5566,Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u108 108),Z6812,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u16 (R Z798 u15 15) 16) u32 32),(R (R Z4764 u56 56) u120 120),(R (R u16 (R Z798 u15 15) 16) u32 32),(R (R u16 (R Z798 u15 15) 16) u32 32)⟩,⟨(R u96 Z1643 96),(R (R Z5639 u56 56) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2518 113),Z6842,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z3806,Z172,Z172⟩,⟨(R u93 Z1083 93),Z4959,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),Z5988,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R (R Z7138 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z355 16),Z4114,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u96 Z1241 96),Z5131,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6376 u44 44) u108 108),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),Z7572,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z508,Z4479,Z508,Z508⟩,⟨Z1400,(R (R Z5427 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6640 u44 44) u108 108),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u96 Z3306 96),(R (R Z7749 u44 44) u108 108),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),Z4819,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5694 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6873,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1124,Z4995,Z1124,Z1124⟩,⟨Z1943,Z6056,Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (R Z7258 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z380,(R Z4268 u84 84),Z380,Z380⟩,⟨Z1315,Z5177,Z1315,Z1315⟩,⟨(R Z2157 u44 44),Z6444,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3093 124),(R (R Z7612 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4608 u56 56) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1439 u32 32) u60 60),Z5474,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 Z2360 109),Z6720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,(R (R Z7800 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u84 84),Z4874,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1760,Z5801,Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z6958,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z3991,Z277,Z277⟩,⟨Z1153,(R (R Z5047 u56 56) u120 120),Z1153,Z1153⟩,⟨Z1975,Z6128,Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z7495,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R Z5330 u84 84),Z1343,Z1343⟩,⟨Z2206,Z6512,Z2206,Z2206⟩,⟨Z3169,(R (R Z7653 u44 44) u108 108),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4680 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6794,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,Z4908,Z1002,Z1002⟩,⟨Z1824,Z5862,Z1824,Z1824⟩,⟨(R Z2651 u56 56),(R (R Z7009 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z298,Z4046,Z298,Z298⟩,⟨(R Z1195 u95 95),Z5096,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2030,Z6212,Z2030,Z2030⟩,⟨(R u124 Z2984 124),Z7528,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z489,Z4371,Z489,Z489⟩,⟨Z1366,(R Z5389 u84 84),Z1366,Z1366⟩,⟨(R u45 Z2301 45),Z6580,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3235,Z7708,Z3235,Z3235⟩⟩,⟨⟨Z714,Z4731,Z714,Z714⟩,⟨(R u29 Z1508 29),Z5575,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6818,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4789 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z5648 u56 56) u120 120),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2522,Z6857,Z2522,Z2522⟩⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,⟨Z1105,Z4964,Z1105,Z1105⟩,⟨(R Z1870 u108 108),(R (R Z6001 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2752,Z7166,Z2752,Z2752⟩⟩,⟨⟨(R u16 Z362 16),Z4144,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 Z1260 29),Z5136,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),Z6392,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),Z7580,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,(R (R Z4498 u56 56) u120 120),Z512,Z512⟩,⟨(R Z1408 u95 95),(R (R Z5439 u56 56) u120 120),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2332 45),(R (R Z6649 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,(R (R Z7769 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z4831,Z934,Z934⟩,⟨Z1727,(R (R Z5703 u56 56) u120 120),Z1727,Z1727⟩,⟨(R u113 Z2555 113),Z6893,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3879,Z255,Z255⟩,⟨Z1134,Z5000,Z1134,Z1134⟩,⟨Z1948,Z6072,Z1948,Z1948⟩,⟨Z2787,(R (R Z7272 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z386,(R Z4288 u84 84),Z386,Z386⟩,⟨Z1322,(R (R Z5183 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2170,Z6460,Z2170,Z2170⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7617 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4652,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1445 96),Z5489,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2364 109),Z6726,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3382,Z7808,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,Z4887,Z990,Z990⟩,⟨Z1765,(R (R Z5812 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6966,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,⟨Z1167,Z5056,Z1167,Z1167⟩,⟨(R u39 Z1983 39),(R (R Z6144 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,Z7501,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z5342 u84 84),Z1348,Z1348⟩,⟨(R Z2212 u44 44),Z6536,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3182,(R (R Z7667 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z599,(R (R Z4693 u56 56) u120 120),Z599,Z599⟩,⟨(R u29 Z1483 29),Z5527,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1006,(R (R Z4917 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1831,(R (R Z5871 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u124 Z2662 124),Z7015,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u39 Z316 39),Z4062,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1200 u95 95),Z5103,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u39 Z2035 39),Z6231,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2988 124),(R (R Z7547 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z496,(R (R Z4408 u56 56) u120 120),Z496,Z496⟩,⟨Z1380,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2310 45),Z6596,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3261 u95 95),(R (R Z7715 u44 44) u108 108),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4736,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5580,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2506 113),Z6824,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4798 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R (R Z5668 u56 56) u120 120),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u49 Z2526 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3847,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,Z4973,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z7216,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4174 u56 56) u120 120),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1281 93),Z5159,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z6412,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3079 124),Z7584,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z541,Z4554,Z541,Z541⟩,⟨Z1413,Z5447,Z1413,Z1413⟩,⟨(R u45 Z2336 45),Z6664,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3328,(R (R Z7776 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z944,Z4840,Z944,Z944⟩,⟨Z1737,Z5769,Z1737,Z1737⟩,⟨Z2574,Z6909,Z2574,Z2574⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨Z1142,(R (R Z5025 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1962,Z6088,Z1962,Z1962⟩,⟨Z2831,Z7349,Z2831,Z2831⟩⟩,⟨⟨Z395,(R (R (R Z4298 u56 56) u84 84) u120 120),Z395,Z395⟩,⟨Z1329,(R Z5313 u84 84),Z1329,Z1329⟩,⟨Z2182,Z6476,Z2182,Z2182⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7623,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4659 u56 56) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5497,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u45 Z2383 45),Z6753,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R (R Z7825 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z994,Z4896,Z994,Z994⟩,⟨(R Z1813 u103 103),(R (R Z5843 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z6981,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,⟨Z1172,(R Z5081 u84 84),Z1172,Z1172⟩,⟨(R u39 Z1990 39),Z6160,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2966,Z7509,Z2966,Z2966⟩⟩,⟨⟨Z471,Z4351,Z471,Z471⟩,⟨Z1354,(R Z5357 u84 84),Z1354,Z1354⟩,⟨(R Z2237 u108 108),Z6548,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3206,Z7673,Z3206,Z3206⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4703,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5552,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u44 44),Z6807,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3498⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨Z1011,(R Z4939 u84 84),Z1011,Z1011⟩,⟨Z1845,Z5956,Z1845,Z1845⟩,⟨(R u49 Z2687 49),Z7022,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z329,Z4071,Z329,Z329⟩,⟨Z1207,Z5110,Z1207,Z1207⟩,⟨Z2045,(R (R Z6268 u44 44) u108 108),Z2045,Z2045⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨Z500,Z4448,Z500,Z500⟩,⟨Z1384,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1384,Z1384⟩,⟨(R u109 Z2315 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3289 u32 32) u56 56) u60 60),Z7733,(R (R (R Z3289 u32 32) u56 56) u60 60),(R (R (R Z3289 u32 32) u56 56) u60 60)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4742,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1532 93),Z5589,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28779 ok28779)
