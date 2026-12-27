import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s37971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8707745983091911983112) (lf 57349)) (node (lf 11745419399) (lf 900827139937992756) (lf 9076689904751377694788) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 131951999451166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 9372081006510169096264) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 3473729) (lf 9076689875064563744782) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 1135019264605519939) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 9298167914032467279916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 139654083887216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973577) (lf 3482023) (lf 9445561710542689075222) (lf 1140973577)) (node (lf 93694038668630720082395158) (lf 9297870661063897497616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 131953073193006) (lf 65426781003799) (lf 65426781003799)) (node (lf 70926084202601) (lf 1130512369127571492) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 5972860937) (lf 900806791725080606) (lf 129753513033766) (lf 5972860937)) (node (lf 1581245) (lf 9298167898639304491024) (lf 1581245) (lf 1581245)) (node (lf 2056395) (lf 123157516910646) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 16846094424) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335435) (lf 3359007) (lf 9076770936559321677832) (lf 1335435)) (node (lf 15637717129) (lf 12215148598) (lf 127556637229126) (lf 15637717129)) (node (lf 1035937878814244998) (lf 7527082324569524437036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 9298167931624653324364) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3457357) (lf 90169885884436) (lf 13624500363)) (node (lf 62126769446957) (lf 139651063988302) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322848423038629232654) (lf 7379517380278345973806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930605) (lf 1130534357481406472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3506557) (lf 8707836062781040951318) (lf 10134659219)) (node (lf 135801968320663) (lf 8264925050528321617936) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 109963242962996) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663525096) (lf 1130533259983028262) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14765490316) (lf 1134996726899245086) (lf 13288128560) (lf 14765490316)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 8855355995265201438784) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 1130538761970434152) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 1152998479011119116) (lf 9463472261)) (node (lf 1417261) (lf 1080969474624847936) (lf 129757942218856) (lf 1417261)) (node (lf 119310502125765) (lf 8265006130714777223212) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 1080987063388209230) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758505101) (lf 3473751) (lf 127553281785876) (lf 13758505101)) (node (lf 8929043885775664726162) (lf 15033172035) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 9298023799943902789678) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127393965) (lf 1130512367651176462) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 783705504496336912) (lf 972867685371478052) (lf 1237015)) (node (lf 12953526453) (lf 9297978747454954586128) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332425) (lf 9371909858729212428340) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461525) (lf 1130511270958104632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6510092319) (lf 963864889196724268) (lf 1071986461069115440) (lf 6510092319)) (node (lf 8657575993) (lf 8855256897381701435422) (lf 8657575993) (lf 8657575993)) (node (lf 15101321375) (lf 8265105220901695832128) (lf 15101321375) (lf 15101321375)) (node (lf 2105473) (lf 6124994647185017716744) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 8781325797102559870990) (lf 2617434119)) (node (lf 1062952877763674252) (lf 13422362691) (lf 9076870059731589120088) (lf 1062952877763674252)) (node (lf 5302231115) (lf 9371864818334892130348) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 138552693194836) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 3195235) (lf 828744798566744086) (lf 96216999387275)) (node (lf 134702591025301) (lf 16913031292) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 1080959575597367342) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090799) (lf 1130538756333289492) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419851398) (lf 1080971122617221136) (lf 9076770951952484466724) (lf 963870386419851398)) (node (lf 1564851) (lf 8265060158517142978576) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 109963377180726) (lf 761939) (lf 761939)) (node (lf 113039213249465437307715638) (lf 1130522266879852612) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12148121765) (lf 900827139535339566) (lf 129754720993336) (lf 12148121765)) (node (lf 1630403) (lf 112160789856286) (lf 1630403) (lf 1630403)) (node (lf 140752589668568) (lf 9298077857433082495048) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358904001) (lf 1062924286098276360) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 8707754990291166740488) (lf 548871)) (node (lf 15503515783) (lf 1008905283517022260) (lf 130855037943876) (lf 15503515783)) (node (lf 47834058006599) (lf 139648580960286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 7896161338824648720460) (lf 1925283) (lf 1925283))) (node (node (lf 9731907717) (lf 3195205) (lf 130851414065166) (lf 9731907717)) (node (lf 855780147877691534) (lf 1144026468625399884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 138550008840236) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 137997836484616) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 3162487) (lf 9076680872263355498518) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 7084324422609508073488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 139649654702126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695729) (lf 1130522264732368932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 729145) (lf 918841536971112478) (lf 140748629475366) (lf 729145)) (node (lf 16980091061) (lf 9372026932528314974224) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 9372026953419035902006) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658419772) (lf 16846274670) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 78074720927756) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 1144014371850010678) (lf 135253218738246) (lf 127554490237064)) (node (lf 48933166964805) (lf 8855247897879028072492) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 9372026965513663807564) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3440975) (lf 1098959680723877908) (lf 81000834017446539126980612)) (node (lf 11216124835161333678124) (lf 14227767363) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728595) (lf 7896026214343152943150) (lf 1728595) (lf 1728595)) (node (lf 110016382146554406048989228) (lf 1130484879725854732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 3408255) (lf 9445705825730765193238) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371729694952907980816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 112162266251316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 1153059504457252902) (lf 16443662547) (lf 16443662547))) (node (node (lf 105014031999119) (lf 1144001175226966046) (lf 1153030364848504880) (lf 105014031999119)) (node (lf 12953575599) (lf 8264925058224903012382) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 954868679756595264) (lf 6510338135) (lf 6510338135)) (node (lf 115457138711704186097745982) (lf 1130538762373087342) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 108861046964236) (lf 10000375941)) (node (lf 59926672416805) (lf 1135012670153392192) (lf 140753058660456) (lf 59926672416805)) (node (lf 119310502125705) (lf 9371810775139363586092) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 16107044942) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3391835) (lf 135249863294996) (lf 112711552835717)) (node (lf 64325255864357) (lf 1144037461594194016) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 7822320302841473335342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007368015970476) (lf 1152999578522574862) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832447049751) (lf 864780748316999696) (lf 8707691955289546227748) (lf 47832447049751)) (node (lf 499755) (lf 864770298527350800) (lf 499755) (lf 499755)) (node (lf 12691792317210438565960) (lf 131953475846196) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135041812513980596) (lf 1130531062167699512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6510092305) (lf 11544059948) (lf 1108019656671526960) (lf 6510092305)) (node (lf 141300197728441) (lf 7822284265248361283614) (lf 141300197728441) (lf 141300197728441)) (node (lf 1144037465621446814) (lf 9371909865326282195008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023743073) (lf 7969669054559328321544) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 91268994875406) (lf 10134560903)) (node (lf 26941189349415) (lf 1144024267454660680) (lf 9003074085033454960744) (lf 26941189349415)) (node (lf 13758980235) (lf 11543363628) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 9298239994716249522262) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 3228009) (lf 1044917583901753366) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 1144052854756982908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 8265096203806836424750) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773485231) (lf 82471626866710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825393685) (lf 1134986279256612880) (lf 972868784883105830) (lf 3825393685)) (node (lf 2056371) (lf 1008885487811280912) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 8855355989767643299894) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 1130537660042870852) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15369412773) (lf 954858784151855150) (lf 140749837434936) (lf 15369412773)) (node (lf 97926681115943860034904130) (lf 10603839518) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 1080973869248528456) (lf 827459) (lf 827459)) (node (lf 141304224555201) (lf 7305739390291907379208) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 129751499767816) (lf 1204357)) (node (lf 12416508069) (lf 1135006073083625524) (lf 8560262135479863541828) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 7379481350381815316524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 9298113888429124780108) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3211591) (lf 8781623034677966864398) (lf 900799099506311300)) (node (lf 1071961176664227982) (lf 131952334995534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 7379508373079091216430) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943787) (lf 891787497707888648) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 3449251) (lf 9445624760937472376854) (lf 79724123619464)) (node (lf 105015777091751) (lf 8264916043329066860560) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 100067638165556) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 1130538757407031332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221195) (lf 963877533244899358) (lf 9445804913718660546598) (lf 221195)) (node (lf 1564735) (lf 6420241643651337650206) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 900825483825446976) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 1130531064315183192) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 90169349013516) (lf 2483101701)) (node (lf 3154485291) (lf 918841539252813888) (lf 9445795924111591833670) (lf 3154485291)) (node (lf 48933166964745) (lf 7527091331768779194412) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1008922871206674510) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 3375445) (lf 9002839851673342902292) (lf 95117487743115)) (node (lf 1466419) (lf 14362894422) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 9371765740242601426990) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 1130511268005314572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 9003074039953478221846) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 8264952072126085890064) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 1080962874132250676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 138001997414448) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 122058542669974) (lf 864785697394393132) (lf 15972810800) (lf 122058542669974)) (node (lf 12819292319) (lf 9371729702649489375262) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 12885540928) (lf 6376054863) (lf 6376054863)) (node (lf 141304358887647) (lf 8707493781512778776584) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 130851279847436) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 1144019866924638272) (lf 140753327095916) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 7896107278036934131756) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1144052852273938510) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3318163) (lf 90170020102166) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 16107724912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 9298059828740921819182) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574799) (lf 1130504671472320532) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488007) (lf 918841536031588368) (lf 118758262374436) (lf 100615985488007)) (node (lf 516139) (lf 8855301925681393827856) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 139650057355316) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041811574325428) (lf 1107986671322202139) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1351843) (lf 1135001672419401772) (lf 107764488110136) (lf 1351843)) (node (lf 140750441922748) (lf 105563719991326) (lf 140750441922748) (lf 140750441922748)) (node (lf 8657838169) (lf 9371954901322555981888) (lf 8657838169) (lf 8657838169)) (node (lf 70926889525313) (lf 9076473698983914684424) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 972855590743572494) (lf 11208351879)) (node (lf 61026184060943) (lf 954875276826345539) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 116559775957036) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800392) (lf 9372081014206750490710) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 783705509597364358) (lf 3195245) (lf 1107967979624464406) (lf 783705509597364358)) (node (lf 1499191) (lf 6641539514444890226704) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 8855401021365870575662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1080995317913796782) (lf 1130512368188047382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 729111) (lf 1144021517400522768) (lf 101166210285606) (lf 729111)) (node (lf 4362575925) (lf 1143993478645661712) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1008906378532208694) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 972886377069330459) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412526040113556504708) (lf 11678277678) (lf 9445795916415010439224) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 8265105202209998159902) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 117661166649416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124213952) (lf 8707691939896383438856) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 140746616209416) (lf 1204359)) (node (lf 15637880999) (lf 900827140072210486) (lf 8707908145663846449220) (lf 15637880999)) (node (lf 118210990497927) (lf 8855220876281263800364) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 9298122895628379537484) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3457353) (lf 7969669061156398088212) (lf 11476770955)) (node (lf 35737416622097) (lf 1597518) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028197556295) (lf 8855247898978539700270) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722712141) (lf 16845438984) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731948680) (lf 3391869) (lf 130851950936086) (lf 9731948680)) (node (lf 135802102669479) (lf 9371720687753653223440) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 105565196386356) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837160) (lf 1130512369261789222) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14832607373) (lf 1080971123556745246) (lf 1107986671322202160) (lf 14832607373)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 9371846814931498893376) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131196) (lf 1130538760896692312) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 828739301008605196) (lf 4630618117)) (node (lf 15772000427) (lf 954868679756505152) (lf 130856380121176) (lf 15772000427)) (node (lf 57729259970569) (lf 7379562415175108132908) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1080981565829988430) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940485) (lf 3490133) (lf 108861583835156) (lf 9731940485)) (node (lf 16308936883) (lf 1144031966183538774) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 7896071250339426730030) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091597) (lf 1130534357749841932) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147925125) (lf 774708755769425936) (lf 9445840933719586553878) (lf 12147925125)) (node (lf 1405158271937331252) (lf 7527091316375616405520) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 48934106603593) (lf 116560312827956) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101522781798452) (lf 129750627352624) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 532511) (lf 900827139401121836) (lf 1062968266563715120) (lf 532511)) (node (lf 17114325151) (lf 98966650126366) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 8855392024062220468288) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099734106302) (lf 81372987424776) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 9003056020057410568204) (lf 2617319431)) (node (lf 130304812884109) (lf 963880282359513160) (lf 135256305746036) (lf 130304812884109)) (node (lf 1044945627757707400) (lf 7822338316140471222316) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577847527) (lf 9298167936022699835476) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 3473761) (lf 91269531746326) (lf 81604190059559036492267526)) (node (lf 103916265447589) (lf 1144046257687216240) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237829) (lf 9371864819434403758126) (lf 121510599237829) (lf 121510599237829)) (node (lf 61030076637231) (lf 1130522263658627092) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 819742003734659206) (lf 1008895936393117712) (lf 134151425392676) (lf 819742003734659206)) (node (lf 1564861) (lf 8265042144118633463824) (lf 1564861) (lf 1564861)) (node (lf 119311374647496) (lf 8265006136212335362102) (lf 119311374647496) (lf 119311374647496)) (node (lf 65427854778423) (lf 1130512371275055172) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1351717) (lf 810743601377476654) (lf 8560181064089500958776) (lf 1351717)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 138551351017536) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002353) (lf 7305658325498614562824) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 101164599672846) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 1080976068271767619) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153036) (lf 9298122878036193493036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257865) (lf 138553498501216) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3285391) (lf 8707691947592964833302) (lf 1187857)) (node (lf 30239992635415) (lf 711647911196475408) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 8855446057362144362542) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 1130537656955863062) (lf 1974385) (lf 1974385))) (node (node (lf 172041) (lf 878301993499017246) (lf 108862791794726) (lf 172041)) (node (lf 8389107765) (lf 9371900831738748370960) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 8265105215404137693238) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 1130534361642156102) (lf 1024123) (lf 1024123))) (node (node (lf 10847144907794593103878) (lf 1144021519413788718) (lf 108864805060676) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 8855446048566051340318) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 131954818023496) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 8781532959386884407304) (lf 90117)) (node (lf 15503581351) (lf 98966985883700) (lf 118760409858116) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 9298239963929923944478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 963882476215320652) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 3522881) (lf 118756785979406) (lf 9731907719)) (node (lf 105015105872015) (lf 1135019269370642508) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 9371954890327439704108) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 9372081028500401651824) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 3195253) (lf 107762206408726) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 6420241635954756255760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 9298239972726016966702) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856913457) (lf 11006148635) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5973155861) (lf 900827138461597726) (lf 130853024677926) (lf 5973155861)) (node (lf 16980123837) (lf 9371954874934276915216) (lf 16980123837) (lf 16980123837)) (node (lf 1126021967398977738) (lf 9298167919530025418806) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2056427) (lf 16846225512) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597579) (lf 3408159) (lf 9003074032256896827400) (lf 1597579)) (node (lf 15637880969) (lf 12214362166) (lf 129755660517446) (lf 15637880969)) (node (lf 8486466154191170060422) (lf 7822230229749414133804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 9371954907919625748556) (lf 7852564517) (lf 7852564517))) (node (node (lf 909820592747806859) (lf 3490125) (lf 91269397528596) (lf 909820592747806859)) (node (lf 62125695672337) (lf 1080980466318344259) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920488879339945998) (lf 7527091332868290822190) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722466349) (lf 1130537656016338952) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3539325) (lf 8781623039076013375510) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8855220860888101011472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 9371846808334429126708) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 1130534359494672422) (lf 1990771) (lf 1990771))) (node (node (lf 120958896734348) (lf 1134993975838007326) (lf 972886377069330480) (lf 120958896734348)) (node (lf 8523341871) (lf 7084333437505344225310) (lf 8523341871) (lf 8523341871)) (node (lf 1810637) (lf 112163071557696) (lf 1810637) (lf 1810637)) (node (lf 70927023792239) (lf 1130534364192292972) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 101164465455116) (lf 10000343173)) (node (lf 26941055131685) (lf 12886237248) (lf 130857453863016) (lf 26941055131685)) (node (lf 128106595147973) (lf 8855301941074556616748) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 15033172046) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3490135) (lf 129752305074196) (lf 112711552868493)) (node (lf 1482805) (lf 15033983072) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 9371810776238875213870) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007368016167116) (lf 16845488142) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691241495) (lf 878297594512916496) (lf 1098968476816900132) (lf 3691241495)) (node (lf 105565532897460) (lf 9371765723749927010320) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 123157382692916) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 1130512370469748792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 532497) (lf 1008900885470511148) (lf 1153051255569743920) (lf 532497)) (node (lf 8657575985) (lf 100066161770526) (lf 8657575985) (lf 8657575985)) (node (lf 17114587351) (lf 8855401031261475225664) (lf 17114587351) (lf 17114587351)) (node (lf 70927023841393) (lf 6789077433839769534472) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764917767) (lf 3506485) (lf 9445408583757311688718) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 13423370312) (lf 9445804941206451241048) (lf 8707709974640019669132)) (node (lf 7181295691) (lf 963864884029276204) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 123159664394326) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3342691) (lf 891795194289455126) (lf 87420906365063)) (node (lf 134702322458773) (lf 17046986878) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 11677581358) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735783) (lf 1130493676490096662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026205551422750854) (lf 10939924496) (lf 9003056033251550101540) (lf 7896026205551422750854)) (node (lf 1564843) (lf 8855355968876922372112) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 7822338321638029361206) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 1130531062973005892) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11611185285) (lf 918829992434565166) (lf 130854232637496) (lf 11611185285)) (node (lf 1663171) (lf 9298077834343338311710) (lf 1663171) (lf 1663171)) (node (lf 140752589652184) (lf 9371864833728054919240) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304358772929) (lf 1071931485487235080) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 9076689871766028861448) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1080962874132160564) (lf 134153572876356) (lf 100617059360903)) (node (lf 56630687899719) (lf 6641611587432091074604) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 8265096220299510841420) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3293509) (lf 134149948997646) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 116553870327875) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629901) (lf 139649520484396) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 1130504670667014152) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473613) (lf 3252619) (lf 108861718052886) (lf 3288473613)) (node (lf 101717107957927) (lf 7527046280379342618640) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 9372080992216517935150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084186161) (lf 1130533259848810532) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5973155849) (lf 107212987547678) (lf 8781623047872106397734) (lf 5973155849)) (node (lf 1548461) (lf 138548129792016) (lf 1548461) (lf 1548461)) (node (lf 8389402717) (lf 138550679928886) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658288700) (lf 16846323828) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3522847) (lf 81373255860236) (lf 1089541)) (node (lf 127555698213000) (lf 900827140743299136) (lf 140750776959046) (lf 127555698213000)) (node (lf 57729259987013) (lf 98967589650476) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 138552156323916) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270329483274) (lf 3457359) (lf 101165002326036) (lf 9887797121270329483274)) (node (lf 11216124826914795126800) (lf 1135023662652096579) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 8264961095818015064110) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091627) (lf 1130493675819008012) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 945853788350218387) (lf 3441023) (lf 8707908120375079010326) (lf 945853788350218387)) (node (lf 9076653869361651826838) (lf 7084360451406527102992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9298077846437966217268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 101158828245019) (lf 16443662515) (lf 16443662515))) (node (node (lf 122606218043535) (lf 1144021518340046878) (lf 14496235568) (lf 122606218043535)) (node (lf 12953575583) (lf 8855220868584682405918) (lf 12953575583) (lf 12953575583)) (node (lf 6510338127) (lf 963875879145553984) (lf 6510338127) (lf 6510338127)) (node (lf 115457101795695841518534718) (lf 1153052355081388059) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074117765) (lf 3440941) (lf 118756651761676) (lf 11074117765)) (node (lf 33538393350157) (lf 1135012667535679552) (lf 130857722298476) (lf 33538393350157)) (node (lf 128106595147913) (lf 7527172396562072010796) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1135039055815114830) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758734477) (lf 3440987) (lf 9002983966861419020308) (lf 13758734477)) (node (lf 64325255864341) (lf 1144037459110920259) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 7896107279136445759534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298226494919463764140) (lf 1130493676355878932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488019) (lf 864770297789153296) (lf 107763145932836) (lf 100615985488019)) (node (lf 499739) (lf 7822284257551779889168) (lf 499739) (lf 499739)) (node (lf 123709622509781) (lf 9298239976024551850036) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513849524) (lf 1130533261190987832) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1297089473536049168) (lf 11543273516) (lf 1153055653616320560) (lf 1297089473536049168)) (node (lf 106115624304824) (lf 7896071241543333707806) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 8855446067257749012544) (lf 1843297) (lf 1843297)) (node (lf 70927023743041) (lf 8707538817509052563464) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 7969741115451901263886) (lf 11208302727)) (node (lf 34637904994343) (lf 1144024269602144328) (lf 9445840978799563292776) (lf 34637904994343)) (node (lf 15772246155) (lf 1135001672419491884) (lf 15772246155) (lf 15772246155)) (node (lf 1621357445551800420) (lf 9372026971011221946454) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 96217938911367) (lf 3260777) (lf 1062931982679670806) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1144052856904466556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 8855392014166615818286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773452463) (lf 137998776008726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972877333) (lf 1135014318145765392) (lf 1098969576328527910) (lf 5972877333)) (node (lf 2056363) (lf 1080943082922950672) (lf 2056363) (lf 2056363)) (node (lf 679963) (lf 112162400469046) (lf 679963) (lf 679963)) (node (lf 140204310192311) (lf 1130538759554515012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15369281669) (lf 1008901984982138926) (lf 9002983986652628320312) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 1134993975838097438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 13422411848) (lf 827427) (lf 827427)) (node (lf 141303419248833) (lf 101164197019656) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 130851011411976) (lf 1335429)) (node (lf 11208532105) (lf 1144013272338382900) (lf 8707836088069808390212) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 783720898397323308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 8265105227498765598796) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3293511) (lf 9445804900524521013262) (lf 1138699)) (node (lf 35737416622125) (lf 131954482479182) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 810743595673223214) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15772246187) (lf 1130512367248523272) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724123619464) (lf 3187075) (lf 118757322850326) (lf 79724123619464)) (node (lf 105015777091735) (lf 8855211853688846254096) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 7527136372163099492404) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419363565) (lf 137999849750566) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12684796045) (lf 1008895937332641822) (lf 12348489776) (lf 12684796045)) (node (lf 4362592311) (lf 6641602572536254922782) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 8265042170506912530496) (lf 15101305045) (lf 15101305045)) (node (lf 141304224653533) (lf 1130533263338471512) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 7969732107153134878732) (lf 4630585349)) (node (lf 3154468875) (lf 105564055650368) (lf 9445840960107865620550) (lf 3154468875)) (node (lf 57729259986953) (lf 8264961094718503436332) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1080980466318344270) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787531) (lf 3391829) (lf 9445561709443177447444) (lf 112709673787531)) (node (lf 3691421747) (lf 1135024764781297750) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 7527136368864564609070) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091621) (lf 16845471756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147925139) (lf 3342721) (lf 9076870023447705403414) (lf 12147925139)) (node (lf 3825655861) (lf 8855247882485865283600) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 12080234548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 2056240) (lf 2007157) (lf 2007157))) (node (node (lf 122058542669966) (lf 864785690951942188) (lf 16375513136) (lf 122058542669966)) (node (lf 17114325175) (lf 7084360459103108497438) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1135012667535769664) (lf 8523604055) (lf 8523604055)) (node (lf 141304358887615) (lf 78074452492296) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 134149814779916) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 1144021520621748288) (lf 134156391448686) (lf 90673421238059478307651596)) (node (lf 128107668906121) (lf 109962706092076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 117661971955796) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 3375457) (lf 8707601875600417259542) (lf 43432789811215)) (node (lf 101716973740197) (lf 1135039058432458864) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 9371846805035894243374) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826572574767) (lf 1130511268542185492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 79170072240144) (lf 127554355527716) (lf 118208171532423)) (node (lf 516123) (lf 105562780467216) (lf 516123) (lf 516123)) (node (lf 1008925627905638600) (lf 7527136373262611120182) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2023543) (lf 1130538758749208632) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1135014320024813612) (lf 8560172056890246201400) (lf 1368227)) (node (lf 140750441922744) (lf 9298023791147809767454) (lf 140750441922744) (lf 140750441922744)) (node (lf 12987084341976450695256) (lf 131954281152576) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70926889394241) (lf 9445408580458776805384) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1071934784022118414) (lf 13355835527)) (node (lf 25841409253391) (lf 963882476215304259) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285601153092) (lf 9298113870836938735660) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1621357445551784008) (lf 131956428636256) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 783713206245908618) (lf 3244397) (lf 1153003976569258006) (lf 783713206245908618)) (node (lf 31339772698647) (lf 6715326490739862650896) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 117659421818926) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144046262788374702) (lf 16845553686) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825393673) (lf 774706001822973982) (lf 9002839861568947552294) (lf 3825393673)) (node (lf 4362575917) (lf 8265096187314162008080) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 12214452278) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 1130522267014070342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 11677491246) (lf 9003083065844430651448) (lf 1368103)) (node (lf 112713432342661) (lf 8855401012569777553438) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 9298122893429356281928) (lf 1892581) (lf 1892581)) (node (lf 9482770506746634698944) (lf 8781478916191355863048) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 8560262102494514708488) (lf 1335431)) (node (lf 15637733513) (lf 918834384642531382) (lf 9003074065242245660740) (lf 15637733513)) (node (lf 127008023044231) (lf 95669054717996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 9371909871923351961676) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3375437) (lf 8707538824106122330132) (lf 13624254603)) (node (lf 62126769446959) (lf 138546787237955) (lf 62126769446959) (lf 62126769446959)) (node (lf 43435743043599) (lf 98967723868206) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478797) (lf 972852292208517128) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731932296) (lf 3416479) (lf 134150485868566) (lf 9731932296)) (node (lf 135802102669463) (lf 7084333429808762830864) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 9298023803242437673012) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 16845684774) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12617678988) (lf 10940039198) (lf 1153022668266995760) (lf 12617678988)) (node (lf 4228309039) (lf 8264916051025648255006) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 7822338327135587500096) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 1130533264412213352) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9395634188) (lf 2483200005)) (node (lf 11745452171) (lf 963877535526600768) (lf 134154915053656) (lf 11745452171)) (node (lf 57730333745161) (lf 7527136367765052981292) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 14362001486) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3359063) (lf 9076689878363098628116) (lf 95117487743109)) (node (lf 12282388627) (lf 1080987066810892384) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 139104396091565) (lf 1130537656284774412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295408773) (lf 774698305241579536) (lf 91270471270436) (lf 14295408773)) (node (lf 106115288719541) (lf 8264961079325340647440) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 9298113875234985246772) (lf 5973401685) (lf 5973401685)) (node (lf 13724904574675183108148) (lf 138004682096688) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 794655) (lf 918841537910636588) (lf 1071975465952673840) (lf 794655)) (node (lf 1581121) (lf 7084369466302363254814) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 116561118134336) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 7969660047360073564168) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 81373390077966) (lf 4764803079)) (node (lf 846771849111306380) (lf 963880284506996808) (lf 140753863966836) (lf 846771849111306380)) (node (lf 1044953874296258696) (lf 7896125292435443646508) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911047) (lf 9371954912317672259668) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 3490145) (lf 8707610882799672016918) (lf 81605370723237347941498886)) (node (lf 103916265447573) (lf 1144046259834699888) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 954858784151945262) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438094895) (lf 1130531059751780372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963857191810515078) (lf 1008885487811190800) (lf 135250937036836) (lf 963857191810515078)) (node (lf 1548467) (lf 109960827043856) (lf 1548467) (lf 1548467)) (node (lf 123159866687688) (lf 105565330604086) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798732086116386390102) (lf 16845930564) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10773348927599370608674) (lf 810743594935025710) (lf 9076689898154307928120) (lf 10773348927599370608674)) (node (lf 614467) (lf 7896125284738862252062) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 139650862661696) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304359002337) (lf 91268592222216) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122313) (lf 3375425) (lf 9002839848374808018958) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 1080976073842098252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 9371909854331165917228) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145189) (lf 139653010145376) (lf 16175145189) (lf 16175145189))) (node (node (lf 9346855575561) (lf 3375473) (lf 8781478923887937257494) (lf 9346855575561)) (node (lf 65424633258023) (lf 8264852992934283558928) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 123156980039726) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 1130538756467507222) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 466965) (lf 864780749256523806) (lf 7969885243834116915238) (lf 466965)) (node (lf 8389107757) (lf 117657408552976) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 8855401025763917086774) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 1130537660177088582) (lf 1040507) (lf 1040507))) (node (node (lf 10847144912192639614982) (lf 819754099167117364) (lf 7969885260326791331908) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 123155906297886) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 9372026963314640552008) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 107761266884616) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 108860778528776) (lf 286725)) (node (lf 12282290311) (lf 98961281540148) (lf 127556503011396) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 9372026940224896368670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 13690847308) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3547567) (lf 127552879132686) (lf 110510650499207)) (node (lf 131403384938639) (lf 1144026466477916236) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 131952938975276) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 139654889193596) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473615) (lf 3277173) (lf 8707745990788493377558) (lf 3288473615)) (node (lf 93696104703966975552176150) (lf 6641602564839673528336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 9372026949020989390894) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926084202545) (lf 11006861348) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 466953) (lf 918823944785068062) (lf 134151559610406) (lf 466953)) (node (lf 12685058221) (lf 131951059927056) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 9371954895824997842998) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 16846258284) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3440927) (lf 9445795890026731372552) (lf 1335443)) (node (lf 101166211170440) (lf 13087719478) (lf 130855172161606) (lf 101166211170440)) (node (lf 1035945575395639430) (lf 7896017206044386557996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 131955086458956) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3359055) (lf 9932505108) (lf 1155085)) (node (lf 62126769446929) (lf 1080980471888609364) (lf 62126769446929) (lf 62126769446929)) (node (lf 12322920488879339913230) (lf 819750794927980590) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68726792233005) (lf 1130538755527983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 3359103) (lf 9002983967960930648086) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 95667175669776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 8265060178308352278580) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 1130537658029604902) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1098987168514752560) (lf 1302559)) (node (lf 8523341855) (lf 7527055295275178770462) (lf 8523341855) (lf 8523341855)) (node (lf 2072797) (lf 9298077853035035983936) (lf 2072797) (lf 2072797)) (node (lf 115457138711704186634747998) (lf 1130537662727225452) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 8707691942095406694412) (lf 11074084997)) (node (lf 26941055131661) (lf 12885450816) (lf 134155988795496) (lf 26941055131661)) (node (lf 110514274869385) (lf 105564659515436) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 1135030259721961550) (lf 7986864231) (lf 7986864231))) (node (node (lf 11610988677) (lf 3277145) (lf 130851816718356) (lf 11610988677)) (node (lf 64324987412517) (lf 1135030262339436640) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 7527172397661583638574) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167084) (lf 1062927584632987662) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838725143) (lf 810727102260609040) (lf 1153011673150652452) (lf 5838725143)) (node (lf 516157) (lf 7379562399781945344016) (lf 516157) (lf 516157)) (node (lf 5973385289) (lf 9298167918430513791028) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 16845832248) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 794641) (lf 1080958479508570156) (lf 1108016358136594480) (lf 794641)) (node (lf 96718788228421268288241712) (lf 7527136360068471586846) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14967038111) (lf 117660629778496) (lf 14967038111) (lf 14967038111)) (node (lf 70927023841377) (lf 7305586267904576503816) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 90169483231246) (lf 4765048839)) (node (lf 1062952877763625100) (lf 1135017065582231619) (lf 9445831962804215513176) (lf 1062952877763625100)) (node (lf 5302214667) (lf 1008900880974069804) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266164902) (lf 9371954913417183887446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387271) (lf 3178857) (lf 10066722838) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 17046683715) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1135002771931119662) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192058031) (lf 1130494776001740822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 188437) (lf 9664225296) (lf 828753594659766310) (lf 188437)) (node (lf 2056383) (lf 112159850332176) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 7896125297933001785398) (lf 761883) (lf 761883)) (node (lf 140204310421687) (lf 1130534361507938372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15369347237) (lf 918829986596020270) (lf 134152767569976) (lf 15369347237)) (node (lf 1728707) (lf 1008893184392675358) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 963880277192065096) (lf 843877) (lf 843877)) (node (lf 141304224686305) (lf 1107960283043069960) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 118756383326216) (lf 1106053)) (node (lf 127005875364007) (lf 12080930868) (lf 135253084520516) (lf 127005875364007)) (node (lf 47834057990151) (lf 6715398563727063498796) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 8855392030659290234956) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3342661) (lf 135249460641806) (lf 13490004101)) (node (lf 1071952929991475342) (lf 117653516173379) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464516) (lf 9372080991117006307372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 882780298318929928) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473609) (lf 3277175) (lf 8781541974282720559126) (lf 3288473609)) (node (lf 101717107957911) (lf 774698305979777040) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 7379517383576880857140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926084153393) (lf 1130534359360454692) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10330573028832359645192) (lf 954849988058832926) (lf 9076770953051996094502) (lf 10330573028832359645192)) (node (lf 16980091053) (lf 139647641436176) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 139650191573046) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 16846340214) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3244321) (lf 82472767504396) (lf 872488965)) (node (lf 127555698196616) (lf 918839888039215168) (lf 8560262136579375169606) (lf 127555698196616)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 139651667968076) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270329483268) (lf 3490127) (lf 7969822183543728963604) (lf 9887797121270329483268)) (node (lf 11216124835161333678096) (lf 14362632278) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430150867) (lf 8855256906177794457646) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873101) (lf 1130494775330652172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 3473791) (lf 8781695096670051434518) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7527082309176361648144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 963869282075787316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 138001057775664) (lf 16577880275) (lf 16577880275))) (node (node (lf 104464276177038) (lf 783720904101576748) (lf 15570108464) (lf 104464276177038)) (node (lf 17114341567) (lf 95668115193886) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1008911876090347584) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 1130538762775740532) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 127552744914956) (lf 13221601413)) (node (lf 59926672416781) (lf 1135014321366990912) (lf 134156257230956) (lf 59926672416781)) (node (lf 128107668906181) (lf 900814488709169196) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 16912449614) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 9076843000750429503508) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 16107462768) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974708232082422267924) (lf 8855337970971087274030) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298240007367613317292) (lf 1130494775867523092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171532435) (lf 878307490117713936) (lf 108862657576996) (lf 118208171532435)) (node (lf 1007677) (lf 7896071233846752313360) (lf 1007677) (lf 1007677)) (node (lf 119311441764553) (lf 9372026952319524274228) (lf 119311441764553) (lf 119311441764553)) (node (lf 1103514964915290292) (lf 1130534360702631992) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 303139) (lf 13087637548) (lf 1153056753127964720) (lf 303139)) (node (lf 1153027620231151800) (lf 8265006123018195828766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838175) (lf 123158187999296) (lf 8657838175) (lf 8657838175)) (node (lf 70927023611969) (lf 8781325793804024987656) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 9445480641351349747726) (lf 13355786375)) (node (lf 26941189316623) (lf 112155421147203) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 8265096202707324796972) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282160193960349040712) (lf 138552827412566) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 1071939182068629526) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 6346391609265000529936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 116559910174766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 1130504671606538262) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 188425) (lf 1144003925214478352) (lf 1107976775717486630) (lf 188425)) (node (lf 1126004373065187498) (lf 9664315408) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 9298077847537477845046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 1153059506470518852) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99517413499013) (lf 1080959579020197934) (lf 9076770962947600744504) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1144001175227056158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1144024264971239496) (lf 876647) (lf 876647)) (node (lf 1157564759124345056) (lf 7969822176946659196936) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1597573) (lf 3522827) (lf 134149546344456) (lf 1597573)) (node (lf 15637733541) (lf 864791194952532022) (lf 9076770969544670511172) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 7895990184446622285868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 8855401037858544992332) (lf 7852597349) (lf 7852597349))) (node (node (lf 80396297311661228071944203) (lf 3342663) (lf 6789077440436839301140) (lf 80396297311661228071944203)) (node (lf 26941189365777) (lf 1335374) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 7896017207143898185774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 9127026696) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 3219847) (lf 127553416003606) (lf 79724123619464)) (node (lf 135802505339063) (lf 94567664025616) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 8265006135112823734324) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363561) (lf 1130504672680280102) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14832279693) (lf 1008893184392585246) (lf 1062950674377408560) (lf 14832279693)) (node (lf 4362592303) (lf 7084324430306089467934) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 109964048269376) (lf 15101305037) (lf 15101305037)) (node (lf 141304224653501) (lf 1130534362850115672) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 9002749775282748817420) (lf 1409392645)) (node (lf 11745468587) (lf 105558351306816) (lf 127557845188696) (lf 11745468587)) (node (lf 57730333745221) (lf 100067101294636) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 14227767374) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3424597) (lf 107762072190996) (lf 11610988683)) (node (lf 12282405043) (lf 1135024762163740739) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 864786791201767470) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823949) (lf 1130522263121756172) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408787) (lf 711647910458277904) (lf 9445804904922567524374) (lf 14295408787)) (node (lf 4362543159) (lf 98965710602256) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 1144013269854961716) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 138003205521456) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999903581552427150) (lf 878307491996762156) (lf 16509747248) (lf 999903581552427150)) (node (lf 12819226783) (lf 7527082316872943042590) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1144019866924728384) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388927) (lf 5534689829625983565832) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3522863) (lf 135249326424076) (lf 1105927)) (node (lf 130303739125901) (lf 918844288233209928) (lf 135255903092846) (lf 130303739125901)) (node (lf 1044953874296258756) (lf 9298059827641410191404) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 9371909876321398472788) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 3408225) (lf 747680004737122326) (lf 43433863553039)) (node (lf 101716973740181) (lf 1135039055815114819) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 8265060175009817395246) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856700463) (lf 1130512368053829652) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 107212048023568) (lf 129753378816036) (lf 118209782210711)) (node (lf 417835) (lf 9298023783451228373008) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 864791189248278582) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 65428660084791) (lf 1153059505665212472) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 9076680890955053170744) (lf 1400995)) (node (lf 140750441906360) (lf 9371810767442782191646) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345490649) (lf 9298239982621621616704) (lf 141302345490649) (lf 141302345490649)) (node (lf 70926084087873) (lf 90169080578056) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 1107963581577953294) (lf 11208417415)) (node (lf 61026049777679) (lf 1008918473160097859) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 8265105209906579554348) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789404873) (lf 9298240000213807661152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206245908614) (lf 3309933) (lf 101165136543766) (lf 783713206245908614)) (node (lf 65424767508519) (lf 7084261372214724771856) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 9298122879135705120814) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 1130531059885998102) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972877321) (lf 878296495940796446) (lf 9076626837863919976486) (lf 5972877321)) (node (lf 8389140541) (lf 116557896908816) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 1144014369366589494) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 1130531063107223622) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10846928735012479320070) (lf 1135002771931029550) (lf 9445831945212029468728) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 117658348077086) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 9371909869724328706120) (lf 1925349) (lf 1925349)) (node (lf 1157564758318907584) (lf 9002839845076273135624) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 8707836055084459556872) (lf 1597575)) (node (lf 12416491657) (lf 954863182198366262) (lf 9445795923012080205892) (lf 12416491657)) (node (lf 1035945575462789314) (lf 9297942734051098345516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 8855446073854818779212) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3391821) (lf 9002686729286012026900) (lf 11476787339)) (node (lf 62125695688721) (lf 138551552344142) (lf 62125695688721) (lf 62125695688721)) (node (lf 61028197523471) (lf 9371756733043346669614) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930661) (lf 1130522262853320712) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3441021) (lf 135249997512726) (lf 1204243)) (node (lf 100617327796375) (lf 783705505234534416) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 900818886755680308) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753663541484) (lf 1130522264866586662) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14765162636) (lf 10603749406) (lf 13153894448) (lf 14765162636)) (node (lf 4228309023) (lf 8855211861385427648542) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 7896125303430559924288) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 1130534363923857512) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 972854491231944716) (lf 4630683653)) (node (lf 15772016811) (lf 1008911880586788928) (lf 135254426697816) (lf 15772016811)) (node (lf 12101460469257547055112) (lf 864785691690139692) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 1135024762163740750) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787525) (lf 3408215) (lf 9445624759837960749076) (lf 112709673787525)) (node (lf 16308953267) (lf 1080987068958376032) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 8855301942174068244526) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057627309) (lf 1130494775464869902) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295670933) (lf 878296495001272336) (lf 828752495148138532) (lf 14295670933)) (node (lf 12416639157) (lf 8855256889685120040976) (lf 12416639157) (lf 12416639157)) (node (lf 6510288983) (lf 8265105214304626065460) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 138005084799024) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 4362330129) (lf 94568939372588) (lf 1108004263508508720) (lf 4362330129)) (node (lf 4362543153) (lf 7527091324072197799966) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 9298113881832055013440) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099197104318) (lf 8707529810309797806088) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 675618012652552206) (lf 2617368583)) (node (lf 1062952877763674276) (lf 1080973874818842696) (lf 140753998184566) (lf 1062952877763674276)) (node (lf 1044953874296242312) (lf 8265060173910305767468) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911015) (lf 131955623329876) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 8781397859094644441110) (lf 81605370723245044590043142)) (node (lf 101716973625493) (lf 16912769148) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 963865983540903982) (lf 121510599237781) (lf 121510599237781)) (node (lf 110620845065368920025317422) (lf 1130533258775068692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870386419851410) (lf 1080953530431176720) (lf 140748495257636) (lf 963870386419851410)) (node (lf 1548459) (lf 9298059812248247402512) (lf 1548459) (lf 1548459)) (node (lf 123159866671304) (lf 9298023804341949300790) (lf 123159866671304) (lf 123159866671304)) (node (lf 13798732086116386390070) (lf 972885277557686299) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10773348923200854310916) (lf 864786796906020910) (lf 118759604551736) (lf 10773348923200854310916)) (node (lf 680003) (lf 8265060166213724373022) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 9372081002112122585152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002305) (lf 9127198728) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4899020807) (lf 3408193) (lf 107761669537806) (lf 4899020807)) (node (lf 96218744414351) (lf 13690830915) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601103884) (lf 8855446056262632734764) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638241481) (lf 9372081019704308629600) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3408241) (lf 9002839852772854530070) (lf 1140973581)) (node (lf 34638307581975) (lf 8855148803294062952464) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 9298167915131978907694) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084202605) (lf 137999715532836) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 729109) (lf 864777994370547742) (lf 118758396592166) (lf 729109)) (node (lf 12953559221) (lf 8855446040869469945872) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 117659958689846) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 1130538759688732742) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952352403462) (lf 864790095440904244) (lf 8560181070686570725444) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 9298167906335885885470) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 138551887888456) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 7969885227341442498568) (lf 548869)) (node (lf 15503646887) (lf 963869287243235380) (lf 129755526299716) (lf 15503646887)) (node (lf 1630279) (lf 138549069316126) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1135019264605536332) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3178821) (lf 129751902421006) (lf 13490004103)) (node (lf 131404458745999) (lf 1144026463994478659) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 9372026947921477763116) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742795) (lf 1130494775062216712) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140957193) (lf 3342709) (lf 8781532967083465801750) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 6715389541134645952528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 138550143057966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084186217) (lf 16845668388) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 729097) (lf 918821190502998046) (lf 135251071254566) (lf 729097)) (node (lf 1548469) (lf 9298239956233342550032) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 131953610063926) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 15972810779) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597587) (lf 3473695) (lf 9076897037348888281096) (lf 1597587)) (node (lf 127555698213028) (lf 1135007172595253302) (lf 134153707094086) (lf 127555698213028)) (node (lf 1646665) (lf 8264952087519248678956) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 9298239989218691383372) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3408207) (lf 1062930883168043028) (lf 42334217707533)) (node (lf 11215908654132681342992) (lf 14228414548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100949364644899552838074382) (lf 7822239238048180518958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630956) (lf 1153059502443986952) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013723795) (lf 3383707) (lf 9076770944255903072278) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9297942718657935556624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 8855355988668131672116) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 1130538757541249062) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 1144003926154002462) (lf 1107994367903711280) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 783713201815928862) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 9371864829330008408128) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 1130537662861443182) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 107761535320076) (lf 13221568645)) (node (lf 26941055082509) (lf 13087801408) (lf 135255500439656) (lf 26941055082509)) (node (lf 128107668906183) (lf 9298023798844391161900) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 1144037459110920270) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758472325) (lf 3359067) (lf 134150351650836) (lf 13758472325)) (node (lf 31339638464533) (lf 1135030259721961539) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 900815588220796974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8855504637150434525356) (lf 1130534357884059662) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838921751) (lf 819744752043212816) (lf 101166076067876) (lf 5838921751)) (node (lf 499763) (lf 7527136352371890192400) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 9371954894725486215220) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980628) (lf 1130522266074546232) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 794689) (lf 1080971124496269356) (lf 1153052355081388080) (lf 794689)) (node (lf 141300197744825) (lf 864777995108745246) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587295) (lf 9298122889031309770816) (lf 17114587295) (lf 17114587295)) (node (lf 70927023841345) (lf 82472499068936) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 747675606690611214) (lf 9597689991)) (node (lf 1433647) (lf 1135017070347386952) (lf 9445840970003470270552) (lf 1433647)) (node (lf 15772262603) (lf 1080958476085739564) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 131955757547606) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3211625) (lf 972859988790083606) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 17047249022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1144009971320078382) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735727) (lf 82466593529878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675913) (lf 13087408144) (lf 11140464678) (lf 1543675913)) (node (lf 1466539) (lf 9298077826646756917264) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 8265060179407863906358) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 1098986069003108379) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12148056197) (lf 107214061289518) (lf 135252279214136) (lf 12148056197)) (node (lf 46734412161093) (lf 1080950779504345118) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1008916274136858696) (lf 942181) (lf 942181)) (node (lf 141304224686273) (lf 7231952413996934955016) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 127552476479496) (lf 1138821)) (node (lf 8486322024707295297670) (lf 12080144436) (lf 140750642741316) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 7084333445201925619756) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 116561923440716) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490069641) (lf 3162439) (lf 140747018862606) (lf 13490069641)) (node (lf 1071961176664260750) (lf 123151745400899) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990904631520952460) (lf 6715425586424339398702) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943819) (lf 1130511267736879112) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 3342711) (lf 9076689879462610255894) (lf 79724190736521)) (node (lf 135802102669491) (lf 7822194185559232315408) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 8264961099116549947444) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577380161132323242032) (lf 1130537657895387172) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 253979) (lf 963857187447791646) (lf 9003074048749571244070) (lf 253979)) (node (lf 2072765) (lf 9372080975723843518480) (lf 2072765) (lf 2072765)) (node (lf 8389369941) (lf 7527172407557188288576) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 17181925504) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 6789140486433576091660) (lf 1409359877)) (node (lf 1400875) (lf 918839882200670272) (lf 8707836089169320017990) (lf 1400875)) (node (lf 57730333745223) (lf 7379517379178834346028) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 9372081008709192351820) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940491) (lf 3539279) (lf 8707691946493453205524) (lf 9731940491)) (node (lf 11216124835161333661712) (lf 14362001475) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16309199059) (lf 100067235512366) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873069) (lf 1130504670935449612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704687637) (lf 3506559) (lf 8781713111068560949270) (lf 5704687637)) (node (lf 1515577) (lf 810727102998806544) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1008905279020580916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 138001863180336) (lf 16577880243) (lf 16577880243))) (node (node (lf 122056462221454) (lf 810742501865848876) (lf 15838576688) (lf 122056462221454)) (node (lf 12819292335) (lf 9297942726354516951070) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1080969471202017344) (lf 6510338079) (lf 6510338079)) (node (lf 141304358953183) (lf 76974940848136) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 129751768203276) (lf 11074183301)) (node (lf 59926403915789) (lf 1144019869408149568) (lf 135255768875116) (lf 59926403915789)) (node (lf 119310502109321) (lf 7822320301741961707564) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 17046683726) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3539291) (lf 9445795896623801139220) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 16107044931) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400518164) (lf 109962840309806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1957999) (lf 137998641790996) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 918813493921603600) (lf 7969885242734605287460) (lf 118209782145171)) (node (lf 516147) (lf 8265006115321614434320) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 138550545711156) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298262528114529304756) (lf 1130537659237564472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 319523) (lf 1135001675037114412) (lf 7305793459875714990136) (lf 319523)) (node (lf 1153027620231151800) (lf 8855301933377975222302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838173) (lf 9298167925027583557696) (lf 8657838173) (lf 8657838173)) (node (lf 70926889525345) (lf 9002686722688942260232) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 9529851918) (lf 10134610055)) (node (lf 61026184060967) (lf 112163272900684) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 8855392013067104190508) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 139652339056726) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 711647915559436422) (lf 3342697) (lf 1098960780235505686) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 6420178585559972954128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 9371900848231422787630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017710) (lf 1130511268676403222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 466967) (lf 1143993478645571600) (lf 1153012772662280230) (lf 466967)) (node (lf 1548349) (lf 1134986279256702992) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 963870381587415094) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 16845946950) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 125906229502117) (lf 1080971124630487086) (lf 9076843020541638803512) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 116558836432926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 116561655005256) (lf 843843) (lf 843843)) (node (lf 1157564759124345024) (lf 8560117987306438590472) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 135249057988616) (lf 1138823)) (node (lf 12416508041) (lf 878307492667850806) (lf 9445705851019532632132) (lf 12416508041)) (node (lf 127008023060679) (lf 8264925065921484406828) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 117661435084876) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3408201) (lf 82473304375316) (lf 9597722763)) (node (lf 62125695688749) (lf 639043) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097415308) (lf 8264952088618760306734) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 9127813128) (lf 1941613) (lf 1941613))) (node (node (lf 9731948684) (lf 3375485) (lf 129752439291926) (lf 9731948684)) (node (lf 101717107859607) (lf 9297933711458680799248) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 8855301945472603127860) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419347177) (lf 1130511269750145062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832607381) (lf 1080950779504255006) (lf 1098979471933243440) (lf 14832607381)) (node (lf 4362592287) (lf 7527046288075924013086) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 9298059838636526469184) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 1130537661385048152) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 91268860657676) (lf 2483134469)) (node (lf 11611234443) (lf 107215269249088) (lf 129756868477016) (lf 11611234443)) (node (lf 48933166948361) (lf 9297978762848117375020) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1144030862041055310) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472331) (lf 3473749) (lf 9076680871163843870740) (lf 13758472331)) (node (lf 12148170899) (lf 1144031961552699459) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 7822284274044454305838) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823917) (lf 1130533258238197772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283283) (lf 878288798419763216) (lf 9076897045045469675542) (lf 117110136283283)) (node (lf 4362543157) (lf 7084369458605781860368) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 8265096207105371308084) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781798484) (lf 138004279394352) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 253969) (lf 900814494413422636) (lf 17180917808) (lf 253969)) (node (lf 17114325167) (lf 8264952079822667284510) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 8265096213702441074752) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106334) (lf 6789068426640514777096) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 8707836057283482812428) (lf 1543577607)) (node (lf 130303739076749) (lf 109962102161480) (lf 140753461313646) (lf 130303739076749)) (node (lf 972888033719779464) (lf 9371846803936382615596) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257831) (lf 123159530176596) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3440993) (lf 7305658333195195957270) (lf 43433863667727)) (node (lf 134702322573461) (lf 1135039060579942512) (lf 134702322573461) (lf 134702322573461)) (node (lf 117112149942421) (lf 112161863598126) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438324303) (lf 16845537300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118209782145159) (lf 954842291477438480) (lf 130852890460196) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 9371810759746200797200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687700) (lf 7896071254737473241142) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975031351) (lf 891820483057057819) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 1144021519279570988) (lf 108863999754296) (lf 1466531)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 9372026958916594040896) (lf 141302345474265) (lf 141302345474265)) (node (lf 14167680482238421401664) (lf 8781388844198808289288) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 1152999578522746894) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 1080976071694614604) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124496039062568972) (lf 117659287601196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175145191) (lf 9372026976508780085344) (lf 16175145191) (lf 16175145191))) (node (node (lf 783713206178758790) (lf 3162479) (lf 7969822184643240591382) (lf 783713206178758790)) (node (lf 65424767508503) (lf 7526983229984559317008) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254355) (lf 9371909855430677545006) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144045712696983726) (lf 1130534358420930582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5973155863) (lf 878297595452440606) (lf 107763280150566) (lf 5973155863)) (node (lf 4094074925) (lf 9298113855443775946768) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 8265096208204882935862) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 1130533262130511942) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10847144912193109418018) (lf 1144009973803499566) (lf 9445840952411284226104) (lf 10847144912193109418018)) (node (lf 125907571875973) (lf 9371909846634584522782) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 123158724870216) (lf 1990885) (lf 1990885)) (node (lf 1157563658807279808) (lf 9445561702846107680776) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 8781623031379431981064) (lf 1204363)) (node (lf 15637880997) (lf 963870386754863158) (lf 118760544075846) (lf 15637880997)) (node (lf 963880284776317062) (lf 7379508371979579588652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 123158993305676) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3440973) (lf 9445408587055846572052) (lf 13624270987)) (node (lf 35737416605713) (lf 139646433083459) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879339946054) (lf 7084369475098456277038) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930637) (lf 1130531058946473992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3473789) (lf 140747555733526) (lf 1543675923)) (node (lf 135801968418967) (lf 7822203192758487072784) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 7896107282434980642868) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663541480) (lf 1130531060959739942) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14765490324) (lf 13087522846) (lf 1098986069003108400) (lf 14765490324)) (node (lf 8523341879) (lf 94568603549726) (lf 8523341879) (lf 8523341879)) (node (lf 1810645) (lf 8265060184905422045248) (lf 1810645) (lf 1810645)) (node (lf 9335178535360133824700) (lf 1130537662458789992) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 1098955282677366796) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1008911876090257472) (lf 140751984918616) (lf 8633859947400709554314)) (node (lf 12101532535098123517960) (lf 7896071249239915102252) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986815079) (lf 1144031961552699470) (lf 7986815079) (lf 7986815079))) (node (node (lf 11611021453) (lf 3424599) (lf 118757188632596) (lf 11611021453)) (node (lf 16308920467) (lf 15033720928) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 105564793733166) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127590573) (lf 1130511268139532302) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087049461892) (lf 783715955024183312) (lf 11006246948) (lf 954862087049461892)) (node (lf 12953526455) (lf 100065222246416) (lf 12953526455) (lf 12953526455)) (node (lf 5973401673) (lf 117659824472116) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 138005219033136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6509813777) (lf 107213927071788) (lf 1099005860212703280) (lf 6509813777)) (node (lf 70922862534705) (lf 8264961087021922041886) (lf 70922862534705) (lf 70922862534705)) (node (lf 17114603743) (lf 9371900858127027437632) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 9445399573259522048008) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 82472901722126) (lf 4764852231)) (node (lf 1062944631225090188) (lf 13423108168) (lf 9076843038133824847960) (lf 1062944631225090188)) (node (lf 1663051) (lf 112161729380396) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 9372026969911710318676) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 3162467) (lf 9076545764274534137878) (lf 87420906365067)) (node (lf 134702591025317) (lf 16912449603) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 1008901980485697582) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735787) (lf 1130537656821645332) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870385950048390) (lf 1080943082922860560) (lf 8707836070477622345764) (lf 963870385950048390)) (node (lf 2056381) (lf 7822338300747308433424) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 9371810780636921724982) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 972885279906660420) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773348927598900822020) (lf 900815593925050414) (lf 127555697705016) (lf 10773348927598900822020)) (node (lf 1614019) (lf 8855355976573503766558) (lf 1614019) (lf 1614019)) (node (lf 140752589668572) (lf 112163608428616) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358904033) (lf 972852292208689160) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4899086345) (lf 3440961) (lf 108861181181966) (lf 4899086345)) (node (lf 131403384971431) (lf 13691805772) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 123156845821996) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 138554572243056) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854093) (lf 3457393) (lf 9076626829067826954262) (lf 26939175854093)) (node (lf 65424633159703) (lf 86871082516496) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 9371954891426951331886) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946225) (lf 1130504672546062372) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825377289) (lf 878307491057238046) (lf 127554489745446) (lf 3825377289)) (node (lf 12953559213) (lf 123154966773776) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 9371909859828724056118) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 1153059506604736582) (lf 2089211) (lf 2089211))) (node (node (lf 12282355879) (lf 864790088998453300) (lf 8707755023276515573828) (lf 12282355879)) (node (lf 7822338331541218279556) (lf 9371954882630858309662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 139651399532616) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8560172030501967134728) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p37971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac9d9c1b717f54c8631c83df24e6101499093ad8b3e067a9cec259010e02349ce92730716067c0d080b5275a4c8412e53b18efe4aba990c3df0c724c8409a8404a75b0e2c0d080b5033e49cc1ef836b273e08d409a8125080a17cc9d653af836e07140e18bcca75b4eb43d886f6a75b11b42c1539d84b24e729d3c76f0eda0c84295539d811a0f7c2cf9273080a18e42fd86350be615c42288087071609741328367273e08d40ca82ed02564e9c1b3939d02554eae07881b2a75307140e18db71a2a1cd46e7539da73a0d0a9d3c227041e4e760a592c9836e070c5e84793a4e61b0a12cc08d0c620f7c12c927308090a1e2e085da84b3109c046808708a2111422782590e2618c41f882870d8503f608280fd20750a1e3c992c884b31c4c31883df0912095c12c8255080a1b0c3c2877d0f221e4c9d487b3274e4e74377828727554e9e25d8603274e025c0148135033d4eae1ef840509764e9c3d986ef07521fd2257c4af0e614ea695793a306d94e9e31d8659274e04148329085211a4ea484553a7a0de46d48d5913f2366468402f872509f2188c1ec84130e6e4e9c44853a98c461c94337873711ce4e9e48a8902a74b025c07753a3816a067c0918028a7431eb4376539f83aa08dc014539d8fb61bb29bbc05b26ed4e6e17a81faa7330ea41e553978c9e4e561ec8410a7270f640328412a72320d4482c8f912094e3e15a836ca71b1f8c07a538b83a6197430753898252145425c538789a24da29c2c8312707245440753819216216a9bfc66d26fb07e49bdc6f311c94de64898856a6ef0f64208937581024dce447891310194dc600c801f01dd4dbe11a82889e9f3d3c1638edea6db131c48e88b5922222d29b5c77925094da61ef844f26cf011c20153658c1e1e043968582a6c70e541e2478986ea1e229b0c3d707d54d7e489888ea6bb07340ee47898ef21e229adc10b20994d660348090a6af041c086903aa6ab05e40b6818521294d4e32886808e531e0439453518de208d41b647298e52160a9a7c2c70c3200ec0ef534d8c2e10d4337534b8e8a1e6a9a4c1b107720ed407a53478b8e0ee43de53458b360fc424747418efe170c3b587ba8e7b1d0439e860ea6830dec352878c8f3b1dfc1d685bf0fc61eec32c83830b2e1e7434483d488fb16fc9a0447788ee158c23e53438b221a7c94253418efe1f8c99fc3ad0f794cf63e18e7aa6774cec6e88dcb0f86373a99dd33b1cee1f1c73a533b8f961f4473e53398b421e723fec7c90da2495a1eac77d0f361e74393862f0c1d0f4e1ea835907a51fee02883fe8017002c3fe87faa66f1a3c236532f80ee4cba99ad27f11a54cce021813d026a0d0c1e383c9010e00a42cf81a12663057c04b81ac903f244440f532f87c2149c32f8424a65b0edc3df532b8c560ff2987c7030c7a19c2436c61903b91ffe1d987b88ff3138c2ab45e790da21bc3fc87ff121223ac3af85e70cdd00260048001261d4ca615e836ca64f014409f5325803e056a991c12102bd1efe3bf87bea6430f7c0e8805300514c7e318848508094c7611a825a91ef244c47b531b9d8e160a98cc63900a61002445c8d111154c5e48a8830a62b1c9c3b953138caa4c2a988c12306d920e6090804f05c604fa400c80110714c3e30b866f25960fb2462c8f911894c361f0841ea6170f8421053098cb6198c145530187c24c02413c807104d4a4694888aaa60f1a243765305914a245a981c77f041e197433087bea603198c21052ff83a6083a97ec12702b14bee0908158a5f3166493852f782764bd609a8028a5e718143a452f1846a0a3a977c65f25db0f8421252eb87c2198c21252e983a6198c10752e787020f4240cc90b10314b961c183d0914b249c452481d91f22072479c90b11e54b8e2ca848ea5c3165c1c492df8efa1e7296ec915111122ee49388ba900f201c455484992362122461c8dd11854b6e3ec8dd8a5b31f843ee8e7e900b201445f486b9186237443552d78b464b561c081a0a5a7222c4688836a5a30dfc95652738b4649ca967c5a525911ee63bf87b8a59b0024000861707d619bc965c889122a239a964c38f03414b1e34486c4924b249438752c590c2244448e52c3846a0a2a960c6530d014afe2f9876ea57b17fc30286eca57717cc2fa86ec924b249449388fa91ff201c47f52b9a4fe245a95bc77b0b6e1b443d252b586fe0f2a959c0e9024203ac01452b1818e0682957c1d503ae0db2956c23504c14aae2348582a5530d7414552a790060f12952c1e1070a096a951c0eb03654a8609481b090bf246c42f529f87c60f942c1529d8956142a93dc6a104a5246615a880b846a0e141b64803a50621f22afc77906f61a8438788fb11fa202c40188a512321e342af927aa53706840ce8387027d4a663148680a52f18d420146f5905e1bce489883a81eb1bcc2fe86f481e703cc00b80f4a52b24c4441c3c51013202444148559012215246fc7f911be17c2949d28f0f514a46480892ca51f24b4428c90110a14a366b083311a414a2e1db83a90fdd213e493884ea51304840145287895a13b2942c70f0f1a23f4941c91b123120864938820a50324bc414c8dd105149fe4938924a4fb0f2c1ad8324a4f7158c2515279868249de1be83caa4eb2494493887aa4e7032c938c38b034149be827903b0dfe4142936c4670919) (ReplayFast.packedGroup 6 0x4f341ac81ad0982416c085902d02e2412a82dd1ab02e24392260c35b03261302418c63903e1135e26b8105210605f482d44d7a14a05f48d544c18aee06ac04b812b0051065e1c393cd25920d7c1ac83df036206cc0cb84c10332025c01480cd09024a82260c3df033a167c2d1931f080a184431a863909ae40ec85291ab236646bc89f84c1059a093c611419787be04840cb809f0051135e0858830832f0e1c1af8197027e135c2c153c98da2157e151855ea7771c9c3a4538d862a0e049c653ab8e4e18d43a4538d889e4eea815c6f70e351ed61ac85c98b8206ca18ac259089e1144043808d011e17249c682170f6a4eea187c315061e0db2418c83120551ed69c6833f06821ed4942c599050d40ae825817d20551ed66e585e10fd61f8c3f483c70f8215ec95787b5250a03bc00f809d06da0a2c95e82c0a50b03f4144829101321b3c06683f1276606dc6038bb9173e2fbc3bc858f06ee0a8c35092848f6b17843f587e90f694e362f093bb07961fa43f583a907561ed607980fd27564e343da93b2a78f0ec41da820ea78b0ebc19153bb8b320a1c96453b78242056a9d9c1b718014eae31884890d994a4e13c877b25254d6e320864322f107760e68037049e07722e4c08d0b924eac978483182164d6c818904b2092413c32081cd07b21c24124866d11ce239448a89131062223c0ee81db00020b0c209813f09f6048481653ab833606842b7859f27864ea61d5927903622f56090813e81fb03f4814810b20dd17265ea85c88f6b1ed413181050dfe421a5eacbd527854cce04b80f097ab0eac97845c984b2113c222845107be021c046808f0b9218c42448405019a167c0108099033e04f49e183d107960cfc5ea933325e14e8e04b80cc8b9317241e893c28b930f7c2e492c9279a4cc49d180cd0052120424392a1033e171c09181210fea0db40d6871b050203c29d1d331016e025c9da81b30ade171c3cf87f0a6631dfc3be87f08b9349e41e5833f0b922f549789331019a0fc4243819f027e048409193c4a663007c9984bd597aa4e8c9d4813f033e15c42ba8529255e0db439782c0a7530fc425680cd0a56025c0d98158a74715dc2b7857b0b8a067c957836d25f60b04397852e97ab007c25a80cd090e067c09081230a5615ec1b645c987be0dac0ea8099005203342408487033e0484092858317aa17242e292f08b9317240d680f105021c6c0e28e728b932fe43f085c897ab02645ea92f0a6431c9c3a647718ee217fc3ba4bd5833e04840d680f10502071413182a318fd098e8d791b10df646b212cc44f088a1144043808d011e0964131837f17aa4c841d583cb043a0cfc1bf83ab07a24eac9d493a2a7570f7c38d825d06d608dc9cf823527564eca950d2a10b054ece93993b527654eae2b793aaa767067c3cf81210fda4ec62e381b0a75b04d49d653a987be18c42448255080a167c9d493b1278d4ea61ef859f033e4f1c26b81350c1a180c957876f27912fe60db81c517f14e8e93983df03360684272931f080a18e4132532197aa4bc297ac661041d4bc60e293b297ab098c12c844f010e023c2f087eb0fc6166414392f9274a2f543da50a987524bc25eac1b7181230043688be88f6b46c4082908884c70e2c22793c30bc21f0412c845107be021c0468dcb0ade15ec2df85c10342067c93993b5016a098c95787b5274600a4318836d02661e7c11a871b038606dc5d98bc517a62e8c5ea8bc7179e0de43bc86db053a4d0a131c08d010e113c9e18dcb0ade068413185c106c6097431887b5133606f45214dcb8b32176a12cc3df010e023412c86090bea49cc1c584050b3e06840cf80b525e91ed61ef85e324e60e2c97c80b5033e4bd420245e387be164c2ca840484c702d49904259889e11441ef8087011a023c12c82630cb21ed41bf83d30bc60f4410e833f075a097412d876f091202d43068727276e00a23dac5e107be4b249e6927307164ed43da836706c608dc9cf823527964c842b7859f0b4a06c498f812105da1c840e281c31a2a32ec6e58db7275242a23dac38b24e60f7c3da859f263e101431c825c8f6b19641ef93c70f6a0ed437b426384b20f7c043808d011e098c9e593baa79b07140e18a3ca7970d8c1ae8237273e08d42f192c9033e048407881aca777113c2f093bb27854f262bd852902be06c29e3c38b034202d40cf8029274604849e2c36d0af606c29e1c1c5038637329ddc44f0bc20f7c043808d06fe0f4c10e825d04b618c42448405033e02d409a8029273b071455f426384b21144043808d273a0f7c2cf927327760e2c98f8405016a18e413153bb87be167c1c59321263e09729cec5750ade0f7c1b182350f76167c939931f080a17cc39086ee8bc70d741b183d08bc3178c2b785e084b31b3c227844507be021c046939d06fe09641b1939f046a49e41e5833f24e64ed49db93b927761f8c3f580f4a7770f2c19793baa78324c443bc357110a21da9ddc1b7038a2fec67d8d431b020acc9dd8e63096a171429453bb87361f040a393bb1ce61f9c3f08e791cf61de42d987570f524efe18193bd925621a64888868a7770a748da91ab09f24682854c29d025e42a29dcc6590f5a1dba9dbc3df0bee12dc202859f026a13b29dac3df0c6a10142cf84e7033d09669ce837f04b2097410e83cb0f660ea41d581c501ea)) (q (ReplayFast.packedGroup 6 0xe48a554338c9e01940e783d9021e41940bd818904da42848a881f90242211443c8895082613d42ad93b702be50c61d885c8a85f167c0ce542d8bea1bc2a15cb4528530e040cd542783f20ab49bcd379107550961ae8288a84717dc3b653f3874e0c8c1ad83ca84974fcc125542189121012409c3df009a204a2f5c4e109c617ac8a542db85c2138c3a642d585b60b541b6541fa8164c54499541d8e4a1d72499c1cf1265506634286a8a80303e407853d78caa0f8422393d6a7eb099c078538387b20bfc9ef8775262b50044494813891210023ebc4870902160a343c51f02bd139626291588497454c272824a8bd718848ac45e980b6502a272c5e50bd21a1c3eb91510bd6204c89d805909c9204ea0c93150d0f17ac2f2914d00b61a1c32b86512276455c9fa82fd010220444688843283a07e2343d14d27ea016c2f482fd01021a1c89d913f0bd6179440888d1108607e4133826f22ae1c442f745e9a2aa18748a583df0bd219549c145e9a29a455430e914b0c36456430885e90bca4fd402d83df05fa113426f82f90102100c9958813009a21e444a841309ea154c2ca819ca8371b54740540f92262422a06c7a31d014fb627382e10e991d560bc90a08db305b4868426982ea4542125d15304d2092c3eb91510eaa456c98a9147043244ec0e780590c9a1396272881111a2210c0fc86d904ce195489f826f0bde455a9cdc1cf00b224ce326939a8eab1f5c8a8865507c2506c89d805909ca203c48a88890316451c499940c88870f5c01983ec849709a48a9824b088644ea36cc711283a455a2f7c6890de1110e8a685ef0c9e073c02d83d901024ddc40788131022245443c88d111c2225442184130eea07e4133844322b61d542f886830db2455c391c7110ca21bc2221c64f039e07e413383d9088517be17e93f484971a1c8a94245849609141ab42f987be0be2221c653281e181439185f10db2455c38886f087d74fb43614269a2a6455413487d722a2506c89d8059262a451c272880f122a22242f793130886452c1eb803307da0fac9f584bf126612ec23891592142456c81882e105fe01245ea90d0a83b09bc89f493387ae24ca272c65507c23c1c0408175030200ac01993e121a242848a584430c56100c2008423095a139424085250b0517be02c81cf101e204448a88d11112210c0fd85ef0c9a456c9898443229624ce01983ed27d612fc499915905c24282a0dd315283308648a35417847a0db2a06d14b2707110c2105321a706222298ac7d703164542499c03307da4fac25d91590c524c823ebc65507c2111c2104269a2aa454c8a6826927e90be602882f88eeb073c32781fa84d309a489d868784325052281c4bb09c20fb48a5426980b60bf4040881111a2210c4098879112a0f640e7864f04d2456c9ef81fb21a20bc428142fd805600cc01782fc8a07456c32781cf07b23c1c40788131022245443c88d111c22254421841303f607e427a875504ce05742f886830d0a455c32886f10dee1c541dc85c70f7509a632781cf00b64c548688371102209a446882f1108607ea1b8c08102ce00ac01982fda142452c27083df0c560be6226840284d3194c32781cf07b23c14781880f10262044a06891510f2234437c913f11c2240c44a893310864e5c209940f03f607e427a85030e461c9c17c82fd04da09a413787750be245648ab87a10d0e1c54251915d11561e1c48087390fae21d41b88356a62b194c32781cf00b60f6428f94150636057c98a87750ee604848ac87a10e4642840178081101e204ca06891510f21be489f88e1126617c434291570e2a45743c383c30fad50560c29146a8270484850541184da07e2a07c3d9039e193c0fd841305e213d43b9540d8c9e073c1ec880f1026204448a887911a2238444a8843082607e427a82670ee6181439186f10be21a148ab540b87b2192c27c8412a8130ee49d853e3a7c62112a03c00d0032138ca02c2e1027d500e3b887730cb211f2a00c8d110854ffe2bc848ca7fb184c33753fb8cb21ddc9fcc6050ded146628c85150b054fde337935f11c9001e03a913b00ee4534327806f20ca000c0008005000e09b406c81f9034a211443c8895082613d427c815d0636456a9fac18722a14fce086913ea7e309bc0fc53ef839e190c2f853ed8c0a1d1a9f5c3d70c4212f41f6536796da2e143688b8c8a630f8422293668a5f14bc2bb8530a60301e498053e9897e0fb29f3c63509be4da294bc3df252d4f9617f93d0a7c721e4477866aa7c300c40169030a7bf192c2828412a7bb2344408432b8cbe01b4211432986520d8419553db8082043c9d1534f839a4d3a9e8c1cf27a103660e7826d03f203649ecc83f1216206a9ebc51d08454f56008800d02b14f4e006815aa7a3190c03081fa883b0f8420e42ef80e61082175c2ef06b60baa9e7c593279b16f42ed53cb8a3610720b0c37506e20dcc616415d82c200640ae538d8c7e1854392866911ca244c484875c8ea3164c2a885da8e971d442fb874a8d9b007c05b929a8d931b342fa86c8a63f165c3f285dea0b71de42c880a726821a94816c253123e2136480884c89af0674090929a8983176c2df87ef0bc10c56320866e84b308c413c4197862a0964227844508a20f7c043808d011e109c9c683812592065c26081ab01fa064c26b44c1a592) (q (ReplayFast.packedGroup 6 0x512c8a59159000a00e4392938d0be240c43d087a30d06064c8ab836d0cba09fc37b43e9884a01ac090815f05e20bf402183bd06720b0c09f84bb09c2138ca25914b22b200141f487250be21d7439b86830dae1a6c3d0915722aa197438986eca90b51440909484a92f0ce4a4ac2c3027d524e89d948f28ad52460b290d0a91f085c212548d884a001c30a861722b24f9c8a5548b800e453432083d9084a0c5447388e5122a244c444888f082613d42ab855b0976113c8a5803d07d951f600393d105e251f2a44c8791089521e0e783d91076223c0fd841305e213d40af54858642057aa41c04300d20244a40c12100520304a3fc5a308d2124a185c30b06d90bf621280070c22185c17e537d839e4c3c137937ca8fb073c0fc826704de455c32c87ad27f24ee2a3dd06504da07e4422887911de19ac38491550c62204c08b54218cb250829bfc1cf04de1c0c9bf537ba6f619b2a3cc09f01e151de01e934d25964fa2a3ac93326f619baa15d031021650aa366c5a30d994f2e32f93caa8e72354459c91b11654fa61eb861727d151c69d0914aa8cf0f64a3352eb80f24baa212c425227d51be0e7827503f151b61eb83eca8d718543375469839e07ea7eac04d1fa950863d6876ca5eb01d40e9832125e93f561ef80070c820c549fe861128424552212cfd5030e1092a33c4fb082551963868670a7e3073c9f848bf8ada22fc48888caa8c7190ca0854618136160aa2fc07325d9513e30b863d0e0619b2212c42522a14fb60848080a7c3185418a53a18e4e18d49f647558d124e82212c0070cce08a4a2790d100ea1d541f086630a3a10923aac0070cce08b4a2790d1045201d40e98fd51e0e45341ec86410866016ca2f845907be1d5427a8413111e244c406817921420484028810d005202049f08195013614623aac31700ea1d52a2fc05b000e10cc32083d9062e01d40e9875509ea104c4478913101a05e48508121021a0204015803322960f7c27083ff005215742ca86cc8eab057c0908754a89f05b47ea543f8f0e39fa9ebc7090cd9454e03b93d690e313542c146d987c201dc293842281b70f84438400781b6454c32a8007084e0f8436c887180da108236ccfd501b621c403b86d890e3036c00384272626454a06dc8711faa036c111915281b7451c06d88711faa01a4a284871a29a001c216914b086245444389152a84f50fc81848f1922a23c206dd14d000e454c06d942722a210c41118fd4a84f454c1119426a877093430e84712831509e7ea9153000e10b48a5887184d21d5240dd37905551a1e00f80f681b7036c272d15106e306248a342f9839e509a06dc0db229909a6315826881b70be489d864f00ca073c8a383d9000e109c8a9913f06e23f54a2788710bf217ec2f985f50c4e4554343906504da517c0fc883d107620fc48a89131216222442b881b2876518427290a10242010c014809301b2036c0d2849d25f6455c95d86f1076608ec14444e58c56452c30884e5007a0fbaa30c3bd054e1a8c1564687a2a621c431391550c56452c2fd85f905f20dc47ea944f2276451c89f8007084e5164090804328661a1c01480f9021e20f40499031122a00e41268471102e02a2483c8450e7621e4483487185f20dc47ea944f2276451c89f864f00ca073c1ec8007084e454c438906504da07e4422883b107e21e4489890b112a215c40d945f28761a043289157093a105406e84f5034a4edca1c545f81f203fc0488041206121c617c83711faa513c89d9147227e001c21391531e0e51640908043286603e41de86871076244c42b88710d02180430186510052455c04f80df04de4edc15685190e0a13748ae85d70ab91a1e0328686a8bb1f7ca2dc5bf0bbd5166850945782f6451aa28c16f21a150ee37c9415877a0ab2438c6f901f2043c81883bd055a0abc137824d2876455a1b8c07b04490be61b882f922a10dc6003915308620dc217cc00705f2454a408c7871bb10be617c862b229610b41b8c21b1fa90be68a99147000e086c7ea842d229605fc850826989c20be2125c92710e20d5a003d1530496001c039906500da3f5403b90d100f244ec02a801d04d244fc223865502060dc440888d11086504432693cb22b5001e1259153282a088c00345eb875a1f841e842fd8bd64da48a54007a2a6092ca0a8fd528a244ec8a6864f28ae44fc037906500aa040ca08883b1226203404082fd000e4542a08c1cf2821515e36c8fd4a8ab051c20954538e4e1db2272c62b0c5213948a554519faa01d436c5415a82a01a4a27d0d102de451aa0ad4151fa9513631386890e221b1aa25c5eb0a05512630286f0a86f0bcc3ba543380860242125d43304963f548a98223228e03e489f9449286e0242a24c041021640c2a19c24b1faa454ca19944787c21954225842089e7138c2ae44ef89de15c4279541f80ca507aa19c24b1faa454c1119432a88b05f4850544382e24542a20c165214150fe1269154a87b0f7c2015433a8664532a1dc71122a950e60bd90a0a867451c10d913b227e50cca1bc453286b06248a85433a28e2d6c044816f286a4344a19817b031242848a885eb024215742cc929aa86b01940b790d1286640c40bd81892142454409094350d0f1dd449982f10d0e456aa1ac64f00ca0f6441e8845122a21e44448895082613d42ac850309c2) (ReplayFast.packedGroup 6 0x1df43cf433987be100217ec3df07f90bee32f86d884d70ecc3a042658efe4d1a107c07925d100261ef9318800f0d9c1b18324800b09948a6800500ca44ec02f9065084a09ac0348217227e451c0048007011a023c10782fb077a428497d81ab05fa15342a793a927862d4a17ec42504ca453400280652276085c27242fb884a09948a6800500ca44ec10b9456841f05540ff80f2800f1094132914d000a019489d81d300be4194135806905f6022400382fd02424bec06f80e70052180410742fd884a09948a6800500ca44ec10b9458800f1094132914d000a019489d821705f6022417e913f228e017c83283bd001213d413580070c8201a478382f10642053c0aa81ff22b603dc2f3818902f6027c19c91512142146416184dd027d0bf6132914d000a1094032913b03a609ac0348007085e10ac8a8914b28b20f7c27083ff26d218c4a4042fb884a09948a6800500ca44ec10b9147227e09ac03480070122011c0218041229610ac1de942a80131094132914d000a019489d8217228e09ac034800902be0484a1c400984ca45340028425001202240478065227644fc10b914704d60ef400083d9000e0bc417d9151291a0bf418a817b11ce23ac850891511f20484444886f0a06525a17ec42504d609948a6800500ca44ec10b914703a6001c034842b28b20bf48a5400984ca453400280652276109489f8217228e09ac02f9065077a001c3208069083e0244213837122a252342278315229623a44758009259a242c47c84bb08de216c437842102be007c0788267050a455c38182ad0552042c12093db20611086132914d000a019489d8425227e085c8a383bd04d6017c832806905e207fc19c80f1058605ec00f813f2141107e007801101e207fc0af437184ca453400280652276109410b8370881f19041ec93f7081d1056256852885f709ac132914d000a019489d831706e109962128265042e451c20f82fa88071be43764265800e109420a8445229611248a884272276190c0e7826b00d251dc9a690a111ce239448a8913111220ec210914704ca000401c81f92062099c89f826d20ca043c20180f08843109420fc4492869105689d83e1084a09ac034841f0842147429085250c0617cc32d915122ae06248a380070c860f84212826b00d2105483284d9229610d49a6947711ce428448a804302422224201802889b30f84212826b00d23c1c02384010a62166c2c1846902fa504c014446381be00a220ac42504d6001c32181cf07c201a4783805d04ea07e4422883b10f2244c4778857269a452c0238531080202442cd80f90b0644fc240847f0e06509c15543ed886a51da132c26b0242109402180070c2e0f5c1f6425f84be0d74132426b89b2109420a915104d601ac868806308c6453226cc425082a4544135806b000a118e3318449261510560b890d084d7434489d826b2885100e2128043000e185c1eb801f012e40c401c83ed87da4fac25d940522b10cae03692ec84d710940308005000e190c0e5915b05fe44fc9e8884510f223bc212948d000e19ac381826b22ad0bee33180db084909fe01e93e884d71124122c06d03f7196c98541cb88920f8428d832a806b1a243614005806a4544a228425000a001c89f81cb21a201a48a68641006a4544217937d22ae010c090948712262394a32866f0ce24ff49a693e122ba184437c9155229645643c8868907be139c362813f1faa09fa0e5c007229a00d48a8842f000a05ac0bb869b270642848a386150c2e456ca389158806b1094003914d039610ac8a5804707be109ca4686411e0e44fc0fd90a1292200d4335870d0e1245748aa8631270e100c20084d908fe160c28c85d50ab500d689f81fb2142072c2138425000e4534215914b008e524403480910c820014a4686d7021e40c401a80cf01f24f9c8ac83df039e0f647828f0311ce239448a891311c2205c41d888f12121dd40fc826704d609bc8ab87a3082a1cdc28f915b0e4a0bec9f7875b0d06118c3d085b709461bdc45585f31202100443a846f048a02b23d1c42709ea1cdea1785588daf001c89f81cf28f50fa6318881283f70014003913f084a45340e5842b2296011c1ef8427291a073c320866709c2100c1ff85fb0be617d4318915529061c24868866b11ca244c41d93e503f2456c133826f28fa455c39086f0839744fc21286d721a2001c8a6864107b25234002831511ca244c447841309ea073c41d81f904da41941f490a100d2521c00f826701e2043c07c81fb05e205740d288e9121620b4a4585cb03960f0c8ae85d703391b5e1f494408d37073c32083d9062a2394489883b111e51540fd4411875e24621f4d13f291a00140e78007229a19041ec8425062a2394489883b111e1dd40fc841305e209b427a814720ca43440339322800b001c8a684252276074c0358005084e10bc21591512296085c8a3943905fb1094023809107be138420183ff0c625204a284005a276524ca479147000a50d213fc385273e096a002d147227e428417e842500d6001c8a6864107b20c544728913111e104c27a8005290a456a002c007229a19041ec82fd062a2394489888f0822104c27a88eb11f221bc48488e7122a240c44488e1084a010c0358f0727be434409093b702be0ec4178831d07d2457438683bf06720b0c09f84e109c6)))) (q (q (ReplayFast.packedGroup 6 0x67aa6bc6e7076e0a2c038828ea9630e2ca5854d5a4fe1ea2095c4b1025552de3f294b6a9a71f942f054d18da21ea2a67c5b901ae069aa66c3ad06fe1f741e854cb83c20b9aa64c37f2919531e256852aa98b02fc96754c3817e066aa60c461094552fe3388492a97b01c401454bb8da62492a5cc06701ed52de35d92dea967248443085d2a95706ec1c594b3295552d60618260a96737dca58c59928c552be170874aa95b01dc97d4925924a1ea2a55c1b716b552a6751816d1df1529e4098478904f209c251548f8ef61d5c159948ea94b0e0ca46547d876a51f2280c0d70b721dec36d84a3114e22bc403879f105624b40d385010f55528e948849ea94316dca4fc4612929527634b8478a9371b6c3d454998eae399aa4bc5fd0d014b1696282d0a92b1ea494884a2a92704f40cf5491907624baa47d3c10f5552361d483d0a9170ea414744d389a6160aa43c5991bcd52163ab87a6a90715dc27454818566092aa3ac5bd28e951f607385c8a8f71f8ca3bc3ad25cd51d62a585dc90ab215445748c3918624baa38c65f01b5519e41d8920a8cb11b42c15463817e0682a2cc25b28af08e4361545589da13a4a28c05111f149de1d3833b24ed435e0ff82889fb3166496a4fc58b3206827e0c0772619231e4638fc500ca018c7e04fc5918e3f640308fc4918f015c02c805b21ad112e22588c6a63304840249318a89700fc9cb92d327d5512637885f50d014a260379288a88f193c0fc544582460b02a21d3e906d94b3603892cc8d0f01bc3438162a88316fc26c543b80e607eaa1cc04b023540c626290309fab13d41788fd4a86f128c40387b6a86b092c42e82d0a857190c337542787020f2a423c24b108e094aa0ac5ff28914f6631c93d8a827210c21393dd01014c0e3129302a80b17140d9472b8e560b029fec04d07fd4fde30c9386a7eb18e40298404a7e3026c36c53ef847e0db29f4c691047d4f8630285f50e994f7e09082dd027d4f66029943c8a2f145c2888582a7af138434d44e780a2139a9e8c64927e14f3e1968342a72f0b249cb53c780ee4c4a9d3c62526c14e5e31181de8cd319a49b0538d80ce4e260878090a70f00dc123935ca70701841799468a6ff147448c537d916a1eea446c03f085622340ef5353a7025052193c2b5075e0c9a9a6c56f0a594d2e1d49278a68f4c5c473866c911b4c5c4738314900315dc2ed44bf807e189425f82c7111a20040ef534380ca193c9f844bf897e51b29a0c427266d4cfe02e826d0c860be299cc0410121249e3288926a66f18949ae92d328d94cae0369446a633138c09f5303807e51b40ef84bb29294ba64338302892f1fdc3f683c70f7d12462488573092d23763d688dca0b71bcc96d8775003e416a96dc64f00ca1bcc9fa81f8a59b0a14965c65d25fd118e0908463276d21c626e8870a57b018ca3352b186da4a8e12a868d22b14a5e0909326a4f708f4307515d8bfa1b0a8adc69122b3026411f4669a59619a28abc3ad07a145561d583d091c71964471515187660db28a6c597083d452e1ae81a0a28f01a49db513f861a057a89dc65b25d943461dc90a18b8e06ca832c6170cdd416e178815e826f04dc09550318c4251b27ead469262a104a783c35906593c160238f038c560ce2780c5790bbd379e1c0819e9b230eac0d64d1d856e04aa493c7150d0119ce2ca848f0ce315e42ed45e58ce61794338491b8b8206ba273c4e7252d2466036930c918f01b446349158b8e06d2489c469014524467808582921b026c24086d892170174a3149098c8607e2481c6170cd9037602e826d03f24f6406e48cba62a1dd2398c8cb0e61240630a867291f318c419c48ef815e00a2471d2bd0ed9238695d935291bb4af4a1048db8fd60f4a468cd91038e0cdc6f38d1d119f16641c381a0919b16640ce48cb912a52240fc48c98cc61002463c655080122e633093a681b3017406c48ad8ef24d0a455c64326fd228e30993d69143190ca3a489d86f6416a44cc1d32605224e1bd927a911f1bfca1d488980ca4e0a442c065286d21b60e6886c90f31de49a048758efa4d2a3cec79d08f921ce3f092da90df168c958478f8ef21e3a0edc1cd03b5077e0e681de87df0f5c1f741a7831e069a0fec1cf03f907d60e781f488270f6420941f9839e07e20fbc1cf03ed21961da92a28f571dec3d547a78ef61e9a3d2c77b0f491e2e3bc878a8f1b1de43c647a98ef61ea213fc43504fd0256442809490572214415486191ba236a42dc8dd1171211646e88ac90772374451483191a2224a416c9011141205e4808898902b2444430479f92361e7a1abc91b06ad204e48d889c8f47249c3d147fb924e21923dec8f9121917c647185f08adb233c2b647bb919615b23dbc8cd0ad91e8e463856c8f3f23242b6435790e60d5a04ac81501291e6e30286c48f33152c9e7477580ca1dd22f4c4310bd10bbe1f082ee8f2f074c9e3474183a220c2257c781095d077630f81dc8e6f0f949c4473180ca4e5a36cc3e3266d1b5e3be93388d370f7c3fd469587524ad2341c77f267d179e1ef932a8a071e04398423f83aa08fa272c77f0f6d13663bf87ba89731dfc3de446d87c611b20f8c1d103e10ffe1ef83fe880b0f7c20244258f061a52211c77d0f3510863be8798883f1df43cb440187c2108a160c1d705810ff61f284b886e3) (q (ReplayFast.packedGroup 6 0x55faafac0e52ab555b62db956ca9970e14a655337807e4cda89fc127227d504602e9410812b064404a550d8b7657d2a42c39f29094e9e01f93a6a88f0194a2355018b1e5402818c3832a1900f601e9030a8c70e2ca3154938b3e524aa70c59729c14f2e1f093ca8e570eac2e446dd893a1bfc32382710d0a1b72242c63309090b5e16b872a9bc30e0c6f055598b4a5562782c4511e09232603c88c88e83014c3a055ff876e1bac10192c2a9db16b4a7655fd8342561c06655fb833e068404b92f6abf308140338228abef04ec0d155f5874a1e9aaf9c1ff278952162d99484aacf0bf42d19566abe3080c37292c2abdf1f8434155ed8fee099275aceb50b0557ae1b1835904b94aa695483ccabd31f9c97255e78b821fac2ef55e58a6e4a7286bc3af21ad578e2e383b909b157860d98b5cabbf0d9c1ad81e104b952f6145828f012e52f2aeec5a30341576e1db86e70f71245627f879e8f6f0ee448a44858096095c0f8447f88fe12142c143078c82185c18a803311ce239496e935f28da14ecad24305860e0d3c18247978f2e06c21a6c34d06961edaab8c5b1095655c4284472b82461caa484c05912114c0e96e9317260557660349322abaf05140a38bc2abab1a2432d86ec87d718bc1f555d3859a077aae8c00d26154dee9bd81f8ab9f01bc07b55cd893a338aae4c6252b911cc60328730ab9300fcae455cb807e18949ae55c9a6c24b4c9ae47318c9e1cc2ae3c12f03bd571630b9360ab87196437855c184ce1bcc0fc55bf8dea4d72adec00d01ed56ee309866cab732e343e68b52ab57190cad555b7a7ee56d6acb82aa903709bc40d93d0ab67039437855b18e062972ad7c49d13cd1c8e344872296a3096c3644b1b963655fc584829716a155fe149829b16252c6e5818b1b16454bce97986c496370a8458d54978c4e525c3635375809e55fa2f4c05b26ea17a2ad6c6510dd956aeac693f6ab53181436555a780ca22aa3aac7130cb21d52ad2c05b08254e2e344938aab4718fc33755a183da096aacfc2f10ee956762fe86caab37353c3e38d50ab331bec33548f591ea222c9b05597a62e2162acac05927a14c6e137931aab27023cac8c67f08b1563e0478228a68f4d1c436558da62e239c33548758b3a0e2443a46ad8d5a1ad4307558b8f061a3c2c155898b3e027c04b858306be0682ac3d2cf00925502ac2c14d02a600a2ac1c52f0a6612b42ae5581895a1534275557f85c60a42abec3df07c61232abdc5892a2955e635986ab0c1d1d0e39f87430c1d55b611880d52ad905561d885c502aa06c2abbc5a90b5a3722abac5ff0be61d32ab9c45d08ae19549765571894255be40388c0aadb0a54ab5c3a30db64a4aab4c3b102a206b2ab3c63509ce50f4ab2c0c70345558e902900f085a4882ab0c5ff0c02180c3a693ad00512f5e2f985fd0d961c6a5aecbd703722d72aafc4e1091d5576345846caab7020c08c5559871e108a5aecb5d1b29549e1d29526aa371694a8d55418b4a5502aaac37305265552aabc6050e9d0a4631b81f0851b0a441b1828c90f31624a598878aaab08c412955538d721232aa8c1ff0651553e3ef95478dce551aaa6c74b2395001e003828aaa9718b40f8554985421a8ca875547876e12e2aa2c0c1259d550e2cb85bf0fb6177aaa0c38f033d54fe060819c9bc3165c6f0553d87520a2aa9dc0a5033522761188295113954e61c192deaa6f0e0c3f483d0aa5716ec1d287572a55541e11880d704f12476a83891caa6b0e942dd87a8aa6716fc2ee550d875a1f741e754ab8b861a0aa47c0d710ab09e442a84a296bb2f5ca55948f070206dc0dd8df716b6314c2cc8fd910b651ec0cf8b5d1bbe37fca868dfd06f616443e1878d122e49fca7c8dea9bc31fa496f4b5d8b320e0435086a316ba1fa46f055318b221e32423c231108d090e12182cea9770a5ca5d552f8e5e5112a96c37d079d54ae0a487ab2a4f4a040d3548fa9562f5ca9383810b32067ca47950d8fd25434211548fa91e37e2a94c7e328b5523e1c08599033e1faca4683d10bc251742ef8391074e169c2de8559027a37fc629818f1bfa333c6b08deb1be234841bd82310db6523aa93c1bb1bed549615993c096bb1a5c35086a325be2d740608de0aa471654a2e54758b2651d22b3c4790ace174aa90c1ff0515547e1ae835906b607fc14587ad064954763f383d290c718dc319837090b7030496b456b814a5472265c2d110ba218c125885b0ad6132aa8ec231052e094aa8dc38f25bd54462c8887890970dcca88887d078a0d441a7881584a60b4440a884aaa23212442f9510aa331cd4a6e5517825a1322a8ac46108f1543e3e5950eaa2716f42ef551184a60d54168550f8732249636885b7124954362ef85e10b7a542e2718558aa1316fc3df5507916a132aa82c20b27891abe35b86af0c1d540e1cc87a6a9a316dca68550186f21cd43c554aba9562f5aa7fc8c30a15529e492870f0ace529c47e54fd867e0f2aa5bc38d296d53ee2ca85daa9eb02eca7a54f98b720e94a6854f78da61ea2a7ac0b1005153ce2bc8492a9e318c4a1e54ef840a0c8a401c3c510061e32a76c6d1124953ae2be8492a9d3519c23953bda77a1e9aa73c0c3023553962308472a9c71f7c2f054e18b7e1f6c2ee54df856653761bc92c50f1552de2cb94b6a9b718d419c54d98b32) (ReplayFast.packedGroup 6 0x224a13bd28f04ed5d5673a92f0aa5b0d04a9656518b8a5942afbc59f07160314afb47ab873e1eaaba9c0a5259d5d4613a916eae9f0dd43c652c58c464d723c7d2c50f1d5d362598582ae975be499c53658cbe4d92ba4c39d074a3612ba3c23106ee0d5ab3fc2b3066659faba2c6db29811e3e1bc878eae8717cc31996c6a7f317fc9fc5741801e007c09f573faa82561c09f42c5871e4552128c84906ae0b14128573da58e1a24b905647a57600d273ac38122a9387670e8e2119021a8c73a4e1d9c3a1a7cb234e1d9c3a31f2b9dc38d06d95ce60f2825ead3319ecb4c573784b61a2431986c2ae6b008400d80ecae67007c00c80f0ae631ef43ae430386660c0aa40c39b29010cc66e683311b015cbe15e8324ae5b07fcb95c3af258512de25b8502ae035c046c057298f020afc1b654dd8e6a163c09794dcae4f1b3c3d257258fda5322a7ec3a729f91eae2d987aaadcf0de4a984e7783a2074c1134e41adce2b1267cccf91cee33fa064c1e30192097a67cce4119f25c8e3688cde9c831b4c72057218be61bba9dfc147277d5c7e1d5971d86fe0f42198c3311a855c6e1c983991b095c6633f8720ae2f0ea4a7e5679876659e2b8ac3a7067e0f32b89c6550c1d39deb478e76ae231c9caba876eae1f0eacaf453e985024fa2b86c33f07a55c2e145835d079549f60ff83ab24f94efe1cf8757277e5212979c7e12cd50c7631792f284f70c74144427784f60d4413b57098c5a097ab83c39f29a15c163148748879f0e24b5b83ceae07360473d97018eae398ab7fc3a92bd1586e1cc94d08dd31ba4b0d568badf25a2c06656fd8cfe08b20a8c1510f6d5bee1b98252adf3005c00680cca3ef1dc48fb56f787121d142ce8370adeb109c9d35653aca63732b79c37d273138763528e1cade3105c22d56ef847602dc4894bf1828e050c5f856ed8c0a17f43b9550582a25412b75c62f0d895ba603a828cadcf28f43e38ac8adcb0a041b656e383aa074c145513d8b861efa81cd195227a093c81c56e184060a323d5c7570f55505e3c19416a78b09f49e256df8bfa1b12b6ec151029600a2b1ac7812c690bae024804b05d55886b108dccadb70df42f556d9801a03c2b5bd6b72ab14fa604e93e8adaf5b5c73c40fb9fba41bc07d903aace31694a8d96710d120992ab2c5a3070e5592b6bce7b2dab1f1c6e656d3896a160ab68c3872cdf04e4b375641ac160e1c2d1886f0d9a5904b0356cf8b661d5ca42853b0956051ca7f56cd85ca18dc17456cb87620c92a77c3b129dd583e15a960ead9324bc3d556c7844e08b403592fead8b168435c8370ad8701bc0ac56bbad76373213cc3a30da609e2b60c3ab03655afe1cd83a31b095af631786290e31597e05a965f00515aeeb3b8e7aad73171c94f56978ca25a5ab5bc2e12a81529e14e83a30da6529ab5ac5a52a820b841b856b38cea1c6aa4ac5b729295ac6033806b051159c63be95e304ca171c32c9670ad5f180430386ecad5b0eac1e756ab844e1c5c1e956a98fda0f4ab53c42b20095a9615a8322ad4706c403781b2ad430e1409c80c503355a7e48b969da4fe5212b4dc74705cd5a6633b860ead2f194c3df569586ce096ab49c6530edd4cce0339332a0c70514831569187fa160a720c6db1c815a3e36a8e46ad1b01a40af568b8022057ab44c3ab24f14b2e03592caad0f010c1755685a50254d2a77c15129dd58661db9618ad0716cca7b5681818a096a94ec53b253959fe0a18302acfb37dc2a28e56ac3b167cb0e4305828e1d5c1825621ac4239e29c8d3910e75593e2e383b92c9d59ee1b382ecacf31dac3df56778f9639cab3ac1e104bd586637586e92c3159ce35e825eace34a7c1ea566f83ce0b9236bc6b90dad526e2db949aacdb075cb22566b8dce0992b34c47123a153ce2b794f2accf1e0c11c836ca1430ee406790a0accb10cc8ef566380964e8ab30c2b710155936075964cac2f147c2ab5467aa22519cb0b556582725592b2fc22700d608b2b2ec1b3012e58b2b2dce630a76395ab2cc09d2c59595e3a382e8acab04cc09c8028aca70cd46c056278b36589ab0bc5910d4a585ab28d5850361593e44c8071214150b62f9942ca4f70d9c1ae927aac9b03a4014564b83624a840af56499af205145df4abd8572140a55dcabb157a183ab23c6a118b9591615b8028ac330e1440592af0572183a3b4c7692c31590e10080eb0519524e2d18387292621bc0cf88650d9a59060998028ac7f0cac006804725da116ab1ec04d08b958ee0cf963b034149ee957927b06d958de1ca9636ac77012406656398342067c02493a2ac6f0e4c655563585720db2b19c3df07c21152b18c5f70be61dcab17c075113158b60d881b300de03c2b15c04d080958a600f815e865711741958454ac4f0fc42465625813a08fab11d5e32b860992169c2d306d958863e88e72ac3f171c1dc87beac3b04f40d1561b8dd6183ab0cc7650c1d57ee2cf95faac2f029ca8a56158dce584e33f871aac231b3c132560f87620db2b06c84d2aa9582e1c39492aa631a7ca98560983d208b2b03c387033d581611a825cac071b84372860ea9770e8ca5d54ed8f9253b2954c3a925510c1e2158306ab77190cadd45e9886217a2446c62511191b3600786ccaacf18d4ab354f7874653daaf2c5a92bc9580630a95a2aba7188cae9557f8532))) (q (ReplayFast.packedGroup 6 0x606e3c1877f1d7a09c4c078f22a8d707dc78d4fa78426087498786f31f4e07dca354fa784263ccc3c1877f04ce3e9c793826f1f52603e32d86f69f4f084c10e8fa728d73c549bf81891e393e9e109821d261e3ccc137826706d20d941928069281e51ac04783e10f061e043bf81d101e258a427a84170ebe183c37b87250c6e3e9aa35c213043a0da41b283251ac14dfe224937ea61f3ccc1108213043a23944188f82a0cb1e043bf876c9e4317cc3b64edb8cb21bda481c7830f0207441ef86390c1d24061108f829147099c37b48a19e3e0bd41b583650cb60a2c7ce826f1942105c2248ca91f2213f40c18ef52bb23b6a421c3e11e3e3d243c1836b0b021e042bd83650aea0da40e88639088a4d943078fa1064a196c17a828b1f3a09bc65048318f061e040e8883107c2210c31c860f0cb6606a421c3e10f061e040e888430c1e18ec32d9065261e3d92421c6330c6e210c3218f211e4a1c244804843914651ac7d24831b0366074c10981f04ce3d14c078f6f288e210c418939309ea3d6c032877f0c2e240c45086f911c63e32c10c6410c863c62c0fc77f0bcb179437c80f4b01f3c64c078f16b03b1e0c3c081d107be18e4307863b0cb23c6cc0e8f451f1a507c7b7581da8d63e049f38f8ab0374c3c7c4473184de1cc2c0cc6170c2a3da237ac64f28221bd4ae557f187065fc29bdc06526f5605e124935cb02b041499f5813802e11b2819c2492065604612495cb2b2f565c15752878c6a4a1a3cbc3170f2d2d8ec088b870d4a2d8ac08c6a30d422d9ac07c61708560c52b64c6510cba08a29bdc64326f520a636d88292d9109ee1b3827aa5670ed40d892b3036558663bf9618b01b06c45ae580b8b820eac0d85801b00248aa9bcc06504de4f449bc82a8b00348fc2039800b0130304248580780ca206a9f6c067012100b601693ecb00b016404053938c9e4e4a47ac471007223d44475803a3ae10a48e85801a41e10a491552d3807e4b4abffc2c924155ff6a3e86f0aff70e04bb157f998de1a9470657f7800a496c16491e8afeb030c12f52d3a5a60fbabf9c383084159461d59650afe31fa421157ef8b32068a943c5930a964a1abf6c2b3277d5fae1e983ad0fd95fa647f88d8afcf0a841e257e587061f9c36b57e38caa10729e0c77b04624f04a7b491daa021cd448e5775874a069a93ec33f24f95b563e296d4acef1f34b3b56ad873a5dd2ae9c3812d59526e1d1949a896f00ecae942bf857e12dabf0c031000955862f99560a0b701bc82d54bdadc652f2280c3a50a01118e037846285db0e1cb2a966d05d95f7e1cf8c9ea3b314748ec51bb87320e541c98cb0a31706ec4bf50918a7a31da835d16920d642441379070a2d3462c8dd91688f170dec3c557c38c6a1012bc1d0170202423207fc0fb020603fc7d751d980ee10027f4c04d06710b6624482d89fcf3f9c2158fe8a3a7474c21691d8a0375e0c8414ffda3f63ff4be1901aafbb17cc20057db8afa15cc27657d987120dc2bebc36106b20b9abeac01f00220332be2c1d12f895f4e0e281c712995f462d28370af9f02741b6561d870e587209bc4b1026d5f3621c9202af970f9430586010ede14a2be4d655033d5ece13797b2af8f0f94305860124231dbc29951fba3f64844216922caf8b075412e57c38856401a8fdc433087247eabe0c5890b0e366abdfd3d909210bae17593a2af7b150c5a5578faf1e46babddc249048e413abdcc5a5259e025cafe57b78b5a21e2bdac6172b4d5ece32482f8af6318aca1e57af87125ad2b62c2e12d895eb61a087f09b7b162c2c38dbca77b1d5c6e24309a77a0c22bd5c3890e860dc2b48c387027201340cd42b7856e5a42ad4c5f72b515a461b482b92d215ea61c3966d05d20b9c0e89654af4f168c24657a58fe24cc42d28582af2b0744bca57a3af4225244ee829513615e86bd0893f052624e2bd0c29f053226b2bcfc0bd005104de15b8136af3b17ec30486caab3b17ccace44db801e003407644d389b6134abcdc6310e355e66b0f83b905f606c2bcbc3590f7d59a6b3491e08a83297c2a08aa6af2b074c1125793a43e48d4219900cac5718c417e42d98c6258aa169c2d905a545463bf82b522a15df6bbe8dc4af23150c2a38deeaf1f40ec238919caf1b01bc03896a4af170dcc1ba89ceaf13162c2c48da4af0f0e1cb22d2af2c8a0db2bc2c06d02315e0e081900ca31709c4136918aa37709d48dd57818bfe17cc3a3514183a2075c8a0569b8a862fbaaeec0c12bb9450630685fb2d3540f681e824f228158d61c386052c4a58d2bbfc5431b7525d64c489752a222692bbec5371b755b3696481bb038e2bd2b2bd6cd2cad5dee29e85431ca55de629e8dc4ac53005cb1457778b3e518abbac5b50292069abb9c60b0bf21d32bb8c399072e2ffabb7c59d0e7a108abb6d4f7257254c2bb5d2b90f195926159974697e32fc4b2457698c4e4b1abb3c3ad2a595d9631b874889df0ce427757638b3e0682bb0c33f06820b02bafc06f02b55d7631981f0863f0c7c1b6575baeae5b0aa21c01f0576510ab40c1e32d0159c61dc877f071e4abcb38575586360d0a18fc31f2ea94d5e9ab8faf02163f72b6cc00f2db15d66007800d01dd5d5e00f801901d95d56093872f05815d162db80d52e89527ebaa93c2a52b4a54a42528f8b6e1b44a4f48939092) (q (ReplayFast.packedGroup 6 0x183c77b8ea51df6240478cc51f0ed93bee32780650f021dfc3b68fd50edd3bde7438ef586ca0da43a982f5064a289275ec7830f020f84b894ead8caa08aa669ccd31e82240c3bf8d8d1e9219dc32986511e5a3d4c7a68a5b1eaa1c14a064cd380be08ac02f8e8b1d5a3d0c2168f1506d60d943bf81d10c5a3cb475e86770cf219441458f4d04de1cc4666ccd30da2333275ecf2d1e2a1e0c1b5878106ca1dfc3078ef505163d341378ebd0e613bd67608ec78cfe298a760c77f2d5d3af64fc89e10da219fc5684ead8f061e040e883e11b1a3d2431697129b1b017c333822a917f163445f48898c26566213fc36906ca0c8c02f836b0af615fc11588a3111219dc3288655051614cc13f8f531e4e3cfc77d8fa905e618da13fc36506d20c8c13f8d8d1d4f0dac1b2828b1e623c644188f789b1b0dac1b2828b0efe36347728f2305ee14146578d7f0da635ea6c6c2f51b1a3bdc657826f1dd5363617a85051af909fe1b5836505160da41918f2d1e2a3bb47a18f4d05fe141413f490785ea241a5a6cf6d085a3a9a483c77d0efe356c6c587c71b1922260e8836906ca0c8c02f822b0c5a228c3c187811206183c11583e106d20d941918889120e285c5a68e9d9d4a3df42168f6a969b289417a82ff1dd9285e7438f19085a3c5a444c3e106d20d94191835f084e19fc4448a5b079a2d347948f131dca3c9c1df82f7142d2d367c68b4985ea289252dc35f06ca1df43bf8a2b87961fba444cf151dda3d0c4448f52920f15ec2bf83e10a660da41b283230efe286452d8a6b0eae3d4c79382f31df524064808e9d1ee610b47b0490192023a3c2188f58920310a421b8e9291471e043bf96928c2b18547c048a189c61d1a30ac4351eb509fe1378ca880bf017c10e8ef302de3d1202fc05f084e185413f88438a3a3f0213fc05f084e185417d806912020874109884311461be413f8f1d0c8607ec450427f86d20d94192835f086a3dac78b8f411e5e0bd413f48a3884e241c21a81fb1145241e1b48365064a109c78e8f351e8e3e6417a8d870e0609147ca48a386d60d941458369064a3dac78b8f411e5e3d9417a870304de32b2450cf1d1e6a3d1c7cc8f951ec20bd4137861727c607da421c2130c2a240c32d805f084e087417d836b06ca0a2c1b483251f1a3ccc78d8f451f1220c617a863784de32ba30ac90100be08741098637084e185441c93d90a3e1384418461586ca0da430a83252bb218dc41888399ede10ac7ad4831b042109c9ec93e709763e341548f451f4e3c6c76b8f8b05ea1c94a3482cb120d185630a86379ede10bc7c04615b042109c022877f26b203e430a8f431e623c6483286591ef21c0c137877105e207dc9a9883e8c2b109c3c0877f08561db4022935901f20d7c1b485f30cb215647998fa71e363e247ad870327ce138440d82e9048207c2154c6151f1509fe1e583bd1ab5017e10e821304420d941b4930f0de6017c7a48f1f1e6e09fc77a82a91eea18dc0e584491f420c9445091d88553017c110930f0de608747a482131e3e3cdc13f8ef526be1dfc03294470eea4e4c9e8826705e20aa427a93fb1f3918de1108213043a017c79b884307c24c3c3798f491e3e09fc77a878306d616042bd83650aea07449bf828b1f3a192413781f70c6e0bd49b28fa08c6f3e747b18f911e6e15d42bf86330c6e3e6c7cf84e9097a1bfc38d8cea84ff1e0c3bf806127060bcc9e8863b03ea228c7ce405fa61e1bcc10e87830efe3ccc02f827f0c863bcc030938327ca07e49e88f4d1ea6099c76d440d836203ca02fc05f0c8609fa02fd30f1e661bcc3c0877f00be09fca3482f10552103432f85270eed10369af86f327a251a417881f904ce1dfc3b887830efe13d4209840c85530bc498786f327a24d7c10e835f0aea0aa47a6937f1e864e4c27a95d9033d0aa698786f327a24d7c4998fa926fe3df49c984f52bb205ec770427f84263c6a02fcec1265e3b040008213043a4c3c799883111ce4b7437987830efe017c032827f055209bc206cedb1ef10aa6032981b03ee0bc40c4817b1ee63b5428f95d884ff0dac3c083650efe099c14581f70cb20bc448187771eb2147c30b946d1ee612ec13f93eb1daa20e47bd405f84260874c0d8ec100023ccc41888e92702239c96e80450f060dac1b2877f03a23c6402f8ebd081a099c145865912063c5cae2846f077a100c15682a9021609049ed8eac881b3b1c78c805f1d7a606c034835f06ca0f2c1de840d16ba28ac04880df2db9103602f8ebd011e03cc1de81550af60d94b2e8ead02162d342068b489d8f3c6402f8ebd30360d7c1b283cb077a607a760c213043a4c3c79986f3008a074476392b31d823c6402f8ebc9d83242c0328ec0a567606cc0e8267256601940fb82f51ef94acec0e981b06d20d94192806906be15ec1e583bd02f63b3497d8a4725656076c0d836906ca0c941af83cb077a6074c0fc069031205ec78e8ecd2bb24becc0f8a2b0122037cac2581f8af60d942ba808f0a9a597426b581d80ca3df417a8d5ab0373d0c0328f149f4f3c6c0328f6e9d8f084c10e8ec71f4e3c6a9bfc365043a4dfc1f082210f061e041af857b0aea1dfc0e8865b0dda183c3198721079651ae2ed93309f4f3d1417a8f8c9d8f0d94109930f1e661bcc3c1836b0efe3e9c144946b3036242c137980f1d8d) (ReplayFast.packedGroup 6 0x181c2fc8f7927bf49cc36253938da21b549bf90a913f14e0e7b58f74a6ff25c452983e307ca06f42c185c1135526664cc80d113dd4de64d580d113f14dbe3e18ae6a6cb29bc0698988a6a74c5453d86a5138d4c5634f86a113754c3e34f8a9d15d6269423086d1074a034ca4a4f759e4e3dd2188c31123454b6e7938a62a567151c561528d933e06fc4b34fdf875650127d3c3a926dd3c9e7d383e11e4e3f7c214843524413c9e7d38f2704460f7c1f08189300547f62cc85dca1cf187cc0b4fdf87c20f7c8fc842f24093e9e1ef920307be3f7c7d384270c0217e43408fdf21ce48dc79383df1f4e086c8be864f00ca0884002803f0c4a088c8ee91ab07c2005430580230df21c5c388980124720efc13793d126f20be441e8241048e03e498b904b272e077c066923b05861ae4b8250e79fbe3c9c1ef8fa7043645f432780650446477411080052356109c00e8023049247ec873882f1066420c379938103f2099c1de8f6b0df2500415751fb8492572a873c2490de941961de82a6a0af17042c1501b893a2a4a4c8ca3b037226427ffc64927053f7e1f0921e9fab0dfc2f54fa9848e415a7d3d203085648d27d0d73110813e6e8fd8431087610dc8fe4f998b86160a7c8c429085e3ffa793cf27201a0f841ef9203085a487a7bfc3b503653d5600e80231eaa03ba7bcc5952af93dd6b198a629ed718042fc86809e4f3c9c1f083df1ed53db621c96a69ed73fec7b2c42920093c9e21b8f2683c30e140f0967b25493d8e1da81b09eab00741ef808f2ae53d361f083df2b251ebe300860b0f5e1db27a4c5d70baa4a7a79fc3b90fc254b279bc5ab15313ca63bf85bf253d3c9e1f083df086247e278fc0412c79206e381881a862346f428290e686170c441854f178d121a3414746a98be617f436345eda82217b43544f13877a6052336c6190cd93bee1c0948c9def17042ee4101a03641c40808fde9deb0dec350858b0f193b6e1c095fa9daf188c16483bd2b2e076a766c4eb29b613b2763c5930bb53b061e983cb07061fb275fc6892e421b0a753c03f28d93a7e2cb97f09d3b4af47764dfb9ef23ea427c8f949bd33cc479f84f91e6936362bd857528d5334e02c8830969b01bc9d24b498d3e1a8462f4afb8f0619443bf86ec8cbb1e0c1b583650efe1bb407a865d0511285e32e86f6920713e4793449989321e8a18cc7810efe198418c876e91db15ec1b2980c91d3207c0c648ab92d61a7c4a847318e621b5436d8dfa8e6337b43698de88d0f3a642168f5a8cd705e476b46399d3210c47c045f1ad9a4b245a781b915f5179674c84331edd110e41c8f8283fb073c39282ff0be252240fe405f84e23062016c05f1d32061401682111e890c863c0877f0cc20c843bb43cd809e4f7a13fc7810efe09fa016c02d1e350b7e242811a85531e0c3bf86f6805b00b402f8e9884ff197c28d876c805b09fc398802d0de6239416f84330bca1cc4154831485bf00b437988e50e62190c13f85e505be240c1548f331ede196c01e8f8885bf09fc2f2802d0de62394398981905be10e47ad42df8c8619b437c80590efe3ccc7b788ab142e3e24aea8f84807b1c0c335402d80b21cc4016842708663ccc48593d1005f3e247b7943b1d8500b613f87810efa2d2413f873105be00f422188ed27ba0f3402c827f0e620b7c01e88ed27ba00b4472935f27a2242c321946905e224241338f651d7e3ac404b863927ca3bbc03786871eb24e4c96d84f501f24c8c040802f1da51a1e3c1877f301d18e67b287830efe3b6c7b54443b03250aa01ec6431e5e185c2f28f3d0cde185c47392dd088600f425d8ecf009e0b7409f812102da3baa2f2c7810efa2d2216fcf3300b24f447c4873112062424133805904fe1e043be86590bca00b47c68687142e580416f8639090a5d9475d46398f021df4bb28fa485bf18e43c1877d05be07847d28ebb09121b2a343c73104fe190c02c94691216240c32c8b4d1212099c7c693e505e21dfc47288e926be4e049c984f50eae03d434381e10682322c1498dda8d0f09fc3a082411de63b0c02f857b06ca1a1c66980f92cba4d5a669c6f9055e0eec1a145e58efe4f7447685e4969b240c32d8f6e96930b7cbb24a178e1256ea1e6c033079920c637f881a8e6309fc10f8f82879b0434c02427f84fe017c115427f9062334c02f835f06ca0da413f86770ca619e432883250e62296c1e68d61066a3652483d28d1b291cc61b48365064a07443168ebd0e624f644838ea71ef9241e1b48365064a0d7c2188a5b079a3e3c50b826909be0ba45a689071e263b345a48f24969b3cfc7708fad16930efc1658d18942f3e644838f1c8e630da41b2832506be285c74e8a5b079a241c5a68f7e84ff07443168ebd1062334c13f805f0f061e04481860f0e623dba480c5bb2a4d1cc6480842d1b1a1cc41b48365064a2d24763877f15ce1df45708ad10f86296c794473186d60d943bf8f3f1e4e298c33f8ec105163ea4137873113f21b444f74d8d920210b43c0877f0eda1dbc27a851f05e236340c58f1c9b1b232c9c949018f021dfc78b864f1b1a3dac3b6876f09ea147c17889010eea4c54ad24d8d9dea3c5a418cd8d19a609fc02f81d11d3e18b441889031ded20c67438e8906d60d941b486530ca20c94752828b10623a8277bcebd1d263a1c3c187810efe))))) (q (q (q (ReplayFast.packedGroup 6 0x25e61d881b0864f19a4561859914de13dc0e486070c0217e4013801d0c163d549b7838f0fca16f40cf84230dee056c3b682db09c65dcc1938a470c02182c3b68991037226aca068978922b24547d88a52922b1f1c52347b18cd22b0c303860128fa1bda334c7b12fa60724a6d86070c021bdc0e4891507561ec43348027002a008c1c08e75284e1c4c55c80cd2c7650a42b785750b3e06cc09f828105a92ae61d580270c16577c11a976106d9245694687b183922454a6d87b1039224544c189a5a9b6269248ac6692e2629ac55c946b149a0ed47ba96b912292ae60e494db0c0e180437b81c90cd25c4cb1e85ad29b61b3c1d48efb0e2a1c4cb0b8ab901ce49f255cca6b07c20f7c55c85d32d4e5aba93ec38127320ea4013801d035a3f7c0af831b24f95c4e0e48983261d2456b1e85ad0cd2174c48a96e58b8a2932b5cc5c514015abe2e98b5d0a6a3c9ab53c53508a9228645082e4ac7b0724a6d8ae6abab477c8e8842b23ad55f61f083df235a467421591a0947716ac55049158ef61b3c46988d524fe22943d487a506a60e645188a3b146e118448a849ea8d70724a6d86070c021bda4d2ca470f9a2b9a334c9a50cd14d4e77d86f68cd311bc0e494db0df2181c30083e107c60f7cabe97a70e26483c91592492bfa190430b918b000a19a4019901904261bdc8c4826726f5462e30b803f0cd1455e0738f7e9eeb039c0d949a5934a072256bd76b2a6926967ba8989a9b61ec657387c515c10726b5781c90f6229bc5268ac2929b26942c585d311aa4a0c4c4897510f207044da47b1ad5e1ec44a68a6f28d51ec60e496af129a1ec456b85d72ba92b5e3bf929e95070e0c8ab49d3a6a62b5c4e986a315050726b578a6f129a07242ae8a6f0efe167c94f85c30ab50726b57877f075a07241c080270c16023ca13927902325d84b72918a83935abc1c083ad0efe58f41b696af0046181c0e4823f05024344537928d158558f6b5783ad004e182cbb09426a5b758f496d8ad683930724b57838b075a181c30086f10efe08d41b680270c165d8434a567b838a259ab0bc0bf0236097c10e9426a5b71f3c56841c9ad5e29bcaea8ac30716253430386012c2e1bc4b3d85c30aae072496d86070bf21b0cb49d55909c65502b3dc6070c025abc5378ac32baa585c37892db071617e49b786c303934ab405f81c8ac2f5abc53795d5129a51ae2e3946b0772167c0d896172bc558f63e78ae0915722ac5705633805a0972afec3e107be483c915842b24912bae30385f9071e5314aa086c70ff20dc20e4d4c903910d161a295309573234c46a927f250625d4a9a8ab915d5577e016836b06be0972aeac7b126de1fda96dc3e307be168c065848e929b181c30092db0dd907260e4894ca5b713dc56192db0376267a96dd2db077213dc56183e107be115c22a8223011e509cbe9499993322582ae2ca470faa2b42972c3ad0fba4b92addc17f2131566607390d0a317181c011836d283e08fa526c1c7231525364a681bf12fd262651881c1131126964d281c11499564e1f083df2b26558c215959788663feaac9c3e107be47e47b69220aafb0f8c1ef87112f4d554e41688d8aa7f204cabd41c98392070449b54db838e536aa93c4272a4d4fee1db93faaa4f157479354db8bd6291aa1ac6b92a3517ae1c085ea94d7162c2c48a8294330ecc2e381b12bc60c6c1e941a389c6068a500c53d1561260e3f395590e66546c35d97e50b4a0e3c2fc860b0046550477d95fd025a57a41e98e750bd60e441d3832f2d6e0b6c7938f4d137227845358a191402260c1bb82310ef60acc0c79434a7cb5774a6293e4a99702fc08b54a782820632a35c77f2d71474e1c686bb08413dd62d08f749fdf1aecafe4fe79fce474c7f7449587c60f7c35e8494a83f009c00a838b283d50ae1f183df0b460304247541f817e5ddc09f819aa81b009c00e82f1066a1d5c0a3815f21fd50163f394018d7654e29fdc6e7051d4fae1a083d2a7cb1b1ca8d53e3871e068a9c9c5a32a7d473ea98869f123e20b423b4fe79fce10cc21c91cea7071fd4a4f537f86f24a9ca80536f8efa169494f5365abbe532a99ac2b506760e9c19153159f1e4a7a987c1c7148d12562d180cb092942a699a85d2a0af03c48684fb195ce1f1c5704f7587c60f7caa944f78b320a1c4cf85e109ee1fac0dc8a4691571f4452344f789ee3dd430085f907c20f7c45586809eab165c3be83e307ca415a77bc1b7038625fa3d7cef716b913de303860109ee538437685970efa3dd42fc83e107c60f7c1f285e10fd21a0422b82230436160c14385bd0f5e2b447aa8a37131606f44aa4f55a9c23c9c1f08fb11eaa489491c9255283e460a7d8d1e31eab165c3be86d126fd13de53784f695133f840858fb094df166479448ab811e115a27bcad109ee22ac9b78aea915713dc3e18ae089ef4f8c27b8aeb153a1b4430386010dda17e43618a8324961a8c4e9928529624c3c4b544f7a706178430386010dda17e42cc92850bb615ec2d385bd0f5e3d549f186c309ee52c497c80a5151222ac537898b12aa1a7c2c881bd294e28dc85489e691574e4c92588ab0d3e4d948444a8995422a249c9869f249513de9429315249e2a6492586d113562ae427b891695732a24a8889d689ef063c3bc927f29f22a2455c859108c21e8c27b9236a7c7) (q (ReplayFast.packedGroup 6 0x23a61d984b88e3306e44c54033802a4c3c561401d802a1fdc3fa85c726dd005600a8033003a181c2fc80bf10b6507ca6286c32ce919a62e386828c1715bcb16430985660c2224ac5ad29ed0c9e83b9751238d009e1d492c2804702fc12d401d80660c9c56194db002a18041f0860b017e4b54a0f92770ade1dbc4b0801d2f9619a491e401d864e2b0ca6d8015283e49dc05f92d50ade2584a14812d2eee260c24a8a6b0e320dfc1f08027003a155cbe3811b004605040ac807b07560f2c19785d311d2235a4b0c3e10a6a2582341c7dd0d0526263e2951092d70ea4a134961af9628024a8c7ed1ce923d689f836c8f730e8c9e0471993124b6a323c3ad0f711156a598ef4802b0054019c3272cf62b0a00ac85b0029008e2d68a3a802b0f7c0118647240e0f849118455006600541119011085a298a00ac3df0046191c90383e124461154019801504364044216838107960eac5ae40158046191c1ef9207002a001431281c924960f84911918100ca1c648d7826f27a220f498b9387209e4f6c843828d2b5d1c6611280158392008c323924b07c2488c1ef920708aa00cc2fc801503e2087c10a8221235e0df48c0901104de10b49cc89e08c8f181c2fc86c713061b2a22ac6070bf211544cc86c688ab008c01981c907c20f7c911924b240e490421589992b6246ba011c8f508aa1a5c0e480230e12098a011c8f50066072434b89510e32191cac98455077617e41f0801507be008c53d89c72afa26ac126800503e2084cb7b935b154a0f9c90491f922ee411c032826f019a03e417c47198fce1c624a8c8f51332274a47ac69700660c9c56181c911ea1c743e087e712ee3c9c29a895091eb00cc7b54455806626640e4924307be481422a91ac8c8f26e452a86a314b911564e986970bf2005437f8a7b14ba271c1f38249154a0014b7b81f08067181c2fc83e1002a0f7c0118427133e1b1c019845908aa0014109808f019a191c4b58961240a413447a91ac92d7072482891b1049a26d24b0c613002a008c06683e10df629ec4e38961014e412481d95a7206d191e0e483e107be488c925920724824604bda91ae88ab181c2fc899f0d8e1154a8d84550066267c0e487dd0c8e25ac92189bb138e275c36889be937709248d6496b8c8e267c0e4896b135646c24dac1c907be482400a8023137611c404780cd20a126ae1248709138d25ae32383e107be00cc22c899f0df6271c1278249207646849ed901b20dd191e22a87dd0c0e17e44cf86c70392492c5688ae70da22a6222ac3df07c200cc22a8535133e0c9c56186470f8225465708a7f139a3cdc43c4033933e00cc1ef83e108ae088400286070bf21b1c0e480150046023c0668ad124de273449ec24f048e46ba019c6070bf2267c36383270066546c323c6070bf21b1c4d58ac2806700540118033019a114c29a86070bf2267c3638427064e2b0c0e483e107be1f044da89d32446492c903904f2022191c01c810712a224f44b5937713cf16ac43c49b5802a008c06692ce8b3b1a8ca5d403388a6181c2fc899f0d8e0c9c00e860b00460e0408c80332a824dbc2d2837115d60b6c2e2939901ed00ce4cf85f90b3a0e0407c84530c0e1b1c213832703920f841ef89d30fda488c9259207202246bc1d6803300b602041e5880d04321bcc9e891808b3b181c2fc899f0d8e0c9c561859d1357274c96d92508b3b181c2fc86c72fe654e42ce93eb2ee523d630e88f4933f19fc4cc430b84fa0c2a4ccc1c90c0e17e438f871b0fce1b2a4bfc7ed07a125de52a89b90d4a299a4b8c57b06ca57823c9c02d000a092479943278c0e17e427b83270fd61fa42eb85d50f261b147bc89d31f0a4a7a3c9c37f09ee0c9c2ea85d70fd21fac30385f90f264a7c4aac36b2c650c9e2cc83269287491c3809254922b24547c4849d1d8524561f08f6e8eef1a1c7b743278c0e17e41c0819f064e1ddc48a8937a7be1b0a48ac4f70bf2182c74f82db07a51dde1c0948d1bc21ddc19381c908fa007401180f10e56245456d8a9313de266436d9088922b008c00e80f10e56072423e891512e227e455093790daa25fa48ac01d004603c4395891512aa25fc49b894301a625da4bfc1c9211124de06b80d5126d255648a8023003a03c40e48a9d13ce25544c587c301a2424a48ac6d30da2279a3bbc32710b652c430385f90d8e37844e981c908fa180430592e706ca0e9c94f85bd0eee19a492743278392181c2fc8983064e52c4a1587b18d961c72193c327253e17042de8efb0702072423e860107c2182c1e883a70eda19a491481c924aa007401180f7211a12744c589e701a22552334ca2515ce1d5c558432787020d941e841c98c0e18040e48669158629bc19387eb26a50c9e3348ac30b32245419387c10bbd0c9e3348ac314de267c5298599122a4a7c016836b06be0c9c0e486cf13561c4c3d8825d1ef225fc4da8a312a6a4ae4a8849ab8cd22b0c2cc89152629267e3348ac30b32245494f832712ea267c3e393150f6319a4561859906be068453787b1005a0dac0e4801500461c4c12e8f790199267e3348ac312ea29bc3d881c312e125d60dc899e922b19a45618a6f0b820c9c3c28915148e169c36781b912ea26ac48b839929a925d63348ac30b820c9c3c281b91dee24dca58942b12e926462c784ab025e2472193c32715c1) (ReplayFast.packedGroup 6 0x18e413f836b0af60d9402f806b00d2019c78d81b50512020c761826d0cba304c58180d31721017e31b8f831f1e18dc017827f0c721e4c10b8909008e024478d805f06d60d9430c82a905123b0c136865d18350aa607c93e7008e1e0c2c085750efe043c249831906720ffc2f984e10cda20cc9c082a904ce100c155466da70e076c75d82cd1d51017e1b583650e360a2c7c1805f0d0e043c3364909808e024410b857b0aea1df43bf85db0fda1c6c2ba835f03420d94023878306d61dfc08782890dee17cc060833880bf1c6c343805e907316042bd85750afe09b498d405f8cba3e2402f8ec28d0f1c247c2466d863230641378f888c7300bc31b8f8f005a18e43438839000a3e0c2f2866d11ce4c5c43680311d3119b67c28f6f0e12190433648398d0e09fc3c1877d0c620fa436286cb0e263e0c00a87930df200b43c0877f0bca26dc62b8c4d0d5a08a431d82030cda304447386db262e4fdc75c4793805a0012343c02d0cba0fa400282471d6518e631b86388cbb1e4c7c24639a602259a30ac11916290c6601683190c723c2a18cc249048e3ada13fc02d06d60d7c12d83e912a900be31b8f83005e3e3c01687830efa00147ad862506323e2431e87030cba09fca27918b11ce11bc365862f0d0e3e2a13fc02d000a0c647c487030c7a3d6c312803f06ca0da441c8615087209fc74c806d12124fdc0ef8eb30586010404880f9021e085c7618f1b12324cfc28e83bb279d242601680050c4a563232ec703005a00147ad803f06d60d7c120825b10da20cc98b938111ce513c41c84391d320104036821701223c6c07c826f05550c667ad802d000a1e0c3be877f0e26197474c843912ee0904364973d2dd611bc1338f8b274e221c96e86f311ce242418c497788721c4c0168005007e1e0c3be877f2b9221b4237882f262e3afc36186f311ce099c31789091f160c66b0083188cbb1974016836b0b020d7c2ba877d091e2d4232ec9770cba01049c4497780ce19724bac2850231259e0168228805f3d6c7c28967005e18fc32183199f1a0c6478d49678c6e3e0a017c61d0aea1604246802d06d60d7c12e870912ce10ac21c80050f263a6401f886d105e20cc37988f3005e11c475993db1d86504410b8f1a805f1e4ca0c8217005e504478d4967805a23b4002490389761d2a476c7090c3a00fc12493468d0f259c6fe4637843218da31cc24d1d5518de7c7878306d60d943bf86390c6e1954a1d871505121bba31bc637005a0dac1af857b06ca15d43be877f12ee0a2c12e8f331f1200b40028f1b1f0a092413786ff183226b4343463786d60d9413f915304460a2c31b8eeb02da3a2231bc36906ca454c19686371dca05b4743463791da18dc0b68ea491db454c77946378c6e05b4750463785fe18da343c67b1d7919ae12488308c733e3c31c80151ede00b43c1836b0f020d7c1b2877f044623b438a87170cee19ec145825d0c1e3a643358a5714d226dc4ef86db13163cea335c68704d219aa476c2231ede2bec476868704d219ac74c48ed86d60d94145877f0e623e2231ccf8f0f061dfc4ba8f8f11da3dbc111877f0efa15d42bd836b12ee267c1b2828b0afe14a419786390fde1cc44cc833f0682240a4cfc02d06d60d7c12e857f0af614a479d8ea11f2a37ec4c5843118a126664cc899f19e21b4467b499f8db61b5473549999c7e33743698e3892071dfc6f48409133209bc4818f1c9333339c65297ed19251cc63988ccd198d18e600a857f0af614a43c187810efe19dc33d86390c1e29645348a5713be1b6c6fd498b805a3c341248fa292ef1c5c2ed87ec92eb1c54ad648ed8af615fc4518975063614ac4768ef1044605b474948ed802a25d4451831b0ca61e0c3c088ed04460cfc34393310c56152c3078013287925d63c0877f0ca61db24b3c03f25ba4c5c753873503bd042e137810b0eed25363c083650efe0da419283230ca63c62450c02d0f020d7c3be83690c522284b82491580864d62477c12525420d640cf48ab802a561cac247b1895a152c27447a7875a44f23bbc2472b6d1c663be877f0fdd181e00a80b32f3d180600a80b911dd17e69aa8fb702ca3f0a1f0d77d07c113de00893d2893338b43e68da287cb1c9cb9743e3a46e412c238920287c336dc29d8dc087bf22d444f401d8b661dec25585870ba6234c93f88bb0f4e1e9428383530931005600e8967002a070c52341c98b8a455a019c5bf09c900760198a63003a2b0c27b803303921df47a489148393072400a83df11562b421efc1c90c0200cc2fc8681003a2b0cafe84f7002a175c4cc401d8066072400a85cb13160f7c79395270ab629342e2859f003a4c521efc03314c507260198a63002a0724561898b00663c9c95995270ab60f7c793801528565ddc2cf96931f1e4a7c2d385c512990f7e01981c91e4e156c56194db002a0f8c1f296e52f49072601987b10fca13dc2ea81c9296250ac7a4836506be3f141f083df021e06cc38c43e18c0e17e436589771f090f7e1f083df0eed1ec60e484f70066181c2fc8599296250ac2ef85bd0ab25a4c3d8491589ee165c2ef85bd2a82542caac40339e9a00ca38cc9150e3100ce019897509ee00542eb85d526de266679487ee93172694ae2497592ea260e2cc85de92eb00542e08975148d25862ba857b0bbd1c6600a8719146d))) (q (ReplayFast.packedGroup 6 0x25c617b82f322d9259e87882f521a902a612680a892ab025c0248014929b06cc48ec35903411a262cb85c1071e067c7e295870b9206c404b8014860f196496f8689060d2446039930c921312443a08004920f0e943e194d092071dfc1dc92a091db0fcc063848e91d712ac2d48508882b16f420a48e78b2a177a462c04d05b2101431a837091731a2c04d846c802b005494448a3802a3b6a450c0152ca1223600a97c890db0054bd442ed802a0bb241cc0152f551e7600a966c8f270054b224769802a5e1a3a7c0152edd1d0e00a96548e7b0054b6e46e9802a1ba2357c0152c811ab600a965e8d0f0054a49466f802a5932336c0152c31190600a927a8c7f00543b44637802a57ea307c0152979179600a938a8a93005435744bf802a580a231c0152b09110e00a9578881f0054356440d802a1d0a1f6c01525ed0f5600a94f486d300542314321802a4e7a18ac0150e790c2600a879c860f00541ea42f9802a183a014c01500510b2e98585fd08d90aa63f2969329a509fe2709296805f1e4c13f802f12e2017c1af85750341017e020938c805f0aa47c7802f05f2017c16586672602110c9f38f3314b61be4183830901f2043c759802d1e8a00147c582471dad0c26023857b06ca4d642064307808e01ac183871b07d2045c04843078f061dfc50b42cb85f24c042f242a9855209fe17c8667005e09fa154cf8f005e017c17c802d06be0d941b4806b05520f2c99882cb28660b940ff89071e890b2ea3e8b5c8553005433393010886296c0e987830f020aa4142871b0c62080c30742a9a6020d94333844327ce3ccc52d86f9005a0dac1478ec30e2604147a280051f16197476b4207895607762c7891c8217011c1ff405f8f264c043c984bf021615fc2c0802d0af615d448881dd1142081c3a9805e840f1e4c085857f005a15ec3c0877f11723c420eec02d09ea13e427d8f1106423b8a085c015005e0be43c983071142074c01687830f020d7c2bd877f06d215fc30c810b0c6a139c30782e50c761984337852911ce4c5c0ee8d231a3e077c103803b1a1a1d5c77041dd802a0be430c802f0f2622843c0878303a60c1c08586350c1e18ec33788eb118a23949af88e7262e1df4016836906be139c172874f097615fc2bd86610a521ccc25f877f03ba0aa4a0584f9000237d46f9840f0a9221b4101858b0f16332c48b82c7a4fe526a154cf43058e3b520eec2a91ea5042e00a82f90c3200bc3c984bf060e22840e981f3005a1e0c3c0835f0af61dfc1b4857f05ce042c318860f0c761984337852911ca37c46ff8d2126be16cc1038637257a358427c839f0611042e016836906be00bc17388a103ba3d2c0858fa483bb005401782f90c321e4c25f83071142074c2bd83650c7e18dc1658641062a014447388e5262e4d7c0ee92bd0cda3abc776807502420fb4014466d802a074c164818b1d763be47518075024200a405780908c7f00b41b4835f005e0b9c4508d20897f0c1c45082f9005e00b42c0857b0aea15fc7848f470c32228c7b9831511ce4c5c9a78ed909ce3e5c336939703b600dc75a83e9097d0c1e450879305f200bc1838f61260200b478486190f021df47b9888d062a0b0c33688e725ba4c5c75395cb09761d3c31784bf9f26092479a4307802a22843c981d305f200bc2bd8365114623b430c83071e823d64320831511ce239498b935f269e4af40c58ed31dde3a3c0218075024200a479793f71d620fb604b95e0860f12fc7a186410c320c1c18a83ed1d16239c4728ed112124d7c74e44bf8c321e042bd877f0afe512c25f863f060e3dec343803f0c321e043be92dd262e3a9cae581df09760b0c3a7862f10723dda31fc6190efa3a4c751888d062a0b0c47392dd12063a9a25fc6190f0215ec3bf857f0c7e12fc343c8e72b4622e47be44bf897e253476a463f897e512c30c87810aea1df42bf888d062a0b0c47392dd1d4e12ec4a68edf0d0e1d3c317863e929b15ec1b2980d12130484021930291db00b40c48efe91474c043c9463f9dba3b3c770863f11d9228617c87931f0210bc9808f6e907309247984793805e00b417c8667044d1a1e3a593ab09d519b67a382c91f2d18de7bd82c91e851236246863718421a7c61446378d4a1a84693448d9a5630b43518d4a88070144bd842f99f060be43be8f8f005e0d7c1b2877f080619ec5154403802a00b43c187812f2a183c32b822485f33e0c0178f8f005a0d7c1b2836907960be417388a11b190be67c18f8f06ca00bc1af83cb0e320be400a87170f021e0cb4c802d06d60d7c12e865d135d0be61b2835f079600b41b585810f0215d43be877f05865c1416584030c6e09a410d87190fe2253438a871711460a2c12e848d05f2005c041963a85f30b0c165821b129a18e437c8043005a0d7c2ba809101f20684087800505f23bb478a8f5305fe20e465742f985923be47928fad077a0184326883905f118e602180690242057c3cc813e8c6f0d941af83cb1b19100e0168f2d1dfa0b2479e42cb805a100c77f8f0f05963b2a201cf4f05920b3476843198c4e1c5c36242a9805a3c441638ee084ff00b4116410b8592348202fc5291be100be79986371f1e1e0c3be802f04fe18e402f863107d21b1437c8713042e3acc01682a9000a3e0c0858f1a855300b47ce8f0d1e461864ad5405f805e) (q (ReplayFast.packedGroup 6 0x27f62a785e0864f074c8b7860300360094306947502be1dcc87991cd25da0bfc19391a893f73b1c2c9948293ab070c0e38958939f0acca6e49c58f9a2b8a4c2c9852a6a2a124e1c9c3052627aa4e0c1410a1126f6373828a92e309d4138916692cf074c0ea83b515f525763e987cd15d1251e3ed9558927f180c2fd81d30026006c0e880910d0208a249cc77f07724aba490c51f0ab51dbeb0f87152bc51c762d293e289d313a453f893905422572274c94914820a8c4d843278a0a287a173c9fd13f60cdc50a4149829226b44ee82a113d905260a489b1053627120a4c293052e2902076c0ed0682183427483ad074e180c3b781490756074c17383270b03160438e896721c11c7617f897122c916068cc897121e10c9e00d802502b10b9e0e884e906b203b40eb82e505ce17ec3068327027a1d1a193c0ed16c613a41ac81d703a20b9c1d483ad2a3a0f4c3e08b51064e16044d682a3127d160614b829d12710c9e53d895c829313a41d38a2081db13a41d38a2109d20ea44f883270b0216ec07681490ef213a41c88a0d13920acc0c797471046219c0a18333060209b40d3458189d20eb4571414981da1e140a484e9074e0eb41d586030bf618343b787492392074c8b5801b004a0bfc0ac90ee864f0c9c27440ed89d203b4193c3ab133503b627483ad01da2ba427483ad075227dc4ea823114260ddc0a48327075a0ea44fb89d5052e2b6401281bb15920aa4b9f4327875a0e9c51483330286009400d83ab02b20acc0c783911dd2092c42e82d1025a5502076c4e90b020c9c01284e9074e006c1d581590752008407683ad0c0618343b7871d036e251a38ec1d312c6034438e829513911c76833907505fe4172193c4e9064e16061d489f0864f160441183268b031dec0c784e9074e0e4438e89210b0218342fd8e9f0fd21d34a3a8a210ef6063c1599747137a21dc4e049218bf6183450889fb1d3e1fa43a694751406281c43bc6db01ae54aa38ec71d0376282238ec18f09d20e9c1c88a210ef60accba389c88b03273cb248a26864f13a41d386090bf618341938581144e3a7c6f0874d0552216c36345818b76050cbba80d715290c9e0dd8abe82c71b3c193827104de41b20a4c733029213a41ac97d10e66052474f84e90756266c55f81bf12c618242fd955910b61f9c363414989d2272438e979d15ba1c741d683a707520eac4cd818f14420dec3bc8aa70c1a180c3b787330722074c00d8025141a2b8c4f882b304625d1c2c0882318262afc43b8163155a05243ab96ad21be09b487848778b360d9425687b10b7a11fa38ec3ad074e0ea41d5871d159a2b741bd899b1442063c5068ae313e20acc3e185bb0f711c761d583ad074e0ea456e899b0e3a2afc510887715c51c7630486030fd61bdc38e4877875a304c1bd83a9031e28344f882310b031de41c882b310ee24c4a4d8a948aff07144b144e994aa272432e927914aa1df44908a110efe2ba42fd860d0e9227241af83d118221fb437c8c21154e1f0401783cb065e16042ba857f2f3a4d1424484e90a9a0cfc55997ed144d248652a877d24f217ec306874913920d7c1e8877f18221fb437c8c21154e2afc3e0802f0b0215d42bf837b0b162b8c2d68c2d0d2e5e743c693450912248427488610a6a174a616ca550cba2722610c7c1005e109c3be860903a607447878f251e7a091c1248ebb1f4a5e7418c846f09123e7c7b486432315304e3e28ae2982329541af83d1139217ec52a877d0c121fac362865c96c70d0473b4b518c064a641a0808f2f292c4e2e085de96172c2c127824d22852c2e81a8249207d2a9e56e8aa714192bee073828895d745248ca824720892a9e39a8aa695cf07540eb837f06d92b861d58383255d2b6e0bd8fb495a32b440be818703123eda568cad11fda05ec7dd4ad1830a05e48564ac395862b440b6817921312b465618fbb02ca3f22561c17d030e05c47da4ab983a6006c01281d702b65b2c0af4ab1923e248c42688092df60d441e24aa5a93649d49b14aa186be067a54ec5c10036008448d81b1076a03c254cc38b01992a4e2ca94be952318242fd927307161b0cbe24a7f853e0a944e24a7b938a2b64548956d13d929bea4d8a9094d71d5c1814a69872e0e644d34a679f7242e421690b494c7004c01094b70dae03324fec333066a27f2191c359064a147c1914a5d8efa0e3c9574a5b8c06074c30681d706460ca41d9876c94b32a543688acc94af0e9c52ac381255d0c0e1598302884b1aac52a84b90ade15e496f835d084929561ac836325be15cc21247ff8c7e1ffa529c767136d293637387be821319bc86840ff8caa517a07dc0fb01fe3ecc0849028948f2d8c5858b130d3e2c5a2f2c28f0bca0a2251dcf9b1ffa3d947c88ff8946f0a3cb71866e94630eaca9b4a2b8ef2163c3cf4a2588ea15a42644a178b82239a500c3b50b91129620484a493f30e641ca8d892b3232b24f7c3b501ce06b24f0c3b51369277e1499362860f0c1c26c49d781be00524e9c3810b323f144dd819e939b06ccb518636938f1d9c3b182f8937f5a3400893589377602c4aa872a937316fc3f183ad09b121962e08864936f170c27249b58b82172400a81b0935f0e2421149ab8b3254ca4d2c03100b256fca34499f8c9e56949b9980493174e5c392882f281e1d7a4bbc5bf01e9) (ReplayFast.packedGroup 6 0x4640d48fdd09e705b487243278e9a058c07685c10b32177c3f7893928120e1c1938a29142a0c6c4bd43278bf6058c306874d01da16642e085df0fde24e41c38749281243443bf860303a6006c01281d1127e109c56e8a2d0ea20ff44668a99154e1f5c237919f228645ac9d392ed110e416c8d242e78fee470a0b1c74d01da074c009801b03a229741c792cf2a820c9c1d883b502c6546c5418a910f821f9411382250cfe1c5404884f3021e2afc07682e713260a62173c963109615048c9960b05cd212e0e989c282c70c9c3a68a5d076a0ec41dc9541259e212c07681d30026074401086b9019a2aec4e281631cee08a44d38343011e043caac960b0e2615744de8abf0a82258c4e1d16920e126f642583270e9a29741da8abb077203b44e282991326266e4e18a3c9327258c1498a4292c7071c4ee4163909600849678013064e1ae4066954101da074c0e887170e2255644d38225021e46dc0b189dd038e27aa436d60b10d90c8e27489bd2f45075e2cc81d303ae258c3cc85bd13260c8c2ed4993802600940cf9141027d258e301860d0eda2ae452d474d81da290c0dc899a8aff030408d43278e9a2972076c3270f8239d40ea81d101da008c4b181b713350c9e2fd80ed10961834537899306821d2419f81d503a2008c12082990afe472c5538963064e4e722bfc1d503a203b401187eb0afe2afa4c9c0ed06fe5f140e981d12d5525ee1a18a2892db164c2ac495d92ba0e6453489f712ce25b24aec949149e0e941d1897b12ce2772304c7c11326257457486089577170498f49a1853e0a624c9c97b13421f4c4c94a49870e5772520c6a10b164daa13cc23104f1271652189c5157d182630486030bf618345208a3d158a1f4455d4a2d802600943a8813e936327744d88a49145a08c41bd86a5205a5442520cad314821f3c5244ad38fa61f54569495d92ba3902506ca0d148517662c985510bb121b62fd801300361834010874710d928ce4ee8a4f2ada28ca574c01b004259ac82b4ae78b1652cca804a998b32004c010819f1532233239bc7370b0529ee1db8a7a8a5b12b42a5852c95c7035c5b6495d92ba293c3e28a4895c30794b024add8a9e4f320f6c1ed0f392b661158045044d0fae3c883ea959b18143634ab380de2accbad4ac98be60ce2559c0f103525f3a556d0e7049256d22b6c59108c215b254ad541128e138ca704a91871e5f4248ec1af035a15bc48e4a8589c20b6253fc011001a057a53bd0ad02ce3fb249ec93d207529be4258a9091d714dc47549038b8e240a476c5a311d909ee1b0827a91130cccbf6463d8c7a222224ac7c9092910963ec842494b31c44bb444158a961052344ca5d0d1129361db8a4c8f63164c3d84a558f96586a513c5bb2ee90dae1b1836a9173120c45c4a218f9e3bd2128c37704a11ab606286ac93db5a8cb2549e3ac525a2a280c18f0a0122361c3888c93af189cba149d58b8e5e62169c02d05a519061ce967e86d70dac32049c98b86271c26c4683874e57a2183c5c307060eb43ee83070d0526b69d889d721a126161c686c129690a664e48299109726b44c24299853227244ea838b13c6212c4f849e383aa074412d80bf13b3290c0e1896293ab2a444e449ad871a29fa1e3c0c32ce50a664e489ad05320f1c521498583aa075c3a68984935b07440ea8022878f07440ea837f2f8a26b4011896304ce04144ea83ab2e6a423c38b83c71ced27560e98a5507a21c4c7c4826f1e3526b65108a9082c7058c849826d23210a6614c8962930b1df4b9d484b944e577c0e980270e263bea424c3b706d9008e1c580228e9b2884521835914421d3430485fb10925314aee81490d8e0ebc4d6484986b2261442483af14421d3430485fb109526b65418a58930b0d64510874d0c1217ec1d9884ba98a57743638a831451212652c832f0e9a53141ac874d14525774510860906b2212c4ea85fb0d8e27241b9884926c629dc542887b2d6a1b4c93f834307622612424c9d506e64d8c43d887d24fe21244d686a314de2b624d6d7532aa9212e4ea874d0c1217ec4f685a5259e5504a6295dd014a04b451489ad0d8e278c19783712d6a1a8c399884b13b12a0eb5a834294b328a43a64a578daa471a514c6030bf6295a510ca210e9a180c2fd8a29078e295e73b9795011e1a02514c77d14a928861c18a5693ab2b3451089d50f821f245218a8315c528864ea8abf1442290c514899a9443550c2cb87c12a2627543e0877d14862b8c54a8aad0706529452c92af13e20e9c06b952b1441275656687d513aa2afa52bc74d0c1217ec9f249d58f96550c571474d92c6295c521874d01f2275253fc6bb2f8926f60e981d51379295e07c802114ae1f9cbf283830b4a5004b1d4a578e9a28a452e81c501f20ea4b9a86090c060eb437785fb0c1a27ac4c98abb1592034414e86d320e5289e1d48ae68e9b070c3a687e91485269e17083428e9b556452e838f01f21df42fd860d259e289c5218e7514ae0f4c1d483ad2d6e1d34a3a89a7152a2964510899b155a27c406a952a934f06dc4d349f787320e544fb4a7b8b7e12e2531c3af065928a63be8ae0944f1f9453149bd876e26f250fc7df2bc528365068ae2942b182430195e32c3e1f7cbfe4a138daa2152508c5c1036128363e38adc941316541434a078b7e553a501d61f0fdd)))) (q (q (ReplayFast.packedGroup 6 0xc76462831d0f960e5c4d845dd808e01b4048431d863a2b7c2ee8947152a2b924a3cae5071e06341eb89470fb6559c90745dd95ca1f042df951b0d2e556439989d30b320f5c1ee83db0b1a11cc44f88b5098e14d42ee49d3952a2aa24e1c18d14c12316462899d0d120ee41c889830f822b944d8c9b1152d231656f831d87ae0f6c4ec418d831a26744e9831d0df227744e183bb118a285caa287ee918b27742e0875122ae274c18e86f913860eec1eb80f50b32177c5728a970fde1b441c792cf118a48224f8c29b06ea1f444f84a0d8da229544948f870f3d27de2a78add0bc2165c3f749d3831a26744ee85bf0ea2550c18e89c307724344b5180df13a64a1429a8adf15522abc3e889910b32152450749f18daa22b24e9c54f25090c7656780ed152e27744f8831d0b82455c3a889c3031a0f5c1ee8adf15ca27cc55487c72936163c49488b32506540450789d3070e14d42cc9517033d27c618e8abb159d27661ba85910d3e1f444ec49eb8b320e2c97c86e9033d27861fa958093bb25940e189c29363534494889b093b353a4a9849d3a50a267209bc335066e26745078137144527364ac88bd0a11272648f882d08f5271e45e88b30991270e4e18a44938b18344d449c3831a18344ce49b18b6e0f641ed86d1093d260e2e08982863b26740c6c31d031a53844d88ae4936b1b44a4a49b1831a178418e87e50f822a5c56785bb07b20f6ca7c86d129450c7618e818d0bc1269e2da818f07ba0f6c29d8a2b13850c7656f89b5134a26d457289c5031a1fac1dd87790f82063c54b89a7159e53e418e8929136229f24e2c1b91489270e45e89a0936b16fc0c68dca936316444ac431da4e653ec2bc960b07e2589c18e89fa934f1f040c783dd07b62aa45228a970fd61f8c2dc8acf15ca28ac49494f8934b16e42dd8a9e92bf0f641ed849f09421b3c069847d12be1b444b7418d8a9e14d44d288b3155e26c44da89a715ca06340dc83d707ba251c39984c70b1a06dc4de49a78b6a06e4459818f07ae0f741ed877b0f3e06dc2c689a7137b28bcaa2894a93770f5c4d3ce9f0e66269c26649b58aa22aa24d8c54f0aa2269455785350b6a06e44d88aa9031e0f741ed8a2b0b1a292c540885b036e25a24d8c5b5037222cc0c783d707ba25643bc8aab149626b626489a7825a521a4d2c54f134a16e42da8a8c934b22f429a8aaf13430f741ec81450a11266e2e294c6899f0df49c744cd899a1584267499385fe2692172d6d705ca1f4c3e68e8485cb5b5c4c98dd8826f587409e82b5070e0cf4b6882e5005a583c04c897b08c604da4c9c7c51bb525ee15a833d2da253bc0144967846a0d6c15d825d255a012c01449638b3e0754278495d8d761f64a8d495987b60f743cf4955871602fc956494986660cd468c493f8b2e0dc249ec6012296028a49cd7bb127923be6a18e570e6a39e2455c5c108c606c2451c3732fcd22861d395f32aa207fc1b387532e4e0a2a446c8ef0b05221e1c797b890ff27bc398486d8476028a425c029027e02d4bb148398566546240fc3b725851ffea6295450d52546a3a7c0e705191d36136805d03e90c1e166939103bd004e00983068e87004c4e4473d802626b2374c01312a91abe00987fe8d5b004c4e3468780262782337c013136918fe00989ba8213004c084463780262732306c01313a5182600988aa8c03004c30046078026181a00ac0130029180e00988a28bf7004c450454980262232176c01305d91506009883889d3004c3a744bf80261d0a231c0130e79110e00986e8881f004c357440d80261ab21f6c0130d0d0f56009866e86d3004c31f4327802618da191c0130a910c5600984be8613004c23142f98026110a14cc013081d075e009840c83ab004c1f641d380260f520e8c01306d106a60098314831b004c184416380260be2014c013005105262b781b081db1664a2e4013802603b40e38a4280430e8c949401382c61d340d280ed031a004c51e80210c1226844ac402183aa074401189671335004e0b1874d002603b401040258cfe563a010c59903aa0744011896702925174506829914860a4c4f8401b90e21562009c0ed0b321d342e085df0f820a64120832303a6004c0ea801b03a20084012815515ba00bc048822506861da41da97a114662522012c0ed0b321d342e085df0f820a6412084e9250a074c00981d5003600940e881a90cfe1c540488559044a582c1a183b1146e5e8a0d4c6030e9a03b42cc85c10bbe1f0414c8241064618343b684e90df24a140b185fb03a6004c0ea801b004a07440108e770452024422784270ea24a6c3a380cd08de2a740af833d07622a9cb168a370e260014124924f2436463c934864d2315063655f818d01da27620c6c74d02c60c9c2e0859901da17ec0e9801303a25174942853503520d641b783870f6a06c40c68229023619fc8a980c103260ce47ee817914ce297a0c6c141141a03e44ae807b021e2334096863903ae0cbc0c6881f10fe0f1452141a981da1d340b183270b32517450681d503a2008c0e981a12bba067c2a083b1035208944368639021e246a2a0c1d303a24abc2e4802f27b619fc11441a981da1d340b183270b32517450680f912ba07540e8802312ce068405295dd13625e2c19783c510fe207c0cf812d250a14d40d4807b021e529c48d41a98e9a) (q (ReplayFast.packedGroup 6 0x63409b83d707b610f44ca89a9038a16a40e38587126a25f442d8987098e11d423980a5259e268c352869f0699131e1eb83dd07b2226c44f88bb116a131a21ec137099a10f456581c71cea294221ece75281205041ec83dd2bc61d4c28688c1100e0994367843d094f434406783d907b616a40e384a7146913361ef87c107ae0f741ec85a90b0e174c46988d5117622cc263c50908fb0594264443d84ca1b3caf18753026e0f741ec83db151e16c428388c1100e428425343df826e2b02154d409259e550437490d0831b06e42da89a1134e22f4459818d026e0f5c0dd8acb147e2b1caa087dd025a556439984cc831b269c0a2818f026e26940dd81b70b1a2b1c4ad954514e904de09b84bb055206341ef8559098d0f7e4d6843d13a604dc1ec83db08fa27142cc8fd91bce0e04052812d07be2a1caee8a9f12de034c0a2957087bf0f5c1ee83db07bd11f64d6847d13a5131e21e89c3055226ac55b443d898e16544af87bb13a604dc0c683d707ba18346f3885b025a1ebc4c089350a72132421e88b68f5f274c26385951bce04b44e1895f0f7604dc0c683d707ba063c3d188b10f5e1322263c95f0f76274c09b84c712d2263c30689a7130d263e4af87bb13a604dc0c683d707ba265c0c7898f113e22d42cc860d1bce260409685390991263e4e983d707b6263a4cbc95f0f76274c1eb83db0f46226c4c7c475014a3f624b4c9d307ae0f6c5408fd90c1a02944d18475031e1e8c44d44c78f76270c09b818d0b2e131c3d7c5350a721eba263c9d31d3e1ccc6f086970b6604dc1eb83dd07b20f6c26388b1116e22ec3d1882d0a12063c23981413016261a4afc7bb135a04dc2c7858d0b66270c4e983d907b6257c4c789691502183477d89bb130e279445880d70db62294253496993a604dc2c6858f12be263c2c287bb0b66270c1ed97e52bce49cc42d8efb134627444b489f5074a034c14a86db046221524c7ca9b2fca29b24afca97026e16343dd85b313a60f641ed898f11622294250849f019e1b44395899714f2216c4af498f931e26b64e189ca931f04dc2c7858513a60f5c56f8e9f0e6613340968de68f771dec4e189d3026e0aa41eb89ad0b3218346f38381131e04b43dd858d0b1e29cc55a95450dae3a7c54685e112be1ccc29a88a7116613323ddc2a913a618344c7818f0b32379c09689c3026e0f5c1ee83db0f7622d426489cb8a6a17824e1c9d30fc616643068de7025a2b944e189d3135a04dc4e5858f0ef206341eb83dd07b629844ce8539031e23124e5c9d30fd22b7a4e1c2a9155d1e8e1ee83db0ef616cc3d14137826e29144e18aa915ca1f8c2c9945a88fb26e43a9847d0d9e2a5c1ee83d907b616c424f956f0a0d270e1548aaf13a6270c4d68aa9031a272c3bd8a610a7e26740c78145139a164453e81b7102d272e7ec818d07ae272c56f87e91bc25a4c1f492170a7e2d724e5cadf0f825a4c2f049c38c1a274a4d6c2a90b6616ec306898e934b1dec2d989cc869b265c7ea8972855326b415489d3134a152c29a83d707ba0f6c2cc8fd91bce0294096834d12ae0f7e2c6847507be13221a6c9d31fb202940c6846f070226942a589cb0c1a0f5ca3d94b113861f043f487eb0d92481c567834d0d4627424e1c5992a2526b653e89d30552205e42d896488ef2a0442d89688553205c53e89c313a626942a5853507ae0f6c4d682a9112e204c7ec80a508ea11dc2c886971bc22aaa4d6c9d3134a14d41eb83dd0b1a27cc45b89ac93e7270c4d285350879205e4d2854b155227cc4e985951bce04b44d2853507ae205c26687331d3e2b7a40bc9d3134a14d40c688b7102e282c3f482a914c9282e2ca951292bf16e44af49f393a616546f3812d0c1a269429a83d707ba163c26488b7102e0aa40c68b5c934b16f46e5434d87b60f5c2c88475105a0f748e7834d134a26724eec0a508e927663f185e093ab16f4a7d49d3826e29124e6c3dd07b227324d8d3930182557a441d6970d0114b6868943b13a9123e06f81d5272507762de852c826f04dc53e8595091e2b942df85db091e2b942df8883026e29f42ca85df0f82550c56f853507ba4e4caee812d06b20e1c50781dd155204ec0dc873d1339123e441813714fa16541ee89b10a6a03049c995452bba04b456f8359070e1f1c50781dd155204ec27081b9091e2674234866e936304dc53e8595050e26c221ec81705510c7620e930d0be6003419c4137863a2b3c21e813729c5272e34d93fd2fdd10f621e89b18372267221ec5c1087a04dc763468787164be405a819f018a1a1a4a3c3d707ba540439a936c887b10f409b9284887b10f4554818d0a8a298221ecae50ef60c7421e8aa3132e16ec1eb858d07ba0f6c0c787a31162132409684c70b32581caa08a0b0e6a2b5221ecaa90b1a2b943bd813707ae0f741ed899d031e16ec3d188b1122e13240968599087a2b7c3e395012c0e283a21ec18f031a0f5c1ee83db0fca0e3caac87332ace131c7af88b1134a1e8a154c3d707b201fc21e4137863a2b3c09b80ed15c904de09b82a91107070c4b242a9863a2b3c2de94b10b320e6498f81b90bbe1f044ce8adf13960554a3e83752a22288c4f98923066a0a4c4414137831a156418e8acf073206e40e1899d026e2594b0582a928fa52c456f89f302c2272c3e38293254e5442462d37d0991) (ReplayFast.packedGroup 6 0x48c9f742918522121454849c5aef6398a4e1c20d14c526f61da868893770aec19649b3818a00a24d6c6d504b11cb6396812907f926ae36a94c093530ebca90479b8bee1e6a4d3d49b1c7526962c785911c11268e3e08efa9337266c69f4981873226024d0c3f3092100863698020933b1fb4973499b8e6a394a4cbc7e12a8d26561d59426931f1a7c3508c5a931b0cdc69f49258f024ca2343cd7d02862fd20fec5990d0d04de09b81fc91bf04dc46f400b826e002a2b2c56503862dea44dc38b12b5224e3e193c88acb2dec2b281b717e90d46492870f06a2224c47e43458d3e16443e19515113620b493f891f068a53424c4d3fd0d3623323c4c38712b515964b2860d1b89094694187792e9e1e242b28250930f16ac71d4981872a33da4bfc39b060525964b28e6292fb5d14948949a92e70dec520496f81d60c9a4b4c3810b3e4eb4afb819f10960f541008fa690df4b5c43793ad016e118c3d1496787e2156cbed4965838a2dea4afc381075225fa4adc5991f8a067c0248959876222ac04b85c892af550437492ce92a70c8c4b3494f8db652824a5c3a7067e509a4a3c5a5280925163f38941ad6e0f4a49dc5952bcd24d63ec9670923b1f8473a48eb8fd63bea46bc7e9299123163f483ce9163197c45846358c6a0bf245ac7c107a122c6976932f113f01cc3db47658f5e06ca3a2c3b30eca1efa212c6df08491cf63b58a4c831b1b541d09506826f04dc0c68ac08b9f1fdca4f45af8756171445a8fde836b171418481b489cf0e3c27395670b5e1c722a6c0b7018e00a223dc601259d0f7631486271521054e2cf8153061207544f0418d831a11ec2a6859f0a6a379c2a3853d14c22abc1ee87448a9b150c554447587721cf21efc04d27690f762e284ad026a04ec1ed9589061200a420c899a87b71714256859f035e06cc4a6830906ca5182163c2310041070696b86e91bcd06360c681c107be0b1c2a643d78716530a1a6c5c50f5e06bc44f894c858f2abc23d87c5037616b40e2834d126a17141d58fdf08fa06c44ab814d0b9e25141eb812d02720f741ea88b112a60b1c4a043d78b8a0eacb51847d12ae173c4a2840f129e162c23a434d8b160f5c1ed885b069a50a405280bf017223121a6c85b0b160f5c1ed834d014a012405f88c5815e17ec4c389730d4a27244c4434da5aa167c2d688c5069a2632462c59f0ade04b43e283db02aa0eac7ef81c92d46033c06f84bf118a287454589e9073e1b6ca4a48c58b9e0f7450289db058e22c22a6c18d155e0f7c2a68adf116e1d160dd899c8b6b554c2e9454d88f60f7a273c05109ce53c454844c9895a167c2a687452dee04f4b0e83e909e10f761eb83dd0b1e13222d7c2d9152107061ef818d0b5e16d456f8ae503820aa44ce41c18b4a004c0e08a4491771b8c52948b78b8a3f7c1d592cf2a8222d637481b08a9b16942568745027a1534276489f815e0c222dac18d155d16be5578ae507be162c3bc85b5031e16bc0e0895911aa174c3e78acf0bd629122dac3df113e26744b287850ef20f5ca048153029a434430080df0f5e141c5548a970b5622d40968051027216d4507874b0e6a3d9a45ac58b2852066c52283870fa6251c507489f838a0f7a40bc4b5029a04cc68e447587ae0f6c2e9887911aa24ec409838b2a7611d23ddc91d0f5f038c06f80288f470ed41ea81ac8b9f163c4a345b587ae0f741ed8587118914c623b83b10b3e06b40d9814b0af2180449e850688ef038cab443d981c60c9a0c6c47707be06341ec847b838e29121ecc381028a05041ec819f0b3e10f44c643d98282051423d85a907ae0f6c2e7853110b60f644c689870b3e162496a80a50b6a174a1ecc141028a173c0a38d9107b2180c55445cf870204ec024898d03420eac0a44531828205140a385311b22071449a45b5aaa611d2298c3d90c0607144ab43d982820064039807100ce0f6409f933514390f660b683d707b23fe4270900688f71f04298447787be06ec23b87c108f614c673a899c894f1f0473a447b88ee0f7c0dd83d907ba16a428488c1100e22f440987c1038a071c2e7897d08f6292c3e28a512c22129a23dc3d707b64b3c4ee89bc88ef06341ef81bb07b20f742d48509100a235c45e9283102607140e38477148a205c1ec83dd0b521424402892b08f629c44c3894f259e550405781d50552038cab4853088f74b3c05295872a820e3c2d283d907ba16a428488bd102613d409b83d707b6162423d869706e24ed43fc8f5f1eba273223bc3d707b611dc4c689a312fa24d42cf858b10b65ddc96a898712e60294352847a88ef11dc51c8a4b1296582c2c5977713fe26cc1bc95110f1a28bc34b95dd0182123c1ac94f3036511de2d485d30b12162c23b4555abb20462298ca87290a286a286c48f21a1141e0ea942e899b1b9cb9644c78fe6527a247c0e3091d11f61c083ab0c6d06360c683de88e7118caec418d831a12ec27a813707ae0f64239847d1eba3d5c2aa8449099a3a3223ec18d08e612ec27a813707b2131c2aa8f7108fa133474d44c7831a11cc1ec84c7099b161c1eb83dd07b205b40bc89c711d5131e2638f71089e3a42263c441088a3a6a23ec06d2fba14c2239c5870b661dec1eb83dd0f462734458847c887b0eac0a48de6869b161c1eb83dd259e50a44d1812d0f8a1324a3985d2831b))) (q (ReplayFast.packedGroup 6 0x1f3c4b941378ef215b2030c061026d30b63e88e88983337a407c8c1895e31f846164a7187162bc2148c51d14e1012e025829084f30a5c13c44cf874e133a455c3b11155392e29d899094d70e7c5354a9b953a58822eeca9b2675111622285dc957b08d486b4ab186821d2a12dc695046a0ea41bf825a86e70dcc558401d8a6e007209bc64d026d103612b840c94d7051c53549f98e126042356c7d51c4910861c989f883af1f6421283891d1a075c2b884210d660be43568abc9c671f4c7154d319b0e392c69889cf1c653a463e98e4c9d1f022c1844e8d8712075c2114e8b8b960b92744c69f2e9d3a1e19a8c349cef1b54387c6a30e1d394618481b093bf0dcc4ef4a43838e290a4a6c37b052e22b21edc59f0b8a0f6c05c894c9c83150c573485586ee08c42308855198e229c42f8813059e091c124957a945f171440b8a2f017202bc3d78e37861206ba265c7790e6a0ccc159812f099528be2e288171c721eec18487af145d3826854949a9487290c0aa8a8183762f42521cda70b96290c54087f103762f442e183b921a25024b5180df029a0c2430085071c72055c53283430e964792540ca430376369c5e885cb05523822521ca431b4e38dc0dd8bd11bb617143bf83b904ca578c86894092d4629b428f80df029a148c18485830c02167cbbf8e3914ca1d2c5404e39870e04e40cd4e379b4e06ec7138bd08e1f0a5c3874a439b4e06ec6d185ad0f42172c2c48bd11c12389c1728a3f125224bc94188610ba65dfc6ec97772a22311251fc5ad147e290a713c5c50efa546c2d292cf2b0e22e4446834c9c1317143f893310b4a0e3c96795412b0e0d3409993ad111a37ee51a88b914dd37ce0dd8bc49b4f07145a94c8d9b421f246d34c87990e1a7c6464def96d62c743698b709bd337a465e82a3181d37a614e8295188536363698dae9b13071c5a38b5516ae5edc5844a2f83660d8c517894c98330a94abf829f18311c760f8804f00961c726bac22704560114048420b846a082a6a5cae315fd34d632a852895c72b8c5924d21971a1f245c24d1f808e101268ed2ff0352272a4c9c64d13253436af882350422080498e960513665ca41914c2d8dbe30b2678c70924a127264e4910099cf0234666c3f308b1332e7248d010db63a02554caa919c6034c5d64cc78b565302616c3ad0e850b4e68387cf1a01082e10582d306d9254e2e187ad0a650b4e15e820d12a5096e169825a98431dfc7cc4c1382e6444a608c6272e112de62b793fe96c7170cb3c4b518bee4afa57bc5f70be64842578d3ad136513ae25684eb15e20242275c047008613aa578c06900da531a574d697152914ae97a852a95a74c045694ae584c22abc3614adf8dfe48e256ac45708b6013433e840495a73ab454ac22b152a0892567c2292d924bfa566c1bb180d2b2e21b9336956f034455b4ac78f8a389a562c07100ce08aa560c5f322b9098e55c8262957f0ea411a837f25a22abc78b86c295732ae4920870324952ae637f870924852ade0698ce4956b516412f4a518ae22944a56852889b75d5c26d813e955f0984319825a945312b45144aab96a61f4c5c54aa981aa03445f44aa79b4a1f146d34aa3887610d47fd4a9f96a61f545c24a9d953a1f543e98e7e95372a6c3ea87cd0fa63a0a54ecdd30f9e376254dca9b0f8a1f246ea4a9b9bae1f3c6ee4a999bb61f246e949b78b86551a329c65f0ca6116a2d0c6ad136d15062d085408e7b170c39e4a15942a301a54bd3d904bd2a56316868094e3146c5384a8f8a3e5022546cdef2a023482545c04711f11bee92486fb24a12a1e22d84570c561012424c77f046a2122541d30122f92a060ab834323d529f6130825f009e0c82160c5f30bee17d4160935094f301bc97d4a758716067a539c69b27fa066a310d247248a430490284c50c421c941834a71ac3e50ec3db4a6fa7c22a42536c68f1293027c236415782ae25246ad4a698a8633b2533c74b14ca49920abc94914cd053e0ab814f0051299e19b8d1094cb34646ec87351b75298e389961e94c3526c5b64a5f8db62c9252ec54316f1296e1c5836d2cce08d437b4a53936649c2528c5712699293e5c58b352a022dd2525cb7517161cd459a4a458a862dd21a5c34b1455290e3d48db10db632fa520d5631eda565c8fc4a3f87465f7a51cc0b51471288e5118d34947b0b2c2c14a39818a0c22517c5730145199611a8a2e8837106c1048664946f12cc2814a35803e12d4a324a33801e04fc38e4a2f87165a024d9c0b5136528b62a18e3494530e2c2b884b524e2067c062813e944735d471b89cf1ca128761b196a30641286e2e283b5036606c40a683d493a327444f289d10b964bc250acbef0e6a2ee2507cb8b0f9e2e12505cc070f9e3002502cb8d0f8a2e2a4ffcc090f8a301a4fac1bb15f927ce0dd8aee93d306ec57b49e583762bfa4f0c1bb15e127762d58ae693a317141c589d1076a08d40d981b101d25a0418449db8452274e12d825f0c4e515a4e8c9d10b8a0eac0d8814d1fbe276c4e9899493b70eacb51838b01e25974007884b2851274e2e283ab03620534b5196a10642597496a94290aea0b524e8c1c5038e2d4a4e7c333139d16d62da957a84ef1b6c13b949a85af0b5ca228a910bee2b32101c203045127361b495da93970064006813e9393059c85949c7803e) (q (ReplayFast.packedGroup 6 0x1a9460145b591aa204c2da494d98d61a7c63346d990f2301a361c3af271d0b3e1c580bf255a1b0c1c58235017e2aba123c6a306ee0acc1cf858908c25c1ca76892910be204c167824708f1004e0e380128b6b55ec5e3401380262a02264c0e101ca00a2105c02d0415096e1d7838b046a02fc4aa8925155e1792100cd4f2a2230aa0f1c5cb153259dc3ea8e80824730243e68bd080972f4c43c8b94802707ac1d492e70f82509c2e589db03c606ec12d92cf014a004cb4d804b2f5e1a5c2c48be90b5616d2025c1bb03d6276c2e581e304b6004cb4d92cf014a5504ac383a925ce1f041c0813f0246505c1004013a59e1324025801284b7276c0dd81eb07524b9c2e587ed04b65a6c2e583a925ce078c3e0894d159908062d2877d0b1228d42d38c010ba623544098b9f17d21a8cabd401380260ea444c82010106039414682892d9208f437641e387524b9ca6281e30fd9096e256859f2ff6226461080af0402039436c828c83c70e0411a80bf04b621240118abf2852048c0f180e51095276e0f581bb2dfe301c42a969b07524b9c3e08997804e25365cf89e717d1009e1d4942725ce0e044aa8d0d0e26009a44cc3812ff64eb4300425b817e096a42ac3812ff64eb4afa86008413170c4cb41eb83d627d45218e9b041115b636a82970ad908262ce81eb83d62c5c521820903d6004c4e88855123a3f7c0678155038a2c541188899170e2d0414b839b16de16ac2308a129133290c10481eb13a2004c42a891d0b8611f40e28b15148a283c4f38b6c90ab07ac2b5c1bb038a2bfa0f5ca4304120eb42e1856b2d4606c40aa8fdf113205343d781eb25ca21541c08a2f08fa18044ed8d0714d20b4c52e89e719c5215652182090ad605547ef81eb25ca170c1d696a3113206c40a687af070228bc30089db285204b4067894d1cfe21546444a23afd2174a42acd4f1b1639341598333073616ac36a8854929b290c104856b02aa3f7c0f592e50b860eb4b518899036205343d78381145e18044ed86c92852014473a87c108fa288c52e894d0d9e1b543df8a2d0a3e0f8a52ecc351856273c6384a239a6216ac51189e70a863972511cea318de2b9c61449db8112078c4ed456b8ad627ce0dd8bac8ad7082452180130376301c5218209037617ac50583ad129649e42f58c010d3e2f0c5dc8379139e54c45f7891f2eee5fec426856b173d082610489f313eb07145b249e9838a27a24f9c9f31d36290a4f9c2090b3b06ec5f04209948608242ce89f31a0a06ec0e28bb1165222dc51785c502aa342c64e847d19621f3c4e78cee93e716741048a4313ea27cc2e289d10b5a07145918b03116e11f43e48b27163e150c43c49f3838a27ca4fac59d0412290c4fa8a231fbe033c0aa85c50f9216b423e8a2f160a22dc52e4b058f9216b42c486d12982201c49688d92e0e174c2a18ca694bb339466d8e411925288e0dd859d175927d60dd8bab0b8a22dc0aa847d145e3ac46818cad19d6273c64c48fb852e08c41d084610daa523a41dc5cb17f227d22ceca430412167445b8b051d5a290c104859d160a171423e88b7038a20ec4e88b8f1712297458c894d13ce37ba41dcfdf019e0eac2e281b1029a11f40aa96a3116e162451786010f5e03d451194290b564c9c021804f16d61b54a608807114a236447d85d30e1e20ea5b5ce831d22397c4ee8d4c960b129c2d68fdf019e171423e8155116e0eac0e2894f1d1227445238b6b297649e45824e899fbe033c4a785ad075617140d8814d08fa0554b5188b70b1228bc30087af01ea34c4a148043009e014424a86d3125a24bc428886104f2174c41dc1870a8e150c80193371fad16762ce8d1c8acf1624430883b0acd34760dd8c088b3b06ec104859d160f1f24600459d8b5a07140dd8209160e27444fa859d15d9133eaa0877d07020e9c26793112e7d2c1e2d681bb0b122c1c24a86d3125a24bc47f88610e1e174c5cf97772d352c1e10481bb180108261048b07162f07145924b0794863a6c0dd820917592c1658b8b07160a273c587420994863a24b8781c513ca290c74487e72bd20f4c1d3951b2ab2550496796b70d5602bc10495751a3a272c37b80f712e13a265218e891d6e39d2744c1bb181206ec4ff8eb31d113ade52187c11d66071475b85c508fa5b0474d8a451d722e3c58c8b7193ce2dc275cc0cf129e2db274dc3ab0b8a06c40a696a32d821ebc3008e9a9d6f06ec7598c0903761f04744cc0703762e7ca888e89122d3ad61e4836c9d67290c75a971f037627fc7594eb593a2290ca3180bf2eee15bca148eb5075628bc0d88e9b17a93ad63e08eb383762744bbb969b17d216242d585d311a649fca4d8c088f4b16b485487a49d631f143e48d029d5f1a947414ead9d021f3c74241eb8b8657bc57883ad2c9e06c47ef814d03d61eba755c08904513aa63e487c51cfd3a9e1d1877b2c910826a8d86b3128e1c74aac86ab03520e0496793ad0c0219dc10480830451004e2d280129d4b093c62f41eb811207ac33d82289d47150c6384ea197aa066a74ec2d5284d3a6e044811a9d1349fca4d8be892e33a244b8906f04de41a2349c69308d93a4e34f86a3174130de34f86a3186d14ae29585289d23150c72f46938d260db25d3cba70da22ec2744d1b1230609b48444de98f865db24b9ce911b61253e1d1894e8adb) (ReplayFast.packedGroup 6 0x8d41c293fb29ae03840e995a10f251eeeb76961e8e1f02fc1c594092eee29fc75046c388c65022356c23b0d8516aeb509463033615bc2bcc1330f5e2b322b3c0e722ae11dc4f7856f0af2052c49e8548864302fc1c596a124e2066c23b857502660c84b0743538cca0f5455e4209838e08221a5c99d18290c3662288791bb108260e2820884b7392c6dd420984122d4c104825b04f707145c6425b8412071412d85a50efa004c2b281bb0a7a0e041a592cf110e58ec04c830d0ace0eac6c8836d2c5209ec1a94567802615940dd830d259e5f54b7c80a50a7a16b457e8aed02b61a8c2b394bb125e2bbca4288a115e50c3696785a5070258ec04c97d52df2221caa0877d002615942e587e72ab21fe42d583ab1b22574c1b6830d2c5116ae3f3853d02b61a0c894814715e50d2e3be8381002615944a3954106960eac1a982350d2a4c4416a89692e7d0d4e2d685890ba6234c452927f11aa2db4522835316450d2e2d6858915fa174c46988d524fe22941a98af884b70d2c00985650a7a07142d6858904b6174a2a1c75729fd0d2e0e2856b0b5a004c2b2853d0b12174c469927f290a0d2c23dd277167d0d2e46a9283069625a4527434b91a649fc5308b2484b723549418b8b2a222c52104c0130f76082412d95771b92375c29e8db50b12174c46a881308c20d2c62486a310f255ecba98ddc86974a0ca6297771bba36fca9884ab0695096e0098d1d12962d1412d85a90a7a162474085d311aa204c23d92cf014a322c35189b688f7172c4a8425b968a265c7358c7b0d4638fc67b825b1cee5fec47e80a52a7d096e2c48e6b1c7e266463d8cf71caa16ac3878543144508263dd8589002616b4104825b08f61ab44a7853d0ba6234c46a927f114a0d4ca428d54929f355c4a78cb922ae36ac2b7970728c624a461f881325061a8ca88957b2ea6371a4a7c5ad0b12172c24a86d3125a24bc47f88610e1e174c61f977707c11ab66c38dc3290a1d5c44481471256345c402960b253a36e223dc5ad0b1211ec29e81bb0ba62eecb4e88d288f706ec5e5425b841216b43dd858900261ab423b89c5129e14f42e988d311aa49fc4529283092a0d4c65a80e713de096c0a5847b157d253e2d6894f0f3e32e24e2c4770b5a370c6d7853d148a32f407389ef04b6052c621860110f24b3c6ea46ad8b5a16243568dc50a7a06ec2e988d311aa49fc4528353178d1ab60dd8bce841316b43dd85890026252c4e282090a7a174c46988d524fe22941a994851ae50826009894b0f7606ec3568209132f039c8ab89ef048f15bc58c4209968a27142d6858904122c0c4cb892f2a82582c430812d0ba606248488d7d1c76091c69f4b45875602fca3194290ade5a8c99181b0938b16b42c48d871cce14f485494848d5b16b42c489c50a7a1ab24e2c01317e92676a888cf4932f16b42c485cb138a174c469927f04111e7e0738a1c89ff0e9ca62899c86a71dec23086d1256e534424f84ff06a61e7a3ddc9970f76376a58fc77d14bb4b3cac38a5d015e118c4f747bb8026265c6e287bb163d2b360d78a67abb2044251fd3bd1ab51eeeabb85cb0a7a1eec51f89ef01ce287453385552a81299e29e85891b62174c62288d313ce49fca428d5c947f14f451f8a670efa297251fc53d0b1242a451f4a679b62291466089e7181d28761d881b3035a15bc56647bba98a0e2c05f977728c61fc40cd85570ade15d453396a102661eec3d78a1d0222583caec4b1f932e2a024a7c5cb1b5629144a783e1019e14c2522c5891c11265e0098a45163e265c5824b419812575c5e18757224d265e58f96ff0376301c29e8996963f039c8ab89ef0ade2b3458cc5551bcd2c160dd8bf4948b06ec5828b192e1e252c58f8e85148a14f472789e719152c7eb878b1f1682582c7268d8b1cc21d5c00e4b41963e5c3c6c588891a9d2c7e5228b1f2c1614f42d48b41028e52143ab892912564a0c4029511253a31c25a0cc3513ce35ca58fca4513ba2264071955a93bb14f458f89e718e227746154b1f9a66392c71a4b19929634742d4853d0b1206ec356d0a90d592c1e6038bef1c962ee2582cbf52e1e29147378b038b1216b41048929125e4a0c43085d3212254447364ae798c6544471e4acd88ee14c40a5860125360444021819c9533561c54c4abf9b66544461e4a9997aa550252ed2cf015e55041c785a5076211dc30081d50a92271c3558a6e948b0eac05f9463285215bcb6081b101be00544d3c0430235267ea888c768d5b52145e14209934e33ca0f5c6ad1b45054e3e48e24802707ac00981c502a607245b2415383762f84009c99f0b96004c0a9820915361f044e8d67103c526deabd8e4e933f29740a987c103d626dc10481c52b7108260a987c11cea004a0a9c15300260aa400981eb143600ac0a990d1076a17140d881c5041229742e589d109ea1b2452392510fee11f452292370aba147c28e8427265a488c1429181133e02348084a698d463752104c153002607ac0e481c70412369a0a9c1c702a5151e19a8b3e82a7004c0f58a1b001e0ed42e281b1038a29744e8958714d236242a397bd02a62d12534c47d148a2c545348b71171d29a62d688791715228619f88a094bb004c2e2915703d5290e047811a945b013c1144a13ada65cfa009c0130ad5283e5838c0893b73aa47564955973a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x743bf804b04f2071c0e290d10a160e1c15a960f092a02745a386c3067659ba285c01d04f20aa40e281c70b8e012c00985cb0a1625945968b4716ce392c23e8b5e8a1709e400e801300960aa40958e17099f38ac2ce8d28892b502423b90d10296180471c87ae86a7212415d835287b3071c6f943cf8fb2109474681538be6054a13cc04b038e06ec4a58bc482a71b8c357401d8ba20f3c02580130b5a00740a983d904f2071c6ce8d530a7a222424c95411a2612ac09e8d9a84f3012c1e7815307b200742d68013038e06ec0e28d9d1b422f145a3853d259e561c1d894c5025602bc61d97c108c6174c0d689ef11a6033c659884f04f10f663e68c8c82a700741e7804b0026048c24a8e17038a0eac29e83830b5a012c0a98727099e24ac40285430ac2161c1ec850b0eae35aa1ecc141028e06b41ec8d628a87012c267892f10c214f42d685d2899f52146b544958246007402581c516ca11562d292cf298a04ac23b879f015e133c95191590a9229ba00ec5ad079e012c0098543038e06ec0e2801d1b3a5e245e28da5168e11546a994851112051c3ab892b1a262014b05929d1b35115629e8da10b5a04ac6cd8e4b0ba6344c469856724fe1254659401d838a012c1e785430b5a004c35d894b0f8a1f2429e872708aa381c6b688890eae0074695960b1c211c9e59c94851112051c3ab892b165a2014b05929d16bd11562c585ad168a1c9ca42845518611f262b28e191aca2d141cf8e0318b6534495c8a208f8b38546b494851112051c3ab892b1a4e2014b05929d1c191c9e2c590a88d7706ec02583cf0a8616b400989e917b61aec5de94851112051c3ab892b176a2014b05929d17b11aee5f18bdf0b9613fc5cb8a21122e49fc24a895f1749150e3e48ac6893352140a38542879f17441e7804b0f9a1f140dd86bb0932048a35dc7c1154e39d45f14499ae1e12621e7c04b1c5a0f3c02581c703761aec393894517891aee009804b038e06ec35d81c510765c3c5a38d130e5e22246a9483b8376071c0258bc5176a2224af483a717791aee35d8bda8e5f1df4a628a5c8e4f5c3c6d146bbae1e36721e7c1c700960f3c71645d1809638b21e7c5d1079d19a64958805253917460258da32d12048a1e7c04b079e34a40e281bb009622245f08b651ad6012c0958e2b0b3b392c70743cf8026385a091c59d0097071c02587c102460f3c2e889d1009617440918a9c8ba30f3c253804a8a635c7c33443cf8a621744540804b0f820f3c2b5464789ee2f521e7c3ad079e191a2e8c123009617360dd8a0a8a63012c09181bb141d048e0918531126a048c298891d00961f04af1875304ca1b3c2e3877f002617342e890d12812033c536814112e6371466388a9100a579428584a90b06167c6dd434b8ee6099436f966b2bc60ee43bf87270e5e474c1b6823f2c4a0d2a298c1230bd62a02193c6af0dc6510c27482f9124a456c519823e858b051c3ab929c825711dc29880df064e141c0ea835b01721804231812a82471aec02587c10026172c41d955902460b140e295412b721fe458f87711bb65de451f923c8247004c025883b0f8255642e581bb0ba2550409187f925ce0e9c0ae877116822fd241dc7c10b960b9473a883a8b570e2c05f83210b551aee43c804b0f821aec02587c10b965c7c172487990f2012c3e086bb8d76546a43cc04b107706ec4ff47b798322c6a36cc33d2d4916d65d582a1172116a621287d9139a1acc96f4589871602fc47e404b838e012a23cc2a318890d2eb1487b6861b171c1dc965921a108260a3897e80970714104804b05520824025801310760d2c23c853d0b520c3223cc5c707725a8c86885890b962dec61f8dc701be1a94a888dab123e11844f3882d08f20f840528506869708242e380130b9619a41a5853d123a11f436485570b6a291c91b45b58b96171c23e85570cd20ee4b5190d10efe566406f85b5097e50a405c86c30ed223d48ac45b58b8e11f473a853d0b5216d443c92d90d4648da2dac9dd19110d2e00982090b8e2dec1a5847d2ef50d2e1049599002619a448e85890696261c2e9434b91aa236494188ff133e2b9c1a58c791cee39a2025c83b0db2012c96780a5002606ec5e5853d0b522e542c4893d179e1a8c2da493da59e029400981bb179614f42d482090fb2546c34b85890b6b16d42e9404b802606ec41d86d9179614f42d4804a8db306ec1048013075a2c1429e894f127a16a436c8b9e929f004c1048b050a7a172c4a787dd2a8255643fc923e929f004c1048b050b5214f40dd85eb129e14f42d481bb0db1253e2c48ba11726253c5ce493d8fba0f3a47ad3e90f751ffe351869f1911191e2f58381075a1dfc3ee951b2a824b3ca5290310ffe17bc951864706da0c3ca9746698b8e0ee4b51940921a21dfc1c1866920624fa447a483b907624f45a9820903765a841c280bf033611d45e8493d907606ec1048013071624f42b28b2b15ea0ee42e382a90c6e2d547258b4a927b0e2c1048013017e5ddca62819b127a25464d38474927b2ecc5e58bc91c962f4a41dc20900260eb44a592791faa0dfc1d681bb0efe533449e8b7b0b5214f441d85c721a25024b51815f024e2124559493da99a2d1449e483b8b1220ec4f08b01129f52ccb73493d97ea5ddc58348fda812434453f81d1033522963bf83b72cc2) (q (ReplayFast.packedGroup 6 0x129e458913b2c3d0c36253830d0b5628bc15490d101be0ee42e396a3099d15f62be859b12ce13c204ec09d00510c3625385c707724344a0496a3061a0e1c207973322a2004c0af49a18db63632253c6d7094d265e42d801c8daf292400e44a7838e265c25381c7132e1b5c0e38e8b132d267e36a8db4932f265c6d3499d92fe004a4cbc37d0756172c2a1827b2c1649cc20785a31bce06844bf977b0aae5a8c2b2857b132e1dc44ce86db038a267c4c39260933f456c74e499d838a2db24cbc3ab06765e34ab449878eae2cfa4bfc5a31bce16bc0d049519aaa05546d548d5818225449c9479d809634aa1e3c0c30d7a5efc1e3415181c60542267c495097e171c1dc96a3281229fc3ce90d1070e582cb1a84cf2cad181e07187af0c0e268236bc7c103c60e2436b88d492d355142a14945a836393a46ad6710039230e3f891f6899f1dfc89f84cf06d922ee87c90d3043e44aa453c2b307365d1c974487d8f8259ac17248758182045a431c3a1299d217e1b5828a90bb17bc2f992c69057123c1ed425184a221f23a2c6ab20191cbe1ad8f068d973fc40bc90ae8d572a8c2e9468380de4c94ae74677a01e5e4c21790048cdb58fcbe14555801e56f2045c08b010a00a21a5c62f2aae1b2a193c7451cc50b5e0eb88c30f550b161d2882a835353140d441d78b660b120d4c1a903ae251416b41d78cda06a433b81d7064e594c43a8e570f42389c3b897011cc6155cb5b853b23d90c9e2aa866c83af06a433b866d05ae0c9c73d838904ca075c371834a8cef19b40d482d70f821f6473d85551b0228bcb058e632d9e395a2aacb1f05ad0e8e25f954086af5b4c30342d1ad7a1aba0d4cc7f06ae0b5c0d487e72e1e17ac97385a51bce3becaac83d3072204b4399832f1cf6350c1bb82b305a2217467d877b0462092c0c78bfa86af0e8c6c0424386ee217c1218356835331fc1d195412b0e19b40d48a1b01ce15544f741a9835219dc6a141a985ae0e8c2f2866d05524b3c05795410686594caac951b1c4e1aac0d487710ff255d4b63867f2cfa39ecb8091ec8cef373433687c107460aa41a196531cf633ec1498f2b117519b63368dcc835306a40ea86770106218a274c5c51c6d0e8e16b8683074637343cf866c87f7181c1fd43a385ae1794397838f2bba4b3c0579541064e235465d8bcd1b3e0e8c6d680d70db6118445381d5040a020c114867709d25252453c38f2bba367c6d6846119761b6c5e680d70b760e8c96780a51b6e1634a4a84a30f82229ca8d8813293913a63e0951b0d5613a246ac2d70e5e19b60dc8bfa864f39ec16b87d9064d0b5e739866d11aa4d2c16b48d58cda0b5c1a090310b4a1b0c04180f512ca1bb44ab81188ddb1bb40c2816f1f991bb67f9816d21f50b5e336885b05ae31fa22ac9872a190b5e33688d507524b941c18969039227bc22a95410bca0b5c99195d9282e1bb4b21445592d21154336496992d2350a376d6c90dd925a63be866d070623541d4954112fe0b5c1b6822f25ca39ec4b483770cda52943e092e51cf61dec5fd8d81031e54d41d2952492ff19b41c194fc91ab25fc336899712ca0eac1c194fd07a21f0446a8c2718ba305c6418c6518662224b5f8c752942033c7ef48d58cda0e0c4cb83ab29fa25fc4b280f50efa550496782d7015e0db49519159152223549f081d501c6020c6c8807519f60a5c83581871fc5265e5fd8c7f19f6387c3e68e42930f24ac434864092ff4b94336497389561262423c297108d12b62568c2092cb2594b478cfe92d31b4472149658da65c8a336c66d1b991d1629f8df6892750543a243fb8922124c1fd8469005119b61c795dd0cda387a431c3430e3b1794116466d98fe39cc38e86a3054219b473d471d83720aa45fd45e5871e1694431871c86c30d8415cc367057217924afc0e7023122ee16183311b02277c753887c83af1f6445d81d68cdb543c721460f87324a521c6c6d30536471a0f7c38d046a097495683b70efe59840f7866d0c1d2576477954c929f1b4456b493d8b6250da49ac5970fd2177a497c59115ad23fe11882932ad523f650f8a8f29c523d635288f52a2123eeb4f951091eb583448f48d98da62b5a415c6d308c220aa46ac77d2a82138cb9f93e1138d234e25c84d9282a1964ae187730a26562a43cc1f3051921862e28e509077033c08c482b81ae52523e6c5b911f5173e9c182a90b9d1f2619f88da89db164c2764137905604da3e2c35d047658ea39fd75927d91c9e39f82f88b5316a420e470fac56179c39046c3870e581c0998601034116ae51785aa8d770da43df46238fd252921b8c38d0d7e18a41b845d3a40a48d421b900e8ba34c2c17797848b5324442cec65b26020a322c3c38b10910f3e2c88c2c864f546c359895d0b4a10941c7877f07660f3c2d483268acf38cc6d1434b8696578a2a1c279009627d213cc04b038e368c0dd812304f200740258013075a2f842e385892812455cb51962914fe1e7425f8542899f23d411f41238ace048c00e804b055227a2091c04b0ace048c0e381c5168d048e00985670aca007402581230b8e11f426743d980960f622b3c279003a004c09183b90b8e1c3ca0491572d4658a453f815f08ea049c0e3801d0096004c6d1854387721dfc1c0942906da08fc8ad87ba8a1727b453687bb08d90c1e311830684f3) (ReplayFast.packedGroup 6 0x2da13cc9a114dd02de13c80b686df0d640d8427984f22a7413c804b16aa150c4cf95dd0182298c9c98dc706b220ac36689a710c109e60258aa32fca150a05bc997016e2a7405b85ad0382012c2e587f31baa2d542a195dd1492298c939836f1a36311c6d986d104f2357444482b31b8e072466080f51f561ee213cc04b0a86298c6d995dd06ba16b42e5815502560f846de8e091982039c86b40b7809609e455189e5133a159405b897309322ccc4448b3c893314f40258b3f0eae222424c8b2f0ac214da05bc38f2e2e267413c95872a824b3c0e080f5154e02dc2318473164a281419f86ec954f012c2a149e584f22792551c27916a5265e0e28996953f07046af85cd1685265e0e0899704f217346ee4a138efa284a437caff10de2dd254ec5cd1715202e4058b5290df0e04437420d8eae2f0a105c235075e249418a8235075e2494961820d04160c8c12e4a6f997a1b4465a4a0fa6261c6a089c82b0225281636d8dee93b70704025899f038e2d5a4cbc1c1171907ae58081eb175d1e7655b879c92d3049409f4279809625a20e0c1c10096150c0e381bb038a2f4446a8b528383012c13c856b0096150c86885a3038250224c3c33f2a3e53f22e6c04b04f10ca6a40891683d703540688bea83c72aa46a54137831e04da025c5cb0b9a07ac02581e2837f195c194404b930e1f04025838303d617341e883ab037e283a025c1eb0b9a012c690498783d617344ed41eb8b9a1f040f589871d1507ae0e285cd009607ac5024987a86a00723eac98717191e763ce8b268daf01a40ad45cd8dae1f042e585cd153659c436b85cd0faa06fc0258a9e8b9b1f0473a92e50b9a1b5e4cb891d0dad265e0dd81c500962bfa36bc7c10dae59c402596cc8daf012c0e28aaa8097012c4cb804b0f8251da1ecca6d0b0507aebf2801c80971f042e5804b03c60f64172404b83d6012c2e59545153507ae02581ea8d5f29bc6ed4567a61a3f0403981ac883f17cca2f42d18766109425c82d10d5e15bc359841e87b350d400e804b8f82012ca1a967107b1012e02589db0f8251dc54e804b8b96012c4cb82e4809717ac02588d50dad012e2f5804b0acd2a3e2b781a083d7012c0f546d783761b5a4cfc99f151e150c0dd81c710b629245d94a8f8a86267c4058012933f150c4cf88d50bd6071c540499f933e392c29e854309ea06ec0e3885b17a2150c42d858b1016044c6df8cb70fa636a2089d5dd06b24e4c060811294c706ec0e38bd2933f150c42d81c712d23762405c0e710e91ff6060887500ce046a3eec7dd14c62eaa35fc0f5196a32f43fe8cc28b3726844cf43618be617d481541ef8efe0edc4bf966103de132435f83611015123e3e1848e87f7166c1fd4007875e001a252c5b1094921f643e8a9a871b1f2c1c6435387160d4a24cc5b3093120e62c7883889ff52c427f4a6f89ea28fa3e7c7cf267926761c0899c94a35decb2d46ab8a6a1aaa4e8d7912cf9078e0f196ba92ff02ec4e8487f870225fa0a9c5fd02a5048e0918c96809711bc02544cb86f2132a183c56f14a102b6a04887e815700ec1834003815a000c0554a6992720012531c7dd174d2986530903d049a40ca530d15f1f5246e2512c1190dd2046a31ec8e50c791d26317874891671a945344813902622cc5124a5d8e6a38aa527c6a11c5d29163fb826a946749049028471209916d616985b49447298caf1465f8cbe517a510d11d247a13ec91449ffa3c209248c949c9809a046a3d2cdef0db61b4459145378da21e92103c537040d15b66ee8db51bae15b462449739442288c2a1960b05862724b6685cb07da27fc0da85a70b8e03acab48565038e0f840e28b57166e25cc5a54a239492150a510c2c32696272242fcc8718c1126e24d85089093134423f476780de5ba215cc44310bd09863bf83b72cc20e144248385046a030c11d89d104c22abc15c8028847708ec07084690166028a15cc0e505711bae37587670f4d287e9b8975e9417051457f49ff8b461b342a449f58d3e54524f9d30928bd133e2b894ea82ff05fc26741e783ce5a1a4f4c23d051d279e8898505243d278633c867d02c527769808d7493a308d41c295a0922701dc25348178476244a0dac3b5102e55941ea96ef0369272600989c8939b12fc0cd4137826e218a4e4c9c9139a00724e4c9c913a21f04bb349d18a8627364e4885b0ad527260e381bb2d9a29240258bc4935b56ec7e447d598021f545e8427990b609e246cc6a115ad1f763ee86db0daa30123eecbed0da62f9a3e9c5ad1c1114ae107852a8f3b035c0688b6e8daf2f443e98c068a63045ca5c811a891f1a841bd88d885a70b4c14d829317390b4e5e782971729048e00989f2813b5ccc04e40138246071c247879d1936292436b8013003a14c416985428daf012c659448f82461b5c2478f3f19351b5e091879d0dae326a3cec123162d123e09181c7197d0c3614b89ac8247123c18689cd13a2272400981230f3a14c63ee8530824727743e7812293bb012c69349c9939a216c4e449d1891e17ac4e6457d8b8e0ee43bf859b0afa27b2100c2011a51123e4e489971399044e095848f026a06b4b468112939b0c340e38d1893930c340e28b34938f0dec615417f939205fc0b9909e938b5b649f6447388e626de9998d9092cf089c56c975c899f3f4c7fb81691f7d))) (q (ReplayFast.packedGroup 6 0x222435b40ff847e18340e3823f0aca252c21e80490c1a150c31b92e51532179409f855707c21dc46c8801f024e09f411480ff168a04348108fd109f6402a21ec94b047e379c21e85a313c5150e4a5860d009218dc5ea940907c21dc42a1463792960eac1c093ad0c6e2dfc3d1454391de1d2c2a191c8968b3f940b690f08d970e04b8b4603a02605b488c42478d9606140bd8fbc847f252c123823f1b21091e11f82472d8108fe5c38b4501ce02e405787af024e456c11f80e30c0618342ab8a512dda587c5c14b8787560e040cd81a10ade5b040d880df14fe00525c1c60d07c21dc491e4b818336068499181488a7b14f459d4b7fabb22dfa305c5fb08c657643058b7f8b8e18341f0856f25aa1ba45bec7712f05182e1d596c1002a06c22bdc0f9016a0eac3058de6824f0eac1c0857b2d8206c4093801506da15d46f3457b87560e042b7857b2622379a1fdc69707f52dce0e283370ad62d540e181b90782071c2c583210f3e125450e85ad134e1264193804a96e319fc115490f83521fda3c9cb590d9246ba0f6c62b0c621c8205dc38506da1e4c0f680bb121d0cc654d87f7066221ba5b7c21f0e35243e1ad96948ebf030c24893d92fe9114622880472879000617a872513161d7c000890f291224ca5b5c5bf0bc6176a5b4ca91071e4ac49674327819e16dc47f401380260c9a5b3c01319f1259600989648353004c0d448ef802623ba5b0c01317e12d7e009974896b3004c70e4b5780265c6a198c01306612d560099652969f004cb1b4b4d802635e259dc01316752c860098b209697004c60b4b4780262ea25a1c01319f92d060098e20967b004c70f4b39802632aa59bc0131a1d2cce0098d669663004c6ac4b2f8026360a596c0131b092cae0098b72964f004c7054b23802635da58fc0131b6d2c6e0098ce89633004c72c4b178026396a588c01318e92c1e0098e12960b004c6e04b0380263992580c01317b92bf60098bbe95eb004c5db4af380262f32577c0131b9d2bae0098d9295cf004c6134acd80263492563c01316612b160098d36957f004c69e4abd8026345255bc0131a892ace0098d46955f004c5884aab802630ca554c01319012a9e0098b9a9547004c6204a9f802631f254ec01318d92a060098e4494df004c7184a63802635c252dc01316d128a60098b80940b004c66a49eb8026337a4f2c0131975276e0098e7293ab004c5f249bb802634ba4d3c0131c8526860098bfc933f004c6e8492580262ffa471c0131c451f4e0098e7c8d6f004c5c14665802633fa2b6c013190513360098b58888734642b68d4e862b116c105845882ff05fcb9683150716267a1a9c0e911550c560bf972d075e1334af881e5062a058c15e8a5a841715449fa41e58d6e5ce20bfcabd012e0e2c0bf89a115c2082a0bfc17f075e0e2c11a8925017e5cb455e844306a64e940f28ae10c4e57e20bfc665017e2af404b817f08c62d320bfc94b017e05fc3328abd2e5a07fc1d787d307aa238c4dd47d3a5921b665a984c783722bfa187c1b717a109763f794870fd905fe1d781ff0cca2af404b814f0db20e2cb968a292e2e05543f785cb02fe0974b23960484bb199455e8097029e0e2c11a80bf019e00b49d28073158a0c3c29985bd098d05fe0aa838b2e2e0ebc0ff8665157a025c0a786d9017e08d4067972d0f02577c12e836d0442087c15d817f027e51d4263c4c70fa525b62df85e112da177a4d0c6b70415267e11a9737255926762a789d48c0f037c489877f0926052c23183fd0116181c66685830d1627823c1c9eb28111e06313803482c71e043c181628d7b0edca2040c98d7a032229cc5b1095614e420485088a7b004c29e8caa849b2bac124824d205d265e2cc9606800f1944003497380e644ea4aecd2912a327c469945cd8b9a2f4a3a2c013184e3204a808c6c88f35344498880911450a7e14f84791ba5033604d80cc8d57004c6138c8126fe31b22e9c7450d565f342e9486f80261d2c47791f481a7004c0694839802637da405c01316622d3c5c08b8316762dcc3e388388fa7004c5a78b8316c22da45be97710f964a3a3dcccc91922328441c8cd08ddb004c4ae46bf802636022e6cbc5178e519c5ca45cb8b9617343e887c71d0117366e987c31bb5172e73f8e850f96376214fc2a5053e32122d6c01318fd162e0098bfa8adb1f446a4456b8026350a2b0d7f90d421a7c62c453d802614f46c24543821a409a29ecd7112fa359a069d49f16fd034600980d301a2337a24cc01319f50f86009970284f71a8434f8c3a840f004c72b41c780262dfa0e2c0131b9907060098e468377004c6d640b7802639e2025ce7b0027071c009401d819e23fa009c0b70096004c24c85cd038a25cc59a81c1003a168c6f3812d038a06ec2e6804b07c226742b2820704f622244378b3e8a6f01d47d34499838200740e2801310162a02009c0b7002617340e283e1133a159429e8499164a17342c5804b0fa62db224cc01304f717340e0827a87c317342b54013816e012c54080131b4e150c1f08499133e044c6dd89cf0a6e327c0aa8cb88a6f54044e7891724fe526c4a8449987c2070405b87850b961fcc35f81c1009603d42e587850fe6268492b43e18096369c2a19273150203e400980b70f0a0704661856d13b6372441581551b7e273c54f40b7838a) (q (ReplayFast.packedGroup 6 0x11e61e6947d250a152c67643cd887a0f3429b853d02aa12eca3e86f9296228bc2a185cb08f20cd419b8c8e88f346ec2b08cb1194a11e460645618ac2273c64e8c9308f2302a2b0cd0b19ca11e460e4543945e16642e0877d2a8a5cfc5098dfb259d14f6a3e8cf713021f2ca588c150a7a11e466e453d866a0cdc6548789192914de1e68537087a0f3429e84bb0df2150c3e885c128fa0ee40aa84732c9e434406f88612812053429696a30b3228bc300815706860674096805100861ee45748fe68a8751f486880df28121824683453d8a6e14e62cc8adc8a6f51f467943cd879a12fea3e8ce2879b14dc25f84610b1a51f437c80f50b6212ac21e83cd0ef628321e6c3cd0a6f16c421e947d0df250240a095430a6e1b3cb0f87530a724a7445e92831a0e0f3c66b4539a81217041dc96a321a213d425d947d0b2a158429e4537887a50240a090d1019e17041dc96a30b6213d425d947d0df214e429b85430b2a158630393232725150e06785b10a86530466b454382821dfc2d884bb0df222a4402929d0ea6587ca0a8a6d0b82166439b92848a6f550c86880cf28fa14f429b45398a7255bc252453799a214dc662453d8ab2282229bd4c1260a0f3a25fc537097e172229bd47d06b20ec429b95dd19b114de36882d72bba328a25fc0df28fa3424a3e86f90da20b5c66b947d142e32bc3f79587115511f61d885c90b8206c40aa947d1412181c2ac44738b2e1f6c46994e0887b51f465f43cda8fa34221cdcaa903522aba158c7c31c950a762d986692a0508fe6428c8b0f863222104c56118e50706062858a835717ccb6f419ba22a477c0b490c0826717e49aa8ada824f049c4d6818b03063ed2093cfc321ee060484a412390be048c3518a4e82473abc714410d9d262e5c3508be2820f25545ef40ff828a051c5e040d586660acc39a878e818b03141d585c503620534b518fdf01fe1ebc30080d5023503fe07f860d038d03fe1d580c50b8a06c4083838101fe28e40cd80f9029a5a8c7ef96d924f2212a083c3ab018a17140d880ff1472286c06a935681ff0eac1c083d1018a21fc07f88b70c1a1f040838123123a04343c9412391c615b444e87d2821b0a7414a8a9e8213429c0bc8fe0820f041c062860d10fe22dc7ef81090bf6035407f810d123a2d6436490c302f24042086c8e30ada0704a3387d2820f0314306887f116e3f7c08485fb01aa048c07f83ab0b8a5a8c0aa85af097e041c48e8b2d1566273c3e9410796b21b2408340ff818a171423e8fdf070203fc06a85fb012e4ea40cd41079512041c827410981d228145a18b4b28ce27aa07fc0c501fe16bc9ab40ff818a3f7c43f80ff01f250a49d1804d075617140d88995024e043428e87a10212183423e95910ab9049e1d580c50b8a06c423e8fdf10fe0f34b319428821b1e840628109132a171423e88b70c1a04341a08ab10cfe23bc4e8923a824703142e2847d116e21fc3068a9d164e2c64a338a6e821b39d43e089950702031443f80f91fbe03fcb1c85850aea15c445b81550c1a0d040868aab16662cbca338a62821b0e7c73a87c1132a0cbc1d580c50b8a06c40a0847d1fbe22dc0aa860d070223bc11481f30a5609f41b682b10602219c94187450f1602da084ce75018a22dc30687ec81ff03141d585c5036228e49ab40d580860104a1440c581fe252c11f85650c1a03540628b3b1642296c3ab86db0f560b5c4958b2b10d2582c1048ac6818b03541d580ff047e15944a581092c5258b42d381410c1a39d43e08123018a043459c412381aa0eac07f823f0aca252c08496292c5a169c0a0860d14c61d5c4449485137624acb058805253a29ba062ce750f820354062894b047e159430686db2ada2aac44482d715ce582c09340d582120eac07f823f129658a4b1681ab018a18342e386b70ada199414a81c101aa41ba084c0c501fe252c11f856507561834a048109132a0cbc0918665165a15b414a81471dce3ba493c8ab307c2229a091c60d01fe03140848e750f82252c0918a63167255b45554123824608fc2b2814702120eac0d885a7018a18343ab8889290a24ac402929d024e582c4dd956d15cd049e54e956d14dd048e11f8565028e0eac0d885a7281203fc3068665021b1d5c4449485024624acb058805253a2c6a084c3ab2812252c11f860d07022cec45a8132818b252c1d58381021229fc0628a8f036104261d58381079608fc2b2927301fe252c1d5860d070204240939409136e5c741f087710f822d1429e8147026604347e8412787020eac4a58109016a08fc2b280ff0c1a10f4374895700de379c2bd8a29136629c42c28b3b1642049c595839b045e14ec2658341158d10f61c083ab1296042405a823f24e603fc30696c121a215bc6f384731cea1f0429e813307c22df2099c0ff129608fc2b2860d14b62c842a186b70db6582c2f240ff92960eac1c080ff046a042406280b5024e1e8c4d983d50a6d03fe4a5823f0aca0eac3068381132a39d43e08109087a03fc02495d9042e49e4111821d1b2250243d180e912de03ac9d183e10ee2150c0938557267211bc0cb93e9084e29448c69261237a458492f92150c921c0c8c5410983422e042b796a281ff252c11f85650c1a10f402480ff2c1604cc3d1810902be58a43b3860b0d9e2cec35b85e585ae2caa2a1cb3b158e) (ReplayFast.packedGroup 6 0x1d2c2c48a4b23c916263a5847523c915e66fe87c71bfd151e37d925688f31f2c5c6447583862992000c64d00010f6e111821b22e10f5e8e891d7085a3faa1c8c54716a50cd619a8337166d0e3655e8aef163e273c59843218aba27448f542e78352071a160c77b0ef21f4a12cc12f01a9054606282590c0e05441a681a90df229243c94259818a181c0a8834d03521be412c8a9b05ce2d2c5518ae7072a0cdc35583db1056037c0718b590d920b040ea8321214d0b9e06282e7157a1be40d482591536181c0a8834d0756055459889cf163e20ac3c942e787561a8406286f90352096454d860702a20d340aa82e7166e0e4c2c78591158a044c56642e782aa2d3c1bd833704a2200c9bf85911636044c5024251872a08c412889de84b30b9c46a825885cf03143038151069a06a437c8b590d920b9c3f985dd23850b9e0a880c503521be4303834d16b21b240d494090642429c23a8a7f07220b9a190d0d101be0ee42e396a3035204b4084810f0a0e1fdc54d86ec85831be43f985dd16ce03d41c6415187ae518c05f856f02a20c8451796a10af1054637c80c50c0e0544bbb81a90bba1fcc5b9886f068605542ab8a5116ce03d49314151a4e603140d486f90efe0ee40a894090b120e2c05f8479029a28bc55a82c12bd905462f7815128120f5c1c580bf029629f223cc47907ad17be06281a90df257b493981a90df22b042f78607ab3209622fcc1f315f5179687a8feb02ea47722d7c3690649166e3bf85cb005d15ee33b9793087610c49104569942a06e4532450d8892246213cc50d04f2375a2b1c57110011586a788a928a871e6456e943c8a7b0ecc35d43718b2e0dc229bc5bb1bd1082e1058008834f0e842dc80d7034e1b6cb42450f99c61b44684450d84f2166c661450b81ae209c43145098ae63c02265c5730ce112fe6d886d5197d11ae11b80b1014611ac57244938372374a00ec01d03723002210d58b08d900765c289db084200741d88688803b2e144ed8421003a361c0a38335170a550ca3e83bb296213d43b88d011cba3a04642960b0ef61d5c6a483431ea2229a210c9db003a13d41dd8e5d0256582c6c384211a923a042e588888843502453f847521a2037c1dc877f0b8216649c9850a803b276c00e84bb09ea0eeca3e85c108420ec450885c9029612fc3bf849307fa550c2cc849508fa160c6a48a6d04ca1f047258e7e897f0ec43c486891a92172c7258e828843007429d8d8708421704a3e8e811a020ee42cc94b105525a8c6428e7f0d8608c42c784cb1a9100763d085b313b651f400e8d8719960b5a00ec9db28fa3404a588c850f420eec1d886890b9239242e5801c8953165c4d7449f870e3f144cb90d10dd250221a6c34d15460a6c5a54479809e11d21d5c1a9016d0e463e081a914322a6a12cc1a904b20e443e180b6872306a43e787d284b309641d581a90df20e44073849f08f11296573856d16222224555449f8fda3b041e88217284911e64af83918df206a43f686f9072109660d486f90bba1fcc12c839192ca0e4212cc6f903521fcc2ee80e7076a06a40e484a1143a06b412c93930182299a12cc6f904b111ce3f6952c872303d492b438da38e0d345a5856d071a2a8a1a6c297054227921a3d23324ce10bc93542778c02046a12ccb590d9249420e9c6d3128902b651f86af1b9100860628d951072008486880df0b820ee4b5194090efe51f437c80ad02aa052c24984630b3204ac300847d07fa06742c1804314da11b4b0f85fd25ea0c6c54a40ad9ac20cd401083b9107251f42e086f908e620e41fd83950536008486880cf1bfa37ac3e883750daa4d8c43d884f04b252c4629402190720fec254829b004237fc3e580ad1ac20cd46f8860f068e4efa056c83903a6165c056814d04ed0d2693f949b1bd509deac3834c83a712a46ff87cb1072031437c87ef142e127c6f5402190720fec2548395053602b4a3e86f9076205540a585c90e62033c0108ded1bea16c40e98c5704b2214c4288845110226ac6f18a170f82277c19b87891a45074ea588838804320e41d885c9019e11dc0aa83fb053603143e582771bca16ccb418021058e24c41a48c4d10124d8c0e988d084ef1f2c41c83b10b92033c1fd83950b6e4a3c47f827702aa52c409595450f12313c62a8c511c96307a13bd4b1189502b66ff84a908f220e42e081af019e06c41c88deb251e377c41c83fb0b8206c41c883b1095237ac23c84a5035e0d8c37c80ad2692031450b87ef019e29542db8277126223fc010880906920f14876898505e630ba254c0c51b29129641c80c507f60a6c6ca44a1a2ae15bca3143938d420dec1c982a1066a200a24fc3fb018a127c2db84a11b2e363c34f94bb296230e2250cddf07f627c46fe449f9b32378c4f88e0088f31f2c6ff443dac562a5a1fdc0c5079b51f41e68ced097e10f41fd847928fa3424250947d14aa24b4403892b100a16dc3688cf3199e14fc20484a5093e033c2b489c112350feea3e8cbf08f214dc250947d0a7a33cc66787c10fb60fec68344a18b821d421fdd47d0b82338c2d8859328120504868877f0a7e10241fd850f0a121d4c254961f0b06143453643fb86ea51f42e08ce30b26434406783b92d4622f44609283100e0f3c2508cd708be158c48183fb0f1914f62e085930bbd14de1e6947d19d9)))) (q (q (ReplayFast.packedGroup 6 0x2c1c55f95110566245c93f87fb0f520c0436788788583222447d8acc8323039c868947d16ae054405381a9058227bc0a081c901f206945598b03165a238c159856d0d4a544448b87fb06060d541808759049607cc0c8874f01b23b243048ec486db2af45828767133d0d1e0d4887d0232072407390d113de51f40d4808f0f3e00847e083492f5a088c2ad83e10ee20d1a1a4c7f116aa0f848fb433b88b22904010432b94760082170d30b2b0502663c281c70132029c37c809d056b173c0d6c1a50381027697881c68133026493b85f081330ad41c4877d01321ab404e9505074502763be809908220e24b0781c706761694aa085cf2d8a1f1204cc3b1056a1df404c954105c22da204cd5870efa0e24b0783b1013a06cc0d6856f08c602640d0409daf1a0272163c3e700410946350825084ef12ac49e426193ae1c82010c0211bfe09dc1308d9484ef03145ae402190720084a3d8d9480432d7441c82c70fbe37e40108276858f09dc5ae8839004237e447e896c84fb16fc3f188e684c3098441c8b5d04ee51f4667827d1bbe37aca4d8929250620e413b8b5d004237e455d8dfd1492044c546427d907209dc5ae80211bf22aec6fe947d199e0984a588c532a220d2448b427783862d6a130c8390f421f042bc859716262d72100c66d0655056610b8219058e117413b815902c60fdc100831700ea4bfc50d815906be15d418b807525f6067a0acc159040214e416341998e36098c5c24159862e086410b82c708b60804290852508ba01d413b92ff03320fcc3eb8159029a0c241ea881682b30c5c03a815914864dc407d81c68333066410c8217058e080422e831700ea09dc97f8261065e09f40628a1b07ea3c7cb48958726ae202c563812f16550a0e236868f13d109f6108831700ea4bec0ac827d285217c213ed7d5071629c416c96048333080410c8217058e116c2928277062e01d497f82610352455c97e815902360464966828304fa0db40cc83812da622e438d89db0fe617742a342c7842e086416393010af50c7e19c928707fd0b1e5ae831700ea09dc97f82010b8a0b1c942915709990b1e062928503862baa13bc2170402086418b80752de2198c330857b058e17142948571018a05342e285db15d6070c13b84cc858f056409485290b7a20e2130c201062e0b1c10b8260858f170c03a964f0a5604a40ac426184c20c5c03a83b70efe0b1c0ac9661063e046400f8387081e5f544e6431f862e0b1c10085c304324b3499685270af6116c5ae42c784c20c5c10085c3068208648ab90d1259a587c293857b08b64a1457581c30999098610085c30efe0c5c13083ad2c5e2764163915721a2071c966827d293e587c1e4831e858f0c5c1d6962f0efe01d497e92fb02b20b1c966827d1d6a12e2163c119038e4d5c6f385870b465f52130c317068508069758219042e116c1008839250a2d7211ac3b72a11080610c82170af504de2cc88cd033e4ce403387b481af035c13088ef01da566c5328d3301ae1f041308d391a9e23bc2cc80c51df6177ca898a151936169c4cd84ab046a051409b8d2881af09846a788ef04021fac1638a15290e3f642cc8efb13965d0402495131a66326c07b8bd51336035c83142c7818a08061008475166908064778a6504c215a4a3e8c9b01da52c46998d5118561b6ca4d85b705260b1c49480cf25061ed4aee820084c309841c98b35018a06dc50a439384c2031450a8d491a9e23bca3d94b110b6354433887c30cd10986532826103722852130c44314ca35246a78d390b1e23bc2cc846b1a5249cc61583931a2205544cd826108fa070c59a446b91de29946a48d4f0386292c4a883fa84c309846a78d4911de17040628a650386292c1fd88e712b909866a887ef04c2031450a42619a9e352469c853b028a34cc0c785b309561f0ca7c8637125224ac5158805093508d6477893b142a06dc42d8a4a83df352473f87351cb902ee4bf877f076e5984264823503de09841c288a508d61c0c05d460f814e1eac3c28a2f0b56582c52885570bf21fc41f0877105ca499a2fcc387145e1dfca0483b90f46566453f96290ed227348ac86910f750d5611783550462199418083b50bf115b62c88b571006183c352856c8f574f0c0e347a3a81201bc86840d181a2162a053c0b705ce029c9e140a181420db23c9c5c51efd0c160eb886b06090e0e0478a430cfe046438f872101ce038c2428ace852b0c2429940a793b61e4c05b87a313b606a40e38941128e0e0ca4697e522aa2a9c57a8afd16022d1c1188295014e0ddca8d95592a820acc19986970e6604b440a47a3875606dc0e347938fce02da15cc3b705711e3e04f88708f170d9c9e2476791122cc22cec59d01b51d1674094991b0d1cc604494388e075ac408c46fba49e495437f91b48da74c2498546bb8112272235bc70522591abe60487c3180d1a5684d816d1f7919662fb8f208c1b1f3c4ed40e1ae1a261c19f81ff0352183493b83a907961a549f9835d21ae548407086590d56089c56c81f1029e508a355c7150fd919de2cb81a88ce30de44e346698f0a34cc2468d290da224ba306c33f0c1918de48094f8849b093481c42bf946e0afc0ad460d875e4e641ad81ff0649182e3518e2a8c131c4c36446078caa2f5a2cdc77d0b3517be324946e88f32e1423c8b528b13) (q (ReplayFast.packedGroup 6 0x4f0a295c3b30b5d142e2dc850a859f531416745298f5a1aaa293c59113e910f69fe843c8a4b0e1c4e64523811e2dc21a9c35314010b463ec82d0831b0a5c0c6405d80ba17ba1e6c3cd02a1143e38887808133231404c44fba63e06a2266d4d3035112ae291872c88a318ac22844a9895202621fdc3fb02a1129631181a889432aec0d44335866a5f6224dce2d0f8e38aa247c599119a010c94d448b92325f8c1f041eb8f3a07aa0c5c18b0bc90b4e16985b5174511d62a2802088ab35249b28c4288232404a9a439d8366276a181c7f50fe21be418143338b6e2752188c31109f613e487842c18492187c13682ab10b2215c47886f30bd909e6871831109fa469a121c2790386075e2088b84834f1a4c2c1413d827a11d42b2413da8f61664a439463034e1f0477d885b05e21dc42dd877b018a05741ce8143031e04b416084550916335c60d8ce308c2090c09e8ced03ae12ac45f4243873a050c0c78c9b056619041998867048643c2245c77b0286063c43b8c6927d634cc19988a688ab16ec6798e3b1052218a160c18f0eae31dc6798e3b10c6208c75393eb1a7d069ea3d82f10ee203140ae814305823bec89c875719e6069c71d42c190b61664a31947b05e21dc4a4383bb0fd21fac3648455091604f49a5848f249e126c160448f8eae31dc73689a5091e33ca24dcb490c15122e73f8c851c4a23ec73344558d920bc43b8848b08aa1234927448b8eae526463b8e171cda34fc1bd89cf0a6e394c42a8cf288eb06dc27a948708ea5214444892b100a075c2354475934611d40db8ae288eb11d4245407f80fe0082245c1b728f62e3223ec58d102511d62b296ad104a20144348a6b03ae06dca43846b966a04f45ba4107821a041a231c7cd150111762f1854280f3198c03c85bd25d9116e12b86c688b31ba4568444396a6105e19b8b3488231e946f786d5165105a60448083005104ce034968d2862056a093c12702d204ca204d3e108d90fde45c846d013e04420e9c1d3030e05c47e641d3a24605b480f4175813e045a0b5cccb03a6143a093c12714ee05ac0ba8fb6868f05d4565910283170d1c0c58c1287af0f5c01043f5803e006407b43f383521fa41e943e78fd217821f0c5d308ba00821eacbd10f9630220b4c16902ee05cc7dd43939a920cdc6e94389a02605e4862436d9fba0d560bc90a4869312c42784347a01a05dc7e340998352026219ac6770b2e0262160cb49188a1fa464441b38df21f04a4f81c7035206cc54d429985321c3435b4299a1da1c04874428182ba2d8487542278c624da20e4d2eb28be0a220d1c59f034506ce3e09477036506d6204802083671be43e0949f038e06a430680b683230ebcb85416388a215fc20240eba16205e47fa40c783f6283a056c7152276050202fc7d516f500b607080c7005a17043d5402d80be00b4241848b076a06cc0d889ed0dd22a8202fc02d0906122c02f80210b8a02b433a841701d502b635a80ad0531031e0d28226805b03140b180c7005a017c01088650391058e01680c7036a1be40c88162818f031c50d4227927607020b1c30302c5072689d96b325d906d62e388b11499058e160834881d7017c01080eb199a286a075c041143500b602f80210cfe00b46738a1a815b058cba6402d80be008433f871b2c2a1be407082670ee215940c881b50b2a579c5008285005a0e443ea8334805b017c0108191036a1654af386f90cfe585438d877104ce03ac074828505022b64113802d0392055c19a81c301590cd692791ef22ea184c9bd91da83930ed43b441b5804258543b881c907c2479a0c8c05f004219fc38d86e50dc21c84b0a80c506861504bd685c107d9017e213805f03221654af38343066a06d4b058558836b064402f85952bce06d41a143359412064602f819101d606b4207834280bf017c0c880e901d607242ca95e70a92055a0e4cb732de6032635f83330ad5017e37c805f014e1e1407081c9032203ac2138091267203240238491066a575410d871714b24aa416091e880bf0644075842701c2017c19ad31313b9017e2ca85c10392064421380e1076a06c42ef935900be011c24887172ba90a3e5c58b8d0f8e2d4a0e4c19101d6109c37c833503920f5ca1d93130a5a0a3c38f4335940e17042ca83350bbd072607480eb01c20ed40e380a726ae1e14243804d0902218401480c512060b040e443358df20cd40538785018a1fc219ac427032203ac147931307ae1f0401783b50b82165414381b104d223343eb81290a990a3e0758427076a0a3ca1d85670da61c6c2e2835d0d7206c41e5884329f61fc2181c785014d0b06053878510f90a3e7f5966523ad06461da85c9032107261f088c2832303843c981910aca109c2d486f9014e1e1443e90d10f0a0f843b887f1246610244d341918f26109c2d480e10e56071c979856507c21dc44d38409210204148d3414188b615ec01040e78e4a02aa070d47d028203840e480e721a21dc41f08119011e156c009923c8283039ca3e83470f3e51f40a880a70392039c8688141133e5b541b64141a8fa06a443e947d066a0544053837501ce07248688875094212940c880e721a251f40e484a1094a054443a8335014e2d5c1da81b30b4e27bc0a082c1166e2ccc5a68e4b2a222c8c48b927f0f521b3cb21828f02be0d749d642c18582) (ReplayFast.packedGroup 6 0x48ebf1930b3026145a081c103200a3f6c9a19012820710b43ac959522f103ee316846f000a0b1c31586270c5217cc08183dd08de0b1c52380fb02460924096cfdd085a4682091c46f148e253410487b10aca06d403f900481f70bbc98596f901f5040e8d79011061a5f8c177930b0f62421cb7c810314d22c3a086c10d0c4e04b433e85f3024618a431383350ffe02fc608410d8cfa189c111812d021a149c09e466d8be6174209ec1a9027a0c32086c62d000a0434096867d058e088c31586270c521ec434c830d0d3611c434f86a30cda1bbc3708735017e31ca39ac193127d1bbe69d94c518451b863b482cd085a3ee234cc67d0a4f088c2f9852686570e2437f836c821b0f74086412384461744186410d825a18ac313867b0cfa048c08685cb0fde0cac09e86a30d3e52c4644432b84465f8c370410d8446189c33e810d2fc60c36911842d2021043633d812d02460cac1a183b3061a11bc34f810d1bb119b67d7842d20910436a5881b902190cae313867b073a1fdc928813d8d3e02da091c67d018a0cfc0ae81230ab6004c5b09112824704b4062833f02ba17dc2f9877308de19f41638219044618b431586270c5219ec4dc97e30cda52c442a8bef0ab22b0c1958c37027a048a336c5f70be61dcc2fa86110dde1a6c00286fb039a1c940b086a30d32572c41788df0c9a19148c14161a22e05b4808412d844618ac314867b0cfa17dc4ed8161025a3a7c1a0869b03de164c3d8866c825b19f4163812c861b16fc2fa85f32ffa5024baa87be825b19ec0968dd313b603e400e830c825b276c315862902591af601986bd285919b64ed833f2a52500c3a285c48c0b07bc34d452785de0462252c66d201a45f41248aad19a609b491c943b2105058633e82c70cf6276c31586290cfa17cc20e812d8f62397206ac59928c6058418686f90b1a113c96a80c5014a04b429380d52c1649dc7378e6d06f6263c3e189a517ea04f4252452798f6318c62d8b9918f20fce2939491120d04b62cc8de728c61fa46f08e9f07e618bc363860505b6178206ac30d0b1a1be40b0859928c61b2406a80f5133239b44c791c1052e33ca06ac59928c60c342c680d5089e379c09680c510aa25ac77d894b065e1f04736837b1a7e263c4d2899b29be2fd4252c94f1add03562cc844f1bce04b418680c50b1a058470d8e3f1a822fdc35187cd06ee33dc42a84a51296395473880d51afd113e2278dc48b1b113c42d8dc4889f0c3437c81610b320eec2c680c12a8a046c3f784c10a1226c4971844f0ab1163670b830d0b32518c2c68c772a9238ea2c6c1611cdd03562c680d4861b399c0b08599061a371473787eb2bce0e041e88bf5074e04f46be430d8f4a1f04186859928c631dc7368735131a2924467874f1c2e0294afa88f519e51cd61868e6d1cce1e7c3ce859928c631dc0708cf31c760a4c39a47a593061e723c9c71f12e60cea3c0c08f2df90c3673384a10f39058e315816284a319d42b041618f020584a3d879d1b89058686880cf093e51ecaa1859928c637144c6879307f60e5414d816126c621ec42787a518ee0e5414d830d04a238f23d2cd2d061a30923cfc0ed1cdd1e760dc8bf48f271f44736478181da399a3bdc1b917d11da685c82cd244d1d9e96786c88eb310b4912474f8b321b0a39ac3750f8e2a92396ce4b1a310fc61f885510ce51c9e99792eb06491b4e216910a8d37489c80a842d24150cae34d832b292e1b4a21cc43920211c0e35a8dd88e031e44a2a46e1a04a48c4216921c8db7297470846d38d361b4a050c0a10b051b4e3699009203a10a480046d38da6484c21891fe8da710dc216922e8d6f0014bf0803f1ff51ad66d186a518891ab6b34904287f317d41fc846c84f7376413d86ad18851a5634a817902ca3f2a356c6a111663892200c44127ae0c7c20046aba46e488c8ec91168d2748fc90784372031126e24d8da28d2319542e846778092046a33ad3fd0216046a22cc10f08b119b62dc91aa8cd30e744ed8b590d920d348e14665a502526a331d1df23a210ac8eb46619342050c597464190b602fc4e94637939e2bf2311c605288a599a253c913113e129a309c42b2491183680c842d2455182e34181188c1303140ae41d5a7261ff40ea45ef86b250922f6d5e9016d1776a1497fb027d064619f81ff032113f651089e709fa13e488545d383da3fa22e7c1051f65171e8419085085e41fa2e2d20d245210b480b44a98e4e12a22ddc04d067516e67ee8437233916de465841281e3025c9d28a1b01e116d607980f100de602a2d7c207058e2cf22d4c00d287906ce0d981a90fee45122d3c9190b47244408c45878b7e53ea2bdc18702e23f4229cc1b70a7115e65b28b150d4a2e2a2bac401067515be9118429240d118e5a08463134115b60e2847d8372162a010c2c7004211f444b44aba8120994af190d109560f622b3c047063d06f65328a15037a292a2b0d227241610a491d45478b263b322a2c42b2415150e264886c884f15843394081884e02022a0c42728d914fe21393608827109c209443f884e4e52010c43f004110de21b8020887310e40104435886a008203ec07d004114ee29f8020886710cc010443188620082217c42f004110b62168020885710ac010442988520082205c40b004110ee21d802083934c240e445398382))) (q (ReplayFast.packedGroup 6 0x4c5c28d919c831701f4315867d007102a62938fda8073464c8ce9167234210a403288850eea46ac49990e505e246d428f9630802b03ec316800500fa18ac31386290cf619f42f986110492089406d818b105e1bcca07801501f202a401c8249031620bc37981cd22e2511c8eb41cd81f209240c5883311e620bc47b86f3039a511c8fc9227244a0b2402e86ff111e506483f8d49209211bc9b282ea839b03e48c2917923060b2436e86ff20d235240f393ec815317cc06d92bb285a1eb43d0826703ba45c48c29179230e192c392875d0eb60bc417b84f5137e436200ac6110c52189c315807d0c5a0014124818b10664e04417940f0de617cc33e822501b603ec33d801503d60a9c01cc267138a25c200ac6110c52189c315807d0c5a0014124818b10664e0440c882f281e1bcc2f9867d044a036c07d867b011207ac1538971021e00540e683da802b0ef4157816f02f61bfc9379119218a482401c84710152024c00a42a785561bfc9129447230507ae95d942d0f5a1e8413382a703ba0ef48b841dda88e48a48eb922705ea1934a0e418b8a36076c08fd7ff23a103ee316800500fa18ac31386290cf619f42f9811f01f2062c11280db01f649449079189236e48ac28d824900ca20bc41886f303ba495a07dc5f30cfa047c03e862d0316089406d80f9000a18ac31386290cf60e748a683d30b7220bc41986f3270207ac8f091af2302488c1df8065288e03ec152c267285a492a0f5c1eb0e161bf48b391a103ba46c20f5c1eb287e46ca0f5c24905560abc13383bf285a45c40e6c26f23c5062e08f80f90c5a001403e862b0c4e18a433d867d0c22086c98086b709e61a6c186817f025a20cc3c3870b049223cc9c082af155a1a9c1df82670d0a50b48f1411f8c56189c314867b0cfa034c8a6811f04364c0434d830d02fe1e1c096870b1cfd04b6096919c82ff1834907411f80fa189c314867b0cfa45340e6817f0cfa19ec03e81cd070a189c314914d0c5a001431585f50be616fc08f82a50316036c2dc882f0de60f04a169623097203ccaf589711832511c8d0418b8cf61af403e867d03d64f1c9e5818a83d719ec2df86270c52453403e862d0c5619f42fa85f309e61a6c186882f0f0e1bcc1e0942d2c4623a425c80f303d65f5c0ab9078854b46048c287871bb239fc15291668b73146c8e89207233a482c3858249077e0b2422a451b807e572c4ff93972366092492644f3800a1adc34d939707ad0f06133914d288e13cc8eb92230782489a279c0db15a5073631680050c5618a42f98611241e4624bfb803f03be20bc37981cd0d7a13cca168267288e48ac06d93cb0d2513ce53d826524ae03cc02e908e839b1bcc314925b0c4e49443168005039a17cc30888e124ae1924342805d11be423c39282ef24ba48acacf8b5087830f0440844bd93b616b435080b6894b4b4c8fd43ef850a50b21c2c67b170a0e143e8811f16a50e163138629229a2e2a1a3c7ad2575082649982f50c9a1c947d0417f87a6172a091c4f726b1047e03e83d2821b1cac86887b5127e1fba080c24919a503ee38297b280fb0e1410c82230c5a18ac313867b0cfa001435b80fb061a439c41786f300f903ee0808123044618ac8a980fb1ff642d40b3910281f704048a98407024614d4313867d0be6047c07d86ab02ce430a07dc2190202454c08f81230c5a088c31586b7000a0e14314867d0c22439c1248837111601fc07d83ef0976156428d810d098a0822086d0a3212e264c86440fb821a03ec0e3413d80b2015c86c411f8202048c31682230c561adc00283850c4e18a480890151f723f1c87382cd098a047c098c835103a04c2080c62d044618ac35b8005070a086431386290cf619f42fb861107ba0d1c0bf81012022403487384bd106e222c1f7810d01f6276c0e386ff202650ec09e4101868e0f7421b917d246e439c41786f32b2a48e4a1d908302021d34a0884a505e21934385923d27721a4a1a3c3dd2406481c7fd917721ce092441786f32b2a4824a1d907d2822193423a920d05f60d1a1eec3dd24063fec21891f887bb0f7421b842d243d0f7680284292019048e091862d000a0e14111862b0d6e19f4313830d21ce20bc37983dc861b0c3490343dd870a0864111862b0cf619f403ec3dd0cfa19ec313862d044618ac35b8005070a086403e852700fe565426e942d04ce07e40fa864d05e213cc2e24527a2ee10b48bc44f38bee565426e942d2772099ca23922324561c2c55644dd8eb248221eecffb200a3f6c08181dda88e099ca1641238cfa0f748a9862d044618ac35b8005070a0864313867b0cfa17cc091846f09220bbcbf1930b279607742f9861113b6157425d84dd054617440e344dda6ba20dc44583ef1ff645dc88189932419077600c804903ba032c09f80c112360d040b0813d04922bb40dc8b08824719f433d8627024608fe3bf877d005e577c32e823e824719f42fa85f302450f7626e85990ab90e16111862b0cfa46742dc91ab1fba04b48a984f286e31f740db81d68413059c88d417fa02a10dc91d413d80fe173c7ee40fb821a11bc10c82230c5a189c33d867d000a03ec12095df2b9620bc37983710b3204f41048103285a2b840bf837f070a0d0a104c5f50be65f8c98585bd002e11b428b85da827b18ac2fa85f30b7246ac7ee842d2342) (q (ReplayFast.packedGroup 6 0x71c0a889db2c1603aa132d4090f46034429c81c701c2593c0a889db01d60b9cb6d87e104ca0be4b188383264629fc49093bb05dd0be63f095e285ef1aecbd842f581c2593c868940901be0c2428f876f1d550bbe2be84ee84cb434406f87e104ca50240a68af10bf605a433d873104510a66007800d0082141a115c35d1351069e0b78fea825f1abc60040d3844a08ac027954a813b027407c80d3259e0274a8d88b9018a03e41c083d1075203cc1d383d32d6e4b9417785a5084655049ba862f05ea138c98c82db150a5c44ba0872927f204bc2de82990aca069c07c80f32f0606dc3a295d70fba0a8c87642f5813a1782177c09d2a3616941c084230c5e03e40628241293e251c36086b11fb2521ca3d88d707be082405a83d32a6e5adc1d385b511720f9c14cc0f909c64c6416d94072aea1ca497f85bd000a159497682ee834f088c0d381b70fb9069e14c81a701fe44ca14cc7452bae0a6489a42ef81ea06dcaeb87dd220e443483090dd0dea43b204ec7e901f2031404e42e18f064342168cb25079a340215ed245241610d491d42b594c20f8c62f41bf855606fc34042ab802a4b02135d7050e921c820eec1ad002a0edc96082ab09c906b600a888281d303a428341498c32076a095d19d086a46b2068c1ad0f5604ac06889db02a20ad40e340d1876203143d58a1d08ee037c06886c312f6052c0a440d1818a05540ee878501a21d2c17287f104c323bc528855724c907760ee80f90f560ec42f641dd838e128405b41a98182290a097c38f0b4a1ae47f740d184c25b6c06885eb03ba06a43c288ef0e96155c528847d15e62c7c5828abd028a04bc8928647219508064b9860728bd054e08c82d90f25034637c80a7075609ac43980b70766054c0e381dd0352109416886e701e6034417082ef0e421ae435982f906d20af426c85770a06155c10042ef883a154c2e342e18e22546a135c1a9077617c20eec6f903ba029c13587d9016d07760ee8261838a06a423e420f82360b641f041ddadb617ac0d487850b860774aa3873d0f820e340dc8bef0c6e2bd20eec1a90f0a23bc3a593af038e2dcc0ee83430642465c170907b093209b4138917323e64b2c10781150f0219fc060826085c315541fa813f2d8642c40b290fc83bb06a43c288ef0e964ebc0e3826b16c61c5437181dd0aaa0fd409f939304a2023c52186012bf21064130d3f5067509462ae943b04a107763b581c70b86046408b808f01060224057814f05c106a607581c703860772075d40901d6578c0d480c504c22dcc177855714a223bc3a5975523d5098613286df01c20ee40aa8743145e00541a1826083bb03140e240eb818a2dcc0d4940921a21e8c0ee810f0dd20bbc30088ef0e96052c1a180ea83bb235408d82f50ede288c0ee82f71486042a0eed0d101be50240ee8e8f094d0bde08d90d101be1e8c17b42f58236434406f87a328124cbc3d682f505ef06a4292808f11de1d2c2ae856085eb3c14bcd8d1e85e716ec08d42ef8b5612542fc42eb802a249a155c6512891069e4a1925c814302840d34099838e51ec5c68b6d08f60abc0a182ab16ca118404c850b164902660e38fd9014a23ac1d48b8501320fcc5c542af818a2bfa155c2ab16da071ca3d8a5f17190aae0e3947b11d64d9a153c1b916a509e6188827882270304aee81132726046c1ac86cd008619ba152c59906ca0d7c337819e853f1ab462f427586762a140a042098c66116a0fac56f246d07ae32881e7802a1a020efc48706ad0776a1d818a839b0164a09959483171c6c13189da82e700c404040fba40e4904215922281af1bfc096407d95be46aa030c4711d4900e61368aac802b01f4316862b0c4e18a433d867d000a03ec00a821b260204b434d830d07ae0b2401c88e100ba1bfc6a483352fae49e43f740398c5a0014314862b0cfa0054980821b0d3601f41eb82c90c4e0c34096824901f619ec01c85c50f5a017437f89db0fc60ef422a405d89ba404a01cc62d000a18a4315867d002a4c0410d869b00fa0f5c16484f3106a2414313830d025a09241ee80fb0cf618443a9872500721cec39c84bb0f0a035c2ae97d70baa0fbc3df40398e4a0b2439d873909761e1406b855d26ca1f8c14f8614802b03ec316800500fa18ac31386290cf619f42f9801523c2481c9269181007e4e5c41786f30072036c1779011210e4e6c02e8347249d00e603e8627002a4784314924d0c5a00143159207007e4e5c41786f3230219ec33e922300ca511c01c93d10549005607d807d0c5219ec00a806125761eb43d081732326459c8d991a1236a019410441738cf60184a16826725761e8407d87ad0c5a001403e862b0c5219f42f9861101b65f8c98593c70d6e13d402a8173031620f442093170f7a077c0e691e521ea479c326872505fe1d820b9d1711fb605cc86c418b83ea07e432691e705e64472030c0150c5a001403e862b0c5219f42f986110316036c17797e3278e1adc27a8061023e077402e907921123ffc82f41dda2e246147ed918321b210dc8be93cb230e191417b898a80bb017480991e3273610dc92a93cb2471047e8bb920900ba41f2030c83d262e077c08f883d262e077c0e691e522e23fac8f1907921ea10dc342827500c247749e591e6839b0b240c29014831718b4002807d0c56189c314818b107a) (ReplayFast.packedGroup 6 0x14c40038539017e071a01ac007046e14e40e380b12549008e07580070a72071c05d8034800f14e417380b70a72071c053802701a20b9c075894b10b61b24003815d0095001e29c82e7004e03ac0118efb0fda14e40e380eb10b6008c1d48007015e022c44c859f095a0394141408b8a72071c0758023000e0b9c42d83a9284e022c6f394af01920d0447740c98a720b9c01386c9014e4932045c0eb0a72071c0ca802705ce216c36480a70a72071c861817d02f248dc808808f0ab9001e0758539038e008c77d885b28525fec96a85850116269c2c280a7000e0322045c0a7004e0e74045878c8193247c41694e51679001e00385ae81170dec2d64007804e15cc2e1853905ce1b24011894b000e022c06487ad031503262b880d10a72071c18385330892046a045c0d10a72071c9ea8a790242150c0458110814f009c29c82e70979012e0688b61222d00d61d482e7004e11ca011c5ad0046009c4ed82970931008e24c80230a72071c42d85ad004e276c06882e708c6008c29c81c710b616b44d3837b004e0e744ed86d5115a2cf2011c5ad02a2009c1ce89db0a72071c1738dd9069a279448786a12386217452b81ba800f03ac003821900460eb4a13402381d6001c10c80c880271a74350935c800f008c11181b3002a009c29c81c70046023c34086510bfa0aac111800701a2063c2ad8013009600d4053852a809703445b0815d21ee012c5b940078046009c4ed80d10a720b9c0e38007002a088c0478681055617f43288655035604240d9818f16c205742ad801322421bfc89141b3804e14e417381b28213009c29c82e70212063c0d9c7ed07a603aa0c7c0270a72071c2d087a7121d0426068815d0ab6063a003c023000e00d60138539038e0054111808f037d001e011802701a214e417381c7000e1fb448783b3002a088c047892705561e9c0844007806a008c0138539038e0054111808f0d020aac0034035ae1a009c29c81c705ce19a44ed834d018200d20c7c58104f22d32084c325014f0aec36b40358a72071c013839d121e41045b9919b13b60b9c00a833d043e1bb40d985ad049e470c0d586c50d02119c9a24023804e276c0688539038e0b9c05380350046126442d8381043e0cfc1a0864116b21b2410389a1073607145978ab70cc2063c1d081091e720acc1bb90eb0242211c9ea80a50bb9081e29c81c710b60d0419f8779004e0e74068858b0b5a15ac35f8671167a063c11883292a21071601389db0a720b9c1cd82971685008e01a80270a720b9c10380230cd214e42bf81c68047029c0e28627043e008a0e2c539038e02fc10f825e806b029c01a821f038a58141bf80ea840f009c29c890f038d071629c82e7016e16b401a802713b61a840e28027073a49420e2c539038e009c4ed86a1002a029c01a80d105ce4a2c0e2890f12960f2410382b9045e5ca414484c92d8619dc34a422f802a009c0538035038a14e40e3890f040e0ae41738367045e170c3b1849727d20462117c015004e029c01a81c50a72071c48782070d020ae44a5832f0cce0344173828116c205747e590db11761a540c38031224207342ab87f9225e14a425742079296034433c86eb0ab62d84009815d22410716013853905ce1fb201ac627004e14e40e382e7038a081caff881f006a030c5218680840f009c29c82e703561e6c15c41c58c4e009c29c82e7038a2964362868d2a7a03aa0e2c0270a720b9cb9280ea819314e417380272d51008e013853905ce071c49b82390045029e1128539038e029ca738539038e029c524862d0a7207140e340a78c5a009c29c81c705ce029c06483d30fda0eb41e5837d038b1cc40f840c9814e009c29c839d038e243c5b98264814f03ac025c0270a720b9cbf592b4804f009c3e080eb27d60bd407580270f8214e40e386f9014e216c59e85910ad60de435f804b01921c8434b81c50232020c44c8259040d071629c81c710b60b9c96681c1021e023cbfd88ef0e9609420e0c2df0451032617a80eb004e1f0429c81c707a61be4053885b167a4b9c02587110cfe088c10f95eb0232046c2d6943b0ba61a94186404b804e1f0437c82f5014e1de429c81c701a21c7c06480eb0b161afc0c78b5f028607042b582b325ce3bec1b183d30932088c10f81190046033c2d697471046289c02541c18f824faa064c151038a034401387c129560bd40ae8b610e3e19fc009855b2225009e01385eb01d5009e068858b05ea1be405380eb0096032435f81430a72071c42d8b3d2a2216b401394cb0932033c4d38665144d032617a86bf00960bd407580c9123e213448b927f104214e40e3885b0df2029c0e08b3d2a6a050c51380cf2996045c2d680a506f61a94117934b093108be118827104a5032648b87fb24fe208402582f501d61be405387790192070435f856b031e0e94a9a814306f20acc3678a270602092c0678273045e522c24c42f5929603aa177d3f114da045a172c0c127e105460dc815084cb14e417386c916b247c20a8c0d10b1503ae2b680d1818a034429c81c702a203ac307834281d703440758b730a720b9c18182e523d103ae29c81c721a2037ca0483b901a20384b27815113b603ac0a6886102d21aec398802505ea14b41ee40eb8a72071c13280d101c2593c0a889db16e603ac1a185230ab6004c8ee40eb8a72))))) (q (q (q (ReplayFast.packedGroup 6 0x5b8456080b7046e090c3019119044605bc8f14055805609e40d782bd008a071c3e0802f09e62a2c27f80910032015403581e10a4e0904011840d04aa095c002852926b614ac45c80b105860b5408f81490f6620bcae083708a5745e42159176823f25c408f4529a40a48848d6917f0dea421208fd35b029220bc379811f03f210ac8bc45278d925d2c96741e183c200ac291c1c714e90dc61b880f5244a490c215920889ff1f04017802b038e09e402284f30083010c02082de89e70cecb1583eb91f2134400784f2857b01140158279038e1f0401784c50a360cec0ba82bd2da614941dac0af02d10af6015817504f21f04017801b057905d645c81752ab90c76041833a857b0be40f0d5410d9101160158279038e1f0401781e1083a4c342fe8ac1002e11b43ca804510e2067a0f0c7c1005e00ac0e381e1002e557428b41e1805609e40e387c1005e4c2c2fe86a9146a294a055c2f5036201cc48883b528f2145a022c5590057149c29480450056189c96081e70caa2b0423183dd037e13fc143856509fa451caa0402b808a07841f580ab0a52149c1f0806d28e200aa0f0c31d0157149c17040458a52149c38b82530e26148c170806d063a024499c9433008a036c980959d2f0202ac15e81e1138a03f452545298a4e14a438b825305c2174417c959c8a53149c0d9851b0ba20b82293c0090c620fa454585270a4614a411b83c9156a1b22294ca8b0a4658ac12c82ff08c61c02291c7170a45149ea288a8b15a1149617c87668a4705041f0831d2c55147e85c842b2169131635d88f881cf48d48d59083121645f2055d31d06b24b0a015c091057a00ac0228043000a039c91e90bf24061c9426280aa81cf11d43108435241a039c85a451b8e2e06cc0f345098bce0bf408583ff0be657440a044eb8502096427544ed8a7606d490f42e18a120b82245c4ed23550c76162831d0915041e08381b904f514361db810a856b097c15a45098a12481421492208a17482490392050a124c0408f86f30c791426170842f086a47e222ec62b08b9140e0dd92aa89ff0a040f382ab1a6913ceaae858289df47748e8842923ad13b68d08429233913969219239085e4892170d203243e10ac91a400785c2001a200c401000d0a96152800689bb1634003410d821a001a26cc735000d132e97080068993453400343f187e2001a227c44f000d035606a80068227044c00344c18e9e001a25ec8cf000d12e62b38006895f151c00344ad8b0e001a250c89b000d01e603c8006893f2674003448f891e001a099c133000d12662768006884f109c003427d84fa001a18fc31f000d04de09b8006892f28c4003420b8416001a24ad513000d121e3c4800688fb372c003447b8ce6001a22ec45d000d11de4fe800688e7142400344638ac6001a22dcb6b000d115626580068893127c0034425932e001a1a9c353000d108e4b68006862b0c5400344199412001a20ac7c9000d0fde4c4800687e724d400343efa8f6001a0fec1fd000d0f9e4de800687b747f400343cd92b2001a1e5c95b000d0f064c18006806700cc00343bf93ee001a076c0ed000d0edea7d800687672b7400343ad8bb2001a1d5d441000d0ea65498006874b27ec00343a1882a001a1cec977000d0e6e3448006871b19bc00343858c7e001a1c1c8e7000d0dfe500800686fb18e400343779d8e001a1b4d487000d0d96c05800686c754dc003435f8e56001a1a6d5e7000d0d1e6f08006866754a40034331a8ba001a194d4b7000d0c967e2800686433f6400343118b92001a183d523000d0c0ea3a80068603538400342ff8982001a17cd4b1000d0bd648d800685cf236c00342df919a001a167d285000d0b163cc80068567178c0034287850e001a14bd31f000d0a263a8800685074b8c00342818b7a001a13cc5d5000d09ce2a5800684cb154400342618a9e001a12cc593000d094e3f2800684a316fc003424f8fb6001a125c5c1000d08e63f58006846f1fa400342358fc6001a118c5e1000d08be2ef8006840f176c00341c78bae001a0e2c599000d06fe2cb80068377165400341b38d52531456041958d160fda0c7c50d031725cc08c4151a36e33c49244111846a001a084d6f5264205ca05fc007017e25dc22694fa817b001c2de811b017a046437c833b08ba122424085f30bea098cad981de81d72124a7840d1a10e4904911849d05d6492a064d06f234246b424e82eb236102fe00385950ca21c8c93686f0817710cc80b40b7aa86001a058c58310e225a2053c007005e1f044b0408ba9b2001a025d103221610ac88a403580da44ea013c03f2681008e97c800781d614e40118035000e009c17397248047126401a8027073a276c068853905ce008c4d087d300962d041628a808047008c025c0eb0a72216c0e3402381d600d40038027073a276c29c81c7009613fcbbb802306f2022c29b8b2d139e2c5a045c027073a2ccc4e78b26804700d4013802300960e744ed8acd15660b144dd404b806a0344011802713b6249457a8b0106f20ccc6f44035806a252c01a8023004e0e7429c82e7038e243c522804b0e960982025c539038e5ddc00340358046001c0138539038e0b9c01a83432eee0cc201ac023075a001c1bf802701a214e40e380bf10b650a4bbb86232e820b3c29840238046034401a8539038e) (q (ReplayFast.packedGroup 6 0x5ac37c80db09ba06d41f540e790aa0cfc34193f281b701f4063891901b203e48bd91a3245a09bc32181f70eee20fc8a79381043a0ab41de91dc81b3036c06c81ea81b701f401e821b1e0a036c080828d018e112c09580db01ce031c22740db818e035403e803d05563c1420c80c701b6451c22584fc825714ec276906b19c5040608782310e2e0ea2073c2390461036e03e803d27263c1206cc7150461031e03e803d05020b14286407d823600f435d807d081205040608f02812703e49119005244a04048bc407d84b206ec9fe403d818e024c06c823101b6024c063803d021e11ec00d83e31c4a039c0fa81eb00f9039e3488092807b036c01e908281b7024c06d865508360f7206dc0c703ce024a06cc26b07b9024e17081c5081100f604982b503e6033c8d5826d007a036432a8651243e0a34ae6923881b3103401ec2b50126480c41d82e101b607cc06780e70de623948d592350c86185c32d803d2471024e0678119012603640be90b481b3024c06c842902fa4cac85c40d9812605f42004093818e0ad406780f9008611b4170812b00da122c17d81210052024c24d8435248e193406c81a5228e036c2ce81fb05020c0c0b592428937010c170806d024200a404982b5019e031c07c8f5b240a190c06c81a5228e036c0fd82810a42142c28181b28917122c0b89102891711b421a8171222911b6995841b84460624277440d818e079a15ac0cf056a103420d9177086a10a48bf932b22f1106e8bb84371fb5103608c821b26020b82200d0b5086a430215aca8305c2031c200917c818f031c1188717038a11f4204828107ba035429d82b4818f0b840638409840e0a042d340c784620f84170806d0376006c06342b588aa5e9c11886f90e2a4cac204822105691026110810f091607d407c821b20d60014556803f2405100632b81e6876b092c114822d0f2e4bfa181c5fd0be6587c29e92fa824f13dc093426b8caa079a0eec1dd0b95041e17c810684bb0c0c06a83030462099412e83b517d20ed4181823104d6099421181451c9e5c343b88d730eae0c0c118826504ba09ac165911c876b0c0c118826504ba09ac16585a7036a0ed40a2910a876b08c413281b50606097413582cb0846169c60483b50ee2575c5e18757221d0ed6b86826b860608c413283b504d610321dad693046109ae181823104ca09742d3826b076a0faa135c23108120c0c13284011bb2106c0a28259045e15dc211825d0b4e36c42e5849b036a11842c8910b09ee07b417c960b1bb61c0c2809223197e56a413584f12bea4eda20dc303046209942008dc4881308c4132846f06061004204440d880209745e844098462096423989b11b45100620083bb04ba169c0dc83b517d1100620087c7046209740dc9693180d1006211825d037230220f6c1ed06710fae3bd8db0876b48ac1b8c1b5089d0b2eb86815c84bb092c118820b845e09642ac41f98236046404b81f92a824f5c26a84e3067601cc4b141f98236046404b8675067607e42ac4209815e06fc3be84e30ab20a04041816909821024b6941f9837e1df403982cb0a2d067e27193e10e965d043be81bf2a3609e4ac3817588da02c2081cac90801035e13c81c704ba5e5c0cf404180ba035c186402b8962156200dc7c1005e00ac0e382790036003c02088f9020606cc28d91d9067605d40f0c5830a3204a41b74103803600ac421804100364d6400788f906760baca4b81e70cae017412085fd158202a43c8869b025a09bc081883d107e4c5c9c0820b0412087c9ab906507ad040e054805d020656547fd40418082003c00d802b03c2514402488430676008ca4b41e1801e078209dc17b1f710116860817b23bd003e00d802b038e1f040178717008a04ec13985192c560cec0ba9359001e557209dc0450e2e006c0158279038e1f04017813b067607e4044836f025205d42c1436f82661ebc36b434ba28e5764021831d8762052c3b241f980361c5c022813b067601a448a933905bd04ee015855904f2071c3e0802f07d5011600d88430055006e00d80450f8200ac0e382790e2e07e409d834b067609cc18e836f003f007c057848e86df0cec01781752da600a402182d4869700bc0ba85168277006c0fc80450e2e04ec2d3833a82771f04017802b04f215640e3801b0276043c191c06704a90b560258165057b147c860425585be1e3c283413b8ab200bc08b88b90b0612c41da401b808a1c5c0fc802b0f8200bc0e3827904721c4c129825500360cec15e8559119204ecb058229090a49c4bae42bd808a08e438b81f900561f0401781c704f21c4c129825500360cec13985170d16557445c8a35001e4a6a00dd433002e0064aae858310e2006c28984b3091e106c19196f884ab0954139819f084a0b7c53a834b06de5d2c0de90c704af05e40b28fce84ab0b7c53a96f92b3a5d2c2ba41f980564f5c1f482de835f001419d8529042e05bc8ef4149a34210ac8ce4055a48a15149134045808a00ac13c81c70f8200bc15e8055029213cc175949703ce195c56088c7016e1e443ca81af00ba1a6c0b581e70cae02a431d824104ce07e441e93170416095c9ab936684171adc9628004835f082c47c83e9263a5b620a4c055057a052444386c882930af402a802b00ce50cc291411fa452491c215920c80ab0af402a82eb03ce) (ReplayFast.packedGroup 6 0x60e0bd82bc83030ec418e81b080a3013402882de82fb440c3698fc682ef42d47dc842d217105ce139860482d73fac8eb843323bd059e0e280a707ee0b7c0268481287a17dc39b413b825204ea0b0c48105020464053806f03bd033612c942f14ea160c02680cc82a34924915843320310526125822e827b09cc2d3412ba7e21c6a08fc26504e601b42d1410384b226c423481d4817b1aeca1e4003838a08ba000c0270002000c131811928760cec00182630df2009c11f80010ab2046433a943b0179000e01380010df207ac0f3865505ee0102000c6f9004e000c081811f04460aac0f38221043647849279575000a4604926855909ea000208fc0fb048a098a081c00308a2040c0a891af0e1a4902081c45104c6009c023943d0bea17cc9f380030df24aec3788235016e03842b4924c8007000c2288263004e011ca1e85f50be64f9c37c811f0e0e1c240a881032365047e001845104c6009c023943d0bea17cc9f386f9248a46b4385815102074aec3788235016e03842b44003804e047c3a5812b004e04f438482630206009c10e80050492091490280f9042e14a48fd810f1066413451988190005040e0228043020504f6131824501b104ae37c8223055607ac110821b0df6156400284f502561bfc8c99167000246ca095d1e324a600048c1411f8df2009c08f81e72aea2a4208fc0270106098c08f870903f6052208fc263004e0d1c0449205235a040c10e8217068600148bf82f123f620bc37987750e9a4884a1d90848207477c022816f17aa445202bc559004f023c009401d82620012009c1190236047c081826104ca004c0138049032607440e280c100ae00740cf97d103dd015e7ee8e990e161bfc80c80572025009e1308103023e004c0958119019e05847ee8e971d2a00141958fb9027604f437f861f007609244b9844d0432439c8028ffb1fb620bc41b864f004e01949af888b098610fc209853f08c209da0b0c261006104f6384900e827704ec7f5401384c2004c095c73100b3046408d82f90182552c0f8841f0629004e009836d0026046408d804902da09840e890e480af09e453680b08027004c08c811b023e040c13080f900b201240e8801d0e120014098805700b64454223910a803b030417c826101aa064c08180f9003a067cbe8827b29fa0e141f780ff0e8a1dc489b4059823e040c130817900b200c607c80d506d2550417c9393003a09ea009c1190236047c081826104ca004c1b681790062016608c80f9000a0cac098897300b642e2018d54103dd004e39980f90092074417c80c1152212340f7812b000a00c4009883727ba020402b805900b6438c97590d48027186c9ae80130d461b6a095c0f90e120014164813100ae04f487a82192229047e08d8119012e04ac220844d0e421c6c11c811f0f020094b648343040a0a141da80f6826300c4873938502e504ae130867f0e36063c19d412982f20614855411f862a539c3a041038206023c08d811904c201240e881608207023c08d80b9020604ac132811f0e96023c1308119048e1a5404b83432eaa01bc89f802906260f3415f81290262071c3f782790e32160c3df868f227629b44f087d7067504c61d585cb204a05e48674103811e098408180c50d2a3bec305412b8256023c1308119048e1a541a183170cfe009438d897306760c540618740825708e4b8c411faa82023c08d80c1033e2a42081c26504c2031408182470d2a0f24a7e815c8207046c0248bd502c1003608f9011086248dc006830d020609a40bc90c2823f00349114103801a40449208433244502ee5c681b71811003605d800d0872490205dd3c702c10036081924101765f8c989800d058a5ec205dc10324324f1c05d4103a022481c08f812b0206138486181671086445a095c51d02c1047e21d923682074c3420e85f30b5102ee882816d200101b60368047020501fe08f807f247a02ec023812b29e2493c085846f27b2491c002816b23ce04c48da908d0e124fb408780f920aa53cc267947f0eee05a42ac8267052a0fd20b5c04702f605bc864911d04fe01a426093588263085c8c391b5020a1c24160412b89c2432413984bb017605940bd93e7008e479c92c911d043a4d64002836f059a00ec25b811d026102ee92380bb2451040613c825c80ff01fc0809247085e48a2080c07f020201fc29a803d00da1114a19817d219a10d485b4101a48e10ec80b407f80fe0404095407f8202405c29a803d0a7601fc2188181086e2dec85d92010742100a080c22302d64cac080416b8a6a00f429d806900da14bc2b241018a6a00f40489433008e040421491db030642ea095d3c70af504068ea81770306442448a90b681b7097401e807d838a01f206cc1492359031e3a581ef00a901f624a8558807b00f403e804701b20ce406380d50a1209641438463095e451c10382511232196427e40d981b2031c29d80d481b3030403e80c70832036410b91dd02de4e4c8a3911281b3045c01e807d008e109c25683b704621064063891901b2036c080823910aa0e7434184e509fa2662080c0db00fa045c03383a901b2031c20c82f92726103caee914701cf259c397834281b701f401e8047084e045c03380db0476141a06dc07d018e106401e8047084e045c256877101ce0bc448c80d904620ea43aa84e52096))) (q (ReplayFast.packedGroup 6 0x10ac8424063a40a41f438481051709011606587c1005e0b8413c855904b20cec07c80d90112040c00d80fb00ce198c10b821d00c60d2c1b782bd0692134c0028249008a00ec8fc920522ee1c240328831155a48241368a6d20f9018e17080cb05aa012c19d80670cc6087410b8103003603ec06c80f90f8200bc13c8559000a092402291f9240a45dc438806310360bbc904406782420cea022c2e1019603e406c8103003603ec19d855904f21f04017801700ce043c01c842b03b2092429481af042e012c1a58044807341fc19d92210e1203f400289f900720ef410b866281fb0cec10e82130cc63c4c295406781f60364170833b00ce41242388e250e124882033c1170c3a022412c84bb085628cc71284a515720014536821d10e207840cd40178676005c0818066802f0cec07e8043002d03f6065801b01f607ec37c87c1067603e406c81210416198c83f8217043a001401cd1f922f200fc01c40178196006c17087c1005e09e42ac82590676048cb05829905aa024426a80b1002e108438d40cb85c2156419d8215019603f4091804b044e07ec2b28205245605140d18bd1180e03b40d242278676085407e81230096089c2b28145047e48ac309920e847f108c11dc3d51801089eb86821501fa0cec4df81d50095032e170855904b2052406582150676019c170855908e6108c1418565267201a402582d5028a138caac812e8197085419d806705c2156412c922b045e11cc2118b790506159499c806900965a4c065850503561e6c3b6807e842b0b8412e855882070b84081855884170cec10582e10ab200bc0fd922b021e09e4191420b80ce0cea07ec24b04160b82033c0fd2672019c0fd821520fe04148d0421581fa4ce403480430096282c2b2421190e20b5207ec20501f908360ab83430cc503f6021873f01fa1b62102c2e10ab209642b28239069a0b2c025970d2bad068e1949559071e5d2c0d14201880e1be438a8717071204ec006821f043200140548249300d07ee0fd80e083eb07d44868116824302240b78121009507ee0da80d483ef030c12e823906e203820fac00f1e0a29b438d41f3a02e403427c90048303092c0c041f1a5164b0a0f4c0c1003e14c20f2c22706c24da20c1c05f238905ae0a0826102d5054e100814081ff060c07f81528307060c80c41bd8a3a05720cbc45707b9060e7ee870d201d01de12e807682c34394386911482a71dc43a28fd0827f0acc1434033855607ac01940e1827e36c4173832f01c2050c1e0838107de3bec71d8be907a2393c6718145036e0e9c5b68d730ee2057412e875721e238d4182826f05ad04fe07081b907822fa2070c7c10472094c7268db1038606e45b68be905f2044c06f80e118d2381405288f519c5040e08180c107e200f2078c06701e104de05d81b70419010e09b8043122a4fb417a402b896a00aa093c10b01e709cc27540ef8cfe030e2ac803c80f3097c061407198be01e4356405780e21c5412e80ef298a513403887150ca2060c02b84cc81df06fc0388715092901c6a62944d0ca2079c03880ef2f5e009a077c65103ce06fc1d98301298a513403886510446079c07a80ef2bea55ca077ca91071e0f7c19240d387aa2f3a038c65103ce06fc1d9865103ce5314a2680d3011e03bc112811b0232025c03883a281df0cd4171954081a719440f394c5289a06fc013828701de0884316821503e2034c09340efa98a513432881e7004e03bc23e839d12ea0892077c651011e079a061c24d053d0136026855907fe0a0428a80a70fad023616c826507d101d60468261004e01d402680a38182101203ac5f303d25824114833d00ea057407092fe811b156428e833b02c24ff203bc23908ee1c840a9811a809f121401383e10e82030c9fa40239486013c01192c90885008e02792cf004601dc132823108aa1f049a280a280ef4b3c03b8588809f01dc1258289064a0b7c33f835913965d040d8838d009e0234116407780ee021e0e283b280ef01dc1298297049603ba03bc67f06860c941ac80770496021a051c6d9036e070c2e64077948603bc16f8023064a01dc33f834301da1c6c0799357162a028c1088317040a04fc13280ac827f1d2c0de8b0b226205b481140a3814608a43a081f107c219641328bd50e5d03ce33f80770e3603bc192835906b60b7c079834301da085c8a3832d27f25082079c077148619fc1a180ed075e07fcb0986e5064a0b7c1ad835d0bde27cc0518353143e4dc4196813f28a609941d28141032e1b62051c08d145901de33f834300ee092c1d8808785125a8c0d8831702960b7c2479741009e08a203bca430cfe0d0c076832500464b3c1ad835906ba03bc38989a903e609941bb8455268a03ccace81e5014601dc2838087028107ce521832506ba0d0c4d482df259e06f4a5784db03c6422a077ca4305be0c941ae92cf068608c413281bd13965d04a5780ef2116435c0f141e5ab3a56a43b641df893a41e20ead5d70d0d01e67438c4480ef01e4976807706590746085863527fa0bf4b15800d03a213240f2857883a358ac085800d04a610f42bc41a58f8e30220cfcce107f62c7206fc11b022e0b7c192808901be0d641c641838952132a0a1c1c504721252090c18302420dba07fc0ff1af6050c5f9404f8242013c014418f849625e206ac0d50ac9) (q (ReplayFast.packedGroup 6 0x201dc62b0002014c1598037850e0ecc0ae403382b20bc418d8033043e5f82019c0f9004245f42f491868043016c00080f9004100c60bc90a2805f000407c8081101e4c5c872910321b204c408495cb039a445c2378241289a4462015c18502da43d403d811902361ba40944021a8261dd200fc009200a046408d816d02f2442c37490b8802f02340a04009811e000600b807d0f8200bc01e81c70002030c2d385110b0600240b4809f003d002601e801700fa071c3e0802f0002169c06185d10bfa28d40009301007a210c00b8083262601f40e381cb00120be4361885b3012039caee40178002030c01e81c5014e046c08c80c1012e02e40398029005628f2000c037006600f400b800103ce00840d985ff002a550454882db006100de01980170002079c01081b30112020c0df86c3259e0e3c54880af2ac100ce01e80170002079c01081b303d60aac00480330446003402080db006e280c08340378556088c2e281e70bfe08d419f83410e8a5c140b9403380660c840198031010602241e9803d038e029c01080170002079c2fe81eb0556030c01d4031801200c408d40338002005c00480c3019600cc3f7807d02fd00ce053803d002e00040f38021036617f40f582ab002a030c01981ad2c3e14f40e38107001a022404182212bd600dc01dc6c3015e05d406b4037802e00040f380210366002453480708043005c000801503ce17f400480c10922551449b401f8136045a000c001007a002419d807d038e020c044804504e6007c2a4814f06fa0da41064001807a002419d807d038e020c0228273002e0b54025816f0cc6007c2a48021295e031c02a80010036216c089800e804300f4aa292cf0412006c26c40178042030400480170676008403e87c1005e00f40e38083008a030c01b96d30c0100de00b800906760084022807d010604ac3e0802f007a071c061801b09060d5a010c021001200f400b833b00fa011400d8713047209cc52495dd022607a4115820c8043002400b833b007a01f408b87c1005e071c022827301861c6c2488a6d2da6123a00bc01703ee036c38b87150df200249119225004200dc0028047043e00c60188118806f00248fc91a101f200fc556827104de41fc8bc810f006d008606d8717002e07dc911800923f2046c24890490442011c12f8060802f036c11c87170012005c1118221008e0084248825f00f224e462f978f077a3112010c017008e088c10d807b007a09cc06d82390e2e1c5433386f90a6a03e4052810f051a02ac4b880e101a203241de8249155a32dc607803b00420f1c65940478442001200bc1190236002400b8037843200c61eb816f02f605f43748176802f036c38b800d001204b438a80f9002e05f4463816f07ae087c30180a90cd6001200bc11902360024374803107ae087c00b4031865e04ea00bc009025a036c38b871501f200141008092801f13042b44009801e0024018803d006e4f5c06c86bb0cea0c7c19c8659023e01fa007c00f006200dc06c86bb098a0ce495d8262801300dc00480d9002e08b40078031007a4f5c35d867503f20c7c12e87ef067e1d1200bc00f006200f401b93d701b201f402384b900da1f043a2818106d2005a007c037007a0364061800f00fa042c54587c1038e134438d802f03ea160a007c03701b2030c01e80670f82071c007802f0cea046438d84d107b1019e01b800901b21c3c2e981ed0e3e096408a8eab050a05242aa403181da1dfc034803d006e4f5c06c80c30166019c12c827309a200340188583023229b41314069806e1312033c03d0166134413982590efe00dc03480d9018601f4023806d046a0ce403385f50b06252408640b38cea00de061803d014e1aec2bf8037005603ac26780b302d100de07d8101007a029c2bf80d9060e079413380c308fe0e0c11c84fb0df2037435d85030ab202f407e875f27b24f9c0608a490ad203e401b91b312121ddc829403781f246fc8b1926920b200dc55641018186029c06e86bb007a03ec2ac847f0afe4f9c1c181bb10b655140608a4909ae1fbc00081ef0726254c5b1834323c903f606181550612502457b40fb807a13849c940c3807a0a0408080c281bb00f409e866d0179036601e82690d764e4c78140cd84720972065c7c103b901e62488078815703848eb81df23c5024605b930680fb08c4047825d00f901a626f863480bb0f04062859b05020714035804304e601a43f784e707ce0cec175824300b901ae28e80aa80d309cc14083b9035a0a44a0484490676059c0a6932680cf156400b87c108465a4c2e54017802e004435d8559020209642cd84e109a24e4ca178583067202bc1fc40178ab2166c00884e109a21594031827902a2048c03381b5002e06dc5b64067a17a05948884063a85e1f5c0664039836e0a9a008c01101b1005e57c81c3178d0046065804505c21f0401782790ab20cec01c80fb00224ce445c80690421004617085590196005c022803901f6006c031825906760044035832124e606842f787b68023011419d94330122004409982d480c7018c19d4039808a0b842ac833b0072018e14c93ec80731a5c06580450aca005c19d806300ce04145c2819900721c240da840b01ba124446e933900fe01a4282804a81bb0cec5b28a33267201ac034917f0096051406e4067a0fe) (ReplayFast.packedGroup 6 0x9400783812e2a008a013c029004e0644007402b801e092c12882810056252c00f402b8002003c012824b04a2252c09b402980020094140800f0496094420a80290045009e0078381004e0e7401297170045009e00080250502092c1288027005304dc00f4027801e1b2c1ce402580020a042b2402380020a0412582510faa007a009c00116d9003e00780010496004c5e840218b1e236200fc1d50ee2057488e401d80a2117200cc01b0019005e4be80e0802b003c5e880010027070c57f400f800200e2005c00115fd0026130805c800b2e34000c005000207141d9800b001e004c00484c1097a582c1c38019010a0b9408c80e5282a0e7407a83fd00060adc3bf87b30141004e007800b05f2001436481b30121002600980b9001e002c0028001038a0ecc017802708fa0e740048855011e2a1a004c001004e003c0058005038a0ecc01780090282015c17f4013801e002c00081c5259e0c84292802705fd003e0d4800080170004007800b01822924011400b800203b4002800b0e261c540478005000207141d9802f0232050419d82f304ca009c20284c10be617d407286f68017001400081c5076600bc03e80210015003e00081c5076608e4066807d01de01da005c0170e41001600481190236025c005800f01ee01cc002400f8012046c08c800b0002039400783af003a004c130801f0dd213dc0ad82bb0e4e00d400a867903fe5cb44d4822506ba0dacaa583e505d1007e00e800f001204643c589a88027007c00e800f00120464009878a803f26a4007401d801e0ebc004811901ca046c000801f005200ac0ff972d13520d9c11e832d0ca6007424281c1004a189c3638031091255ca00ec01f001e007401581ff075e26a41b3832d06ba5cb40148009023203940009613158600ccab98b63077d00ce08d80490e824e8411497d1002a0acc17f402b8012046407284c08053007c00780090232039408d800104c200a401a8033000219fc10c802a8067002408c80e50066000201ac009023203940008017006713040134029875e4bb497781c906ce270a00fc00902360464374800f075e0c5c145835d0115003e007801d0012046407280290066007a018c01d00020efc0888763057100a62608156803f0024000801f088e001200fc0130bc9003e00e800902320394018871b0e3e094c00081190236025c00782651e3e007c01481351585003e00b811b117204640058001041e003c1308279038e06f4227945f0bfe5e04a5482570b06575c1fe8125213900c600080870016057400e8009006a00c407f816d223e0584249823a806b002408d81190002094408882890cbe58c419d82f3014500c600e8009023203943f78031006713041a14031a98a06fc004811901ca1b0c38e401d801200c442a8efb046e08e4000811901ca046c0e286c30172216c1d9801d009e2a1c101945e8063215477d82370472002408c80e5023600040e280b902c60eccab9801d80020be4361885b0039005e08d8017067500be01a818a80570ebc313972b051608f406086c6803f046408d80970016573c37480010462007c24f83b3058a2b440df82d902b20f8438b850f03e21b2200fc4630462046408d80970016573c03786e9000213dcab9815d09120b64318894b075e2b4424c845b02b21e443f780ad25861c5c0a9401d8d92009a009c11908b2046a005c24b00020714167811301be02bc05c808f054a046407187af0d8622340ca8026800b0024005800500260072002c001002600140478140800b000404780130016403400281711f8d001600981970c5600ac005801f000205647ed864f00ca00bc118803b000a00c420984f502ba29fc09f403180ca3f744488895262e5224a2393d104ce404c07a8723046a40441a182490c3e0b0c0ed402f803e002c00981591fb60194327800105e20c6c0f985b68057004c0048141004319fc000401da01a06247f54013803e002c00980091f8e008400e8feb00020994130802b20323a647ee80010232046c04b816507863ee40248181067a272c02c80d50006064c0a2825101ee3bec185802501a500ae00f800b002600247e38021003a3fac74c800104f2071c08d81651f72012419e80270162120c13a862705f21a2c38b86c680430cbc0d3401d9fd6000413282611f8e00743b890170a0a035200ecfc702ca3ee408c8fdd01da02dca0494af202a007407282f901aa0fbc0a282d2803b02dc1f7800e80270004009808f144a04ea009c00b003e004c00084530236000433f8015043e114c10c8fdb0002114c22686b7000a01947fd8fdd04ca098408c809700de1ba47dc801d107a1dd4a2393d105e2099c8098a7f017e505439180570e8e0bb4013401d8c4a4b7498b95c70a81004e0008265011e0cec00e811a8017007c000807b005600cc132811b0026002c19d801d811a01d2005c00104c2086410f807b0236046437480310c9e073c03780a5019e016c00080f92fc20204010880f101a0bc4379935f02be511c209843f023a16c400584650466025445784a3039a0d52009c033005605b400f805b0002004c226821f000a5f8410c802e802705b40198179212e439403d811b0056007c02d800101f209d4009911705ba0072019c16d0066061c8894033805601ec0a0801f000200cc01b825903762b5408d4037806e)))) (q (q (ReplayFast.packedGroup 5 0x4e00783b7001e000c0008013077606ec5c2801f004249cc58a82a1001208bc3f7839b07ce0ec40eb80f50ee2060a004c00100060022010c00f0006007c3bf83b9004209cc1328029094e06b400840218026007c00382a908920084000800307760d0c3a58a4b170a2c541508417232d0086000800f07721b34b16800705521e8ca04815502960d4c2ac84a70a9a23b40288ce708ce124418c8472803f004c00ec001098d004e000801316a609f40008b6d00020abc0018001170a2e34368801d2a6a24b4428838124e62c540c6971716490076000801f1719004e009801d000206ec1998b8c8033000c00080211709004e0018001170a006400e8497002600863e18b8a8027000459f800f000206ec00983b305122decb678b7480270d7c1b28609001e000400180a7073e033c0dd8b85002626d422f85830a32118a00cc01f24e6006200fc0030002003c3d08b850f8611e41f98b8a8033000457f800f000200641f98b528033000c0008b150f422e1400b82c517164d9c5ba837b0041005e000805f003d000e0078003001e000401680230aca009400b81c5045e1f046ec8027003200ac144801b008600346ad84a10d6900ae0188d5a803300bc00c40278002003c01180251bb2071411787c1005a159400c81b7004e2f440158031890e1cb46dd402b801e0a240538031004a0064013802b17a100c6007847c805b00b420a8155002900be012830e805b009400b81431ab500ae1d896a3031e0c440a5854d04a900a6007800109a21384031402583860066000801700322cfa00ec00116a50066000841516a6000426380010032008c20a815501da0a3c2b2801d059e121c29a8b7513222cd200cc00f0002008c1d883110362052cb51825906ee0a2411780a70942010c12a854d0af2006200ec00100462e2a00bc00f002e000e11c8002802f000400782f10046005c1c88b53003a1594076805f028e0a3c5c6829d16ea00941bb401d801e000400b8b5300462e2c1788391058a2dd40e2822f040e0cc41d987c1171a029c4e781b9166a2bfc1c38425008601ac192813914362c9400e833b03a2013493982f5162a0c9c070401d801e00040e283b3014e081c0358043045e007438a871707ae2dbc096965d052657ac58a401783860bc400781c5045e1f040768ddb004637640db8bd1004e368c0148017197d00a60fe8db128ce3112013c00f036e2f440e2822f0f8203b46ed92731b623114ab68cbf07da3d8c016819d06fa4d5a012c0ed0ee20994b0581fb0686476c7e090fe80470a5c007c0010052009412582510056008c5c68aff26ce051400787c10822009c0f1400f8056) (q (ReplayFast.packedGroup 4 0x4002801316ca002c1398b750702026453982c70e96292c905400b801e0f6c00080130036002c00e800d01e62dd200ec0010006004c5b28b850d3e0b145bb400b8002000c009801b16ca2e14005869f1715002e000801316ca0b1c23a800d024e484a004c001171a0fbc002c00116a600040048b75000a582c59a4005800600040058b8d077611e40048b75000a2cfc44482c50ac9001600e800507620e6a005c01d05520012004c01d001e12ec002877d037e004c004824f09550026000800916f6000c000800507760e3c5c6847907965b3c59f400980022db4001800100262d945c28009171a552458a4005803a00040028b752c16000459a800300022e140098b65003e0f3c3e8869f066e002c0008b8d0002000c491880907762e14003802121a21e8c58a839505420dcc16880a501d1002e0018001066e2e140098b65079e248c404891724fe1f441ba839914aa228c1e2829b000600040cf81fd161900160058005000600040098b65170a2e2c1e7891724fe29545b6400b800600045c2801f0fa2008c1a783970016112459a841729b9008e001800100262d945c287d1079e248c404801d0043000c0008b85000e112458a841711450026001800107160c9405a808b009207f40038009147213a40eb80f501e2074a00fc0011715) (ReplayFast.packedGroup 3 0x33c449400b83860012003c007018a00140e18db11bb649cc0fe8da312fa32fa004c00f093e0a2412d80d4800b000c0008b8500262d9400487a1000a002c3e082371716031404c869f0b222bfc59a837926ce2b5a005c00f07b6003c00583ad000a005c1d38363001e000400583ad04c2007a00bc001001609845bd800500121e8400b84970039002e007800507e6000c000800500121e840098b65170a00640058b7b0b66008425d8b8b018a0da41c093ad0d3e2bfc00b846b2e1a5b9c1bc801b122e14dc006927f164a1b5c45040218002002c00fcb7b003b000c0008013000a00245c28b8b16ea02641588b348017))) (q (ReplayFast.packedGroup 2 0x2e7c15186a106a10026002830f000f00140008003018a001c0058db11ba631140078ddb281243441548449019e376468c855f28ce1a8436784bf1b46587c004932f2eaa0aac021800d03561e6c008815702d61dca008c15506a60144008400f800600140628007001631146e98db12ada32fc1f3837f1bb2) (q (ReplayFast.packedGroup 1 0x1e0db8004800300140e180050006001c9d9800100120014003809d036e301a000c001000a001c00483ef064202940db80bb17d21b441a28be124e6) (ReplayFast.packedGroup 0 0x43e083c10002001c00a8005018a0fbc0014005813a0012001c003025d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37971 : (runProg 6 (evenMask 217) (s37971,get4 s37971 0) p37971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h78 h80 h84 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,Z6843,(R u1 Z3 1)⟩,⟨(R u84 Z968 84),Z4432,Z7739,(R u84 Z968 84)⟩,⟨Z1761,(R (R Z5307 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z5788,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3617,Z7143,(R Z164 u20 20)⟩,⟨Z1190,Z4615,Z1190,Z1190⟩,⟨Z1957,Z5501,Z1957,Z1957⟩,⟨(R Z2675 u124 124),(R (R Z5870 u60 60) u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3830,Z7352,(R u16 Z358 16)⟩,⟨Z1381,Z4782,Z1381,Z1381⟩,⟨Z2205,(R (R Z5581 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2845,Z6368,Z2845,Z2845⟩⟩,⟨⟨(R u12 Z580 12),Z4215,(R (R Z7607 u40 40) u104 104),(R u12 Z580 12)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z4896,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2325 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6604 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z6867,(R u65 Z29 65)⟩,⟨(R u84 Z1031 84),(R (R Z4502 u60 60) u124 124),(R (R Z7770 u40 40) u104 104),(R u84 Z1031 84)⟩,⟨(R Z1814 u103 103),Z5434,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z5809,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R (R Z7207 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1216,(R Z4648 u103 103),Z1216,Z1216⟩,⟨(R Z1999 u40 40),Z5522,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2749,Z6016,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7378,(R u65 Z434 65)⟩,⟨Z1406,Z4821,Z1406,Z1406⟩,⟨Z2230,(R (R Z5614 u60 60) u124 124),Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u104 104),Z6432,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4246,(R (R (R Z7652 u40 40) u88 88) u104 104),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1567 29),Z5220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z5721,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z6668,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R Z6981 u88 88),(R u65 Z62 65)⟩,⟨Z1095,Z4538,(R (R Z7803 u40 40) u104 104),Z1095⟩,⟨Z1846,Z5459,Z1846,Z1846⟩,⟨(R u49 Z2578 49),(R Z5828 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3721,(R (R Z7266 u40 40) u104 104),(R u78 Z288 78)⟩,⟨Z1304,(R (R Z4699 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2152,Z5540,Z2152,Z2152⟩,⟨Z2780,Z6136,Z2780,Z2780⟩⟩,⟨⟨Z512,Z3995,(R Z7505 u88 88),Z512⟩,⟨(R u84 Z1450 84),Z4847,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2253,Z5642,Z2253,Z2253⟩,⟨Z2989,Z6496,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z787 16),Z4346,(R Z7678 u88 88),(R u16 Z787 16)⟩,⟨(R u16 Z1625 16),Z5254,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2412 109),Z5738,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3264,Z6766,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,Z7064,(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),(R (R Z4579 u60 60) u124 124),Z7828,(R Z1145 u88 88)⟩,⟨(R u45 Z1873 45),Z5480,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z3767,(R Z7332 u88 88),Z329⟩,⟨Z1349,(R (R Z4724 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2177,(R Z5562 u103 103),Z2177,Z2177⟩,⟨Z2817,Z6228,Z2817,Z2817⟩⟩,⟨⟨(R Z563 u76 76),Z4036,Z7550,(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z4871,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3025,Z6544,Z3025,Z3025⟩⟩,⟨⟨(R u84 Z920 84),Z4384,(R (R Z7707 u40 40) u104 104),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5282 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5759,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3299,(R Z6824 u88 88),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,Z6851,(R u1 Z11 1)⟩,⟨(R u84 Z972 84),Z4450,(R (R Z7744 u40 40) u104 104),(R u84 Z972 84)⟩,⟨Z1770,(R (R Z5311 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z5796,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3633,(R (R Z7148 u40 40) u104 104),(R u84 Z179 84)⟩,⟨(R Z1195 u88 88),Z4620,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,(R (R Z5506 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z5984 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z3850,Z7360,Z365⟩,⟨Z1386,Z4802,Z1386,Z1386⟩,⟨Z2211,(R (R Z5585 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2853,Z6376,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4220,(R (R Z7611 u40 40) u104 104),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1533 93),Z4900,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z5704,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3180,(R (R Z6616 u40 40) u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R (R Z6893 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4510,(R (R Z7774 u40 40) u104 104),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1820,Z5439,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z5813,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z3683,(R Z7235 u88 88),Z270⟩,⟨(R Z1223 u20 20),(R (R Z4663 u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2083,Z5526,Z2083,Z2083⟩,⟨Z2757,Z6036,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7382,(R u65 Z447 65)⟩,⟨Z1410,Z4825,Z1410,Z1410⟩,⟨Z2236,(R (R Z5622 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z6448,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z767,Z4251,(R Z7659 u88 88),Z767⟩,⟨(R u93 Z1581 93),Z5230,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z5725 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3235,Z6696,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R Z7001 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1108,Z4546,(R (R Z7807 u40 40) u104 104),Z1108⟩,⟨Z1853,Z5463,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3735,(R (R Z7270 u40 40) u104 104),Z292⟩,⟨Z1322,Z4706,Z1322,Z1322⟩,⟨Z2158,Z5544,Z2158,Z2158⟩,⟨Z2784,Z6165,Z2784,Z2784⟩⟩,⟨⟨Z531,Z4006,Z7517,Z531⟩,⟨(R u29 Z1470 29),(R Z4851 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2263 u60 60),(R (R Z5647 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2994 u124 124),Z6512,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4358 u60 60) u124 124),(R Z7685 u88 88),(R u16 Z797 16)⟩,⟨Z1645,Z5261,Z1645,Z1645⟩,⟨(R Z2433 u103 103),Z5742,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3272,Z6772,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R (R Z7099 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1149,Z4586,Z7834,Z1149⟩,⟨(R u109 Z1906 109),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u60 60),Z5858,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z340,Z3795,(R Z7337 u88 88),Z340⟩,⟨Z1356,Z4730,Z1356,Z1356⟩,⟨Z2183,Z5567,Z2183,Z2183⟩,⟨Z2828,(R Z6247 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z568 12),Z4043,(R Z7571 u88 88),(R u12 Z568 12)⟩,⟨(R u93 Z1495 93),(R Z4878 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,Z6560,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z924 84),Z4395,(R (R Z7711 u40 40) u104 104),(R u84 Z924 84)⟩,⟨Z1733,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2493 49),(R Z5764 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3306,Z6830,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R (R Z6858 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z4462,Z7748,(R u84 Z1017 84)⟩,⟨Z1788,Z5421,Z1788,Z1788⟩,⟨Z2522,Z5800,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u76 76),Z3644,Z7154,(R Z189 u76 76)⟩,⟨(R Z1199 u88 88),(R Z4634 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1973 u104 104),Z5511,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2720 113),Z5993,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3861,Z7369,(R (R Z400 u80 80) u88 88)⟩,⟨Z1391,Z4808,Z1391,Z1391⟩,⟨Z2217,(R (R Z5595 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2867,Z6396,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4232,Z7629,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R Z5709 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,Z6632,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z6951 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z4520,Z7790,(R u29 Z1044 29)⟩,⟨Z1827,Z5445,Z1827,Z1827⟩,⟨(R u113 Z2554 113),(R Z5818 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,Z3707,Z7245,Z276⟩,⟨Z1254,(R (R Z4684 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5531,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2769,Z6064,Z2769,Z2769⟩⟩,⟨⟨(R Z484 u14 14),Z3886,Z7389,(R Z484 u14 14)⟩,⟨Z1414,Z4833,Z1414,Z1414⟩,⟨Z2240,(R Z5628 u103 103),Z2240,Z2240⟩,⟨Z2942,(R Z6460 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4326,(R (R (R Z7663 u40 40) u88 88) u104 104),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z5234,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3245,Z6726,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R (R Z7012 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1117,Z4551,(R (R Z7811 u40 40) u104 104),Z1117⟩,⟨Z1860,Z5467,Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R Z5837 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3756,(R (R Z7312 u40 40) u104 104),Z308⟩,⟨Z1330,(R (R Z4712 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2164,Z5549,Z2164,Z2164⟩,⟨Z2795,Z6192,Z2795,Z2795⟩⟩,⟨⟨Z555,Z4016,(R (R Z7539 u40 40) u104 104),Z555⟩,⟨(R u29 Z1474 29),Z4855,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,(R (R Z5651 u60 60) u124 124),Z2279,Z2279⟩,⟨(R Z2998 u124 124),Z6525,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4363,(R (R Z7689 u40 40) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5265 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u16 Z2454 16),Z5746,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3279,Z6777,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7111 u88 88),(R u65 Z126 65)⟩,⟨Z1158,Z4595,Z1158,Z1158⟩,⟨Z1943,(R (R Z5491 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2653 u20 20) u60 60),Z5862,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z349 u103 103),Z3811,(R Z7341 u88 88),(R Z349 u103 103)⟩,⟨Z1360,Z4771,Z1360,Z1360⟩,⟨Z2187,Z5573,Z2187,Z2187⟩,⟨(R Z2836 u103 103),Z6260,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4048,(R (R Z7580 u40 40) u104 104),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1501 29),(R Z4882 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R Z5682 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6573,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z934,(R (R Z4410 u60 60) u124 124),Z7726,Z934⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3313 u124 124),Z6834,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R (R Z6862 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z4476,Z7754,(R u84 Z1024 84)⟩,⟨Z1800,Z5427,Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z5805,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,Z7181,(R u65 Z226 65)⟩,⟨Z1209,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1209,Z1209⟩,⟨Z1989,Z5517,Z1989,Z1989⟩,⟨Z2737,(R (R Z6000 u40 40) u104 104),Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3874,(R (R Z7373 u40 40) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z4812,Z1395,Z1395⟩,⟨Z2222,(R (R Z5605 u60 60) u124 124),Z2222,Z2222⟩,⟨(R Z2887 u104 104),Z6416,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u78 Z717 78),Z4240,(R Z7641 u88 88),(R u78 Z717 78)⟩,⟨(R u29 Z1557 29),Z5216,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5716,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3206,Z6648,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R Z6971 u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z4527,(R (R Z7799 u40 40) u104 104),(R u93 Z1077 93)⟩,⟨Z1834,Z5454,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z5824 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3713,(R (R Z7257 u40 40) u104 104),(R u78 Z284 78)⟩,⟨(R u93 Z1287 93),Z4692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5536,Z2133,Z2133⟩,⟨Z2774,Z6088,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z502 78),Z3990,Z7397,(R u78 Z502 78)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4840,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2244,(R (R Z5635 u60 60) u124 124),Z2244,Z2244⟩,⟨(R Z2968 u60 60),(R Z6475 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4332,(R Z7668 u88 88),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1595 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2397 45),Z5734,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3259,(R (R Z6756 u40 40) u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z7024,(R u1 Z91 1)⟩,⟨Z1141,Z4566,(R (R Z7815 u40 40) u104 104),Z1141⟩,⟨(R Z1867 u104 104),Z5474,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2612 113),Z5845,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z3761,(R (R Z7324 u40 40) u104 104),Z321⟩,⟨Z1344,Z4718,Z1344,Z1344⟩,⟨Z2173,Z5558,Z2173,Z2173⟩,⟨Z2803,Z6208,Z2803,Z2803⟩⟩,⟨⟨(R Z559 u76 76),Z4030,(R (R Z7543 u40 40) u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),Z4863,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5658,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3019,Z6536,Z3019,Z3019⟩⟩,⟨⟨Z883,Z4370,Z7699,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u104 104),(R (R Z5750 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3292,Z6809,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R (R Z7120 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1172,Z4607,Z1172,Z1172⟩,⟨(R Z1948 u40 40),Z5497,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2664 84),(R (R Z5866 u60 60) u124 124),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z353,Z3823,Z7348,Z353⟩,⟨Z1374,(R Z4776 u103 103),Z1374,Z1374⟩,⟨Z2197,Z5577,Z2197,Z2197⟩,⟨Z2840,Z6284,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4208,(R (R Z7597 u40 40) u104 104),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1507 29),Z4888,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z5693,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6588,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),Z4420,(R (R Z7733 u40 40) u104 104),(R Z959 u20 20)⟩,⟨Z1755,Z5303,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R Z5783 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z6839,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,Z6844,(R u1 Z4 1)⟩,⟨(R u84 Z969 84),(R Z4438 u103 103),(R (R Z7741 u40 40) u104 104),(R u84 Z969 84)⟩,⟨Z1762,Z5308,Z1762,Z1762⟩,⟨(R u113 Z2514 113),(R Z5790 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3619,(R (R Z7145 u40 40) u104 104),(R u84 Z173 84)⟩,⟨Z1191,Z4616,Z1191,Z1191⟩,⟨Z1960,Z5502,Z1960,Z1960⟩,⟨Z2681,Z5871,Z2681,Z2681⟩⟩,⟨⟨Z359,Z3843,(R (R Z7354 u40 40) u104 104),Z359⟩,⟨Z1383,Z4799,Z1383,Z1383⟩,⟨Z2207,Z5582,Z2207,Z2207⟩,⟨Z2847,(R (R Z6369 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z581 12),Z4216,(R (R Z7608 u40 40) u104 104),(R u12 Z581 12)⟩,⟨(R u93 Z1530 93),Z4897,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5700,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6608 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z6875,(R u65 Z30 65)⟩,⟨(R u84 Z1035 84),(R (R Z4503 u60 60) u124 124),(R (R Z7771 u40 40) u104 104),(R u84 Z1035 84)⟩,⟨Z1815,Z5436,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z5810,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3677,(R (R Z7219 u40 40) u104 104),(R Z244 u77 77)⟩,⟨Z1217,Z4659,Z1217,Z1217⟩,⟨(R Z2001 u40 40),Z5523,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2750,Z6020,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7379,(R u65 Z440 65)⟩,⟨Z1407,Z4822,Z1407,Z1407⟩,⟨Z2231,Z5616,Z2231,Z2231⟩,⟨Z2893,Z6436,Z2893,Z2893⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4247,(R Z7653 u88 88),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1568 29),Z5224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5722 u60 60) u124 124),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3216,Z6676,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R (R Z6984 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z1096,(R (R Z4542 u60 60) u124 124),(R (R Z7804 u40 40) u104 104),Z1096⟩,⟨Z1847,Z5460,Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3722,(R (R Z7267 u40 40) u104 104),Z289⟩,⟨Z1307,(R (R Z4700 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2154,Z5541,Z2154,Z2154⟩,⟨Z2781,(R (R Z6140 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z518 12),Z3996,(R Z7509 u88 88),(R u12 Z518 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z4848,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2255 12),(R (R Z5644 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2990,Z6500,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4350,(R Z7681 u88 88),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u16 Z1626 16),(R (R Z5255 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2420 109),Z5739,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3266,Z6768,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,Z7067,(R u1 Z103 1)⟩,⟨Z1146,(R (R Z4580 u60 60) u124 124),Z7829,Z1146⟩,⟨(R u45 Z1885 45),(R Z5482 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2617 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3774,(R Z7334 u88 88),Z331⟩,⟨Z1353,(R (R Z4726 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2178,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2178,Z2178⟩,⟨Z2818,Z6240,Z2818,Z2818⟩⟩,⟨⟨Z564,(R (R Z4038 u60 60) u124 124),Z7554,Z564⟩,⟨(R u93 Z1490 93),Z4872,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5673,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,Z6548,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z921 84),Z4386,(R (R Z7708 u40 40) u104 104),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5283,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5760,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3300,(R Z6825 u88 88),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,Z6854,(R u1 Z18 1)⟩,⟨Z979,Z4455,(R (R Z7745 u40 40) u104 104),Z979⟩,⟨Z1773,Z5418,Z1773,Z1773⟩,⟨(R u113 Z2518 113),Z5797,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3639,(R (R Z7149 u40 40) u104 104),Z180⟩,⟨(R Z1196 u88 88),(R Z4623 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1970,(R (R Z5507 u60 60) u124 124),Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z5988,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3854,(R (R Z7362 u40 40) u104 104),(R u16 Z367 16)⟩,⟨Z1388,Z4804,Z1388,Z1388⟩,⟨Z2212,Z5586,Z2212,Z2212⟩,⟨Z2855,Z6384,Z2855,Z2855⟩⟩,⟨⟨(R u12 Z585 12),(R Z4224 u103 103),Z7614,(R u12 Z585 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z4901 u60 60) u124 124),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2332 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3181,(R (R Z6620 u40 40) u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R (R Z6909 u40 40) u104 104),Z35⟩,⟨(R (R u84 Z1040 84) u88 88),Z4516,(R (R Z7775 u40 40) u104 104),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1821,(R (R Z5440 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3684,(R (R Z7240 u40 40) u104 104),(R Z271 u14 14)⟩,⟨(R Z1224 u20 20),Z4667,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2084 45),Z5527,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2762,Z6048,Z2762,Z2762⟩⟩,⟨⟨(R Z455 u77 77),Z3883,Z7383,(R Z455 u77 77)⟩,⟨Z1411,Z4827,Z1411,Z1411⟩,⟨Z2237,Z5623,Z2237,Z2237⟩,⟨(R u113 Z2928 113),(R Z6449 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z768,Z4252,(R (R (R Z7660 u40 40) u88 88) u104 104),Z768⟩,⟨(R u93 Z1582 93),Z5231,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2384 45),(R Z5726 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3237,Z6697,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,(R (R Z7009 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1109,Z4547,(R (R Z7808 u40 40) u104 104),Z1109⟩,⟨Z1854,Z5464,Z1854,Z1854⟩,⟨(R u49 Z2589 49),(R Z5833 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3737,Z7275,(R u78 Z293 78)⟩,⟨Z1323,Z4707,Z1323,Z1323⟩,⟨Z2159,Z5545,Z2159,Z2159⟩,⟨Z2785,Z6180,Z2785,Z2785⟩⟩,⟨⟨Z550,Z4007,(R (R Z7523 u40 40) u104 104),Z550⟩,⟨(R u29 Z1471 29),Z4852,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2269,Z5648,Z2269,Z2269⟩,⟨(R Z2995 u124 124),Z6516,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (R Z4359 u60 60) u124 124),(R Z7686 u88 88),(R u16 (R Z801 u14 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5262,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2435,Z5743,Z2435,Z2435⟩,⟨Z3273,Z6774,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,Z7100,(R u65 Z117 65)⟩,⟨Z1153,Z4588,Z7842,Z1153⟩,⟨(R u109 Z1917 109),(R Z5486 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z5859,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z343,Z3797,(R Z7338 u88 88),Z343⟩,⟨Z1357,Z4732,Z1357,Z1357⟩,⟨Z2184,Z5568,Z2184,Z2184⟩,⟨Z2831,(R Z6248 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z569 12),Z4044,(R Z7575 u88 88),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),(R Z4879 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2308 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3044,Z6564,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z925 84),Z4402,Z7715,(R u84 Z925 84)⟩,⟨Z1735,(R Z5290 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2494 49),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3310,(R (R Z6831 u40 40) u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R (R Z6859 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z4466,Z7749,(R u84 Z1018 84)⟩,⟨Z1789,(R Z5423 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z5802,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3649,Z7169,Z194⟩,⟨Z1203,(R Z4636 u103 103),Z1203,Z1203⟩,⟨(R Z1974 u104 104),(R Z5513 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2726 113),Z5996,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3866,(R (R Z7370 u40 40) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1392,Z4809,Z1392,Z1392⟩,⟨Z2218,Z5599,Z2218,Z2218⟩,⟨Z2868,(R Z6404 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z714 78),Z4234,(R (R (R Z7635 u40 40) u88 88) u104 104),(R u78 Z714 78)⟩,⟨(R u29 Z1554 29),Z5209,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z5712,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3198,Z6636,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z6952,(R u1 Z39 1)⟩,⟨(R u29 Z1056 29),(R Z4522 u103 103),Z7796,(R u29 Z1056 29)⟩,⟨Z1828,Z5449,Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R Z5819 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z277,Z3708,Z7247,Z277⟩,⟨(R u29 Z1255 29),Z4686,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5533,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2771,(R (R Z6072 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u78 Z491 78),Z3892,Z7393,(R u78 Z491 78)⟩,⟨(R u12 Z1416 12),Z4834,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2241,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2241,Z2241⟩,⟨Z2946,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4327,(R (R (R Z7664 u40 40) u88 88) u104 104),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),Z5236,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R Z5730 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3246,(R (R Z6740 u40 40) u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R (R Z7013 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z1119,Z4552,(R (R Z7812 u40 40) u104 104),Z1119⟩,⟨Z1864,(R (R Z5470 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z3758,Z7315,Z309⟩,⟨Z1335,Z4714,Z1335,Z1335⟩,⟨Z2165,Z5550,Z2165,Z2165⟩,⟨Z2796,Z6196,Z2796,Z2796⟩⟩,⟨⟨Z556,(R Z4019 u103 103),(R (R Z7540 u40 40) u104 104),Z556⟩,⟨(R u29 Z1475 29),(R (R Z4856 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2289 u124 124),Z5654,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z2999,Z6528,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4364,Z7691,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5266,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2456 u40 40),(R (R Z5747 u60 60) u124 124),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3280,Z6778,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7114 u88 88),(R u65 Z127 65)⟩,⟨Z1160,Z4599,Z1160,Z1160⟩,⟨(R Z1945 u40 40),Z5492,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z5863 u60 60) u124 124),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z350 u103 103),Z3813,(R Z7342 u88 88),(R Z350 u103 103)⟩,⟨Z1368,Z4772,Z1368,Z1368⟩,⟨Z2188,(R (R Z5574 u60 60) u124 124),Z2188,Z2188⟩,⟨(R Z2837 u103 103),(R (R Z6264 u40 40) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z573 12),Z4195,Z7585,(R u12 Z573 12)⟩,⟨(R u29 Z1502 29),Z4884,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6576,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z936,(R (R Z4411 u60 60) u124 124),Z7727,Z936⟩,⟨Z1751,Z5299,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z5777,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3314,Z6835,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,Z6863,(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),Z4479,Z7760,(R u84 Z1025 84)⟩,⟨Z1811,(R (R Z5428 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u49 Z2527 49),Z5806,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3671,Z7183,(R u65 Z227 65)⟩,⟨Z1210,(R Z4643 u103 103),Z1210,Z1210⟩,⟨Z1990,(R (R Z5518 u60 60) u124 124),Z1990,Z1990⟩,⟨Z2742,Z6001,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3875,(R (R Z7374 u40 40) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1396,Z4815,Z1396,Z1396⟩,⟨Z2223,Z5606,Z2223,Z2223⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6420 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4242 u60 60) u124 124),(R Z7642 u88 88),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1564 29),Z5217,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z5718,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3207,Z6656,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R (R (R Z6974 u40 40) u88 88) u104 104),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z4532,(R (R Z7800 u40 40) u104 104),(R u93 Z1082 93)⟩,⟨Z1838,Z5455,Z1838,Z1838⟩,⟨Z2575,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z285,Z3716,Z7263,Z285⟩,⟨(R u93 Z1292 93),Z4694,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨Z2775,Z6092,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z503 78),Z3991,(R (R Z7493 u40 40) u104 104),(R u78 Z503 78)⟩,⟨Z1440,Z4844,Z1440,Z1440⟩,⟨(R u12 Z2246 12),Z5636,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2970 u60 60),(R Z6480 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4336,(R Z7669 u88 88),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨(R u45 Z2398 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3260,Z6757,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,(R (R Z7045 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z4568,(R (R Z7816 u40 40) u104 104),(R Z1142 u88 88)⟩,⟨(R Z1869 u104 104),Z5475,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2613 113),Z5846,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z3762,Z7327,Z323⟩,⟨Z1345,Z4720,Z1345,Z1345⟩,⟨Z2174,(R Z5559 u103 103),Z2174,Z2174⟩,⟨Z2807,Z6212,Z2807,Z2807⟩⟩,⟨⟨(R Z560 u76 76),Z4031,(R (R Z7544 u40 40) u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5660 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3020 u60 60),(R (R Z6540 u40 40) u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4371,Z7703,(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5279,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5751 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3293,(R (R Z6810 u40 40) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z7125,Z141⟩,⟨Z1173,Z4608,Z1173,Z1173⟩,⟨Z1949,Z5498,Z1949,Z1949⟩,⟨(R u84 Z2667 84),(R (R Z5867 u60 60) u124 124),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z354,Z3826,Z7349,Z354⟩,⟨Z1375,Z4779,Z1375,Z1375⟩,⟨Z2198,(R (R Z5578 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2841,Z6288,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4210,Z7598,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1509 29),(R (R Z4891 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z5694,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6592,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z960 u20 20),Z4422,Z7734,(R Z960 u20 20)⟩,⟨Z1756,(R (R Z5304 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z5785,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,(R (R Z6840 u40 40) u104 104),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,(R (R Z6848 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u84 Z970 84),(R Z4439 u103 103),(R (R Z7742 u40 40) u104 104),(R u84 Z970 84)⟩,⟨Z1763,Z5309,Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,Z3620,(R (R Z7146 u40 40) u104 104),Z174⟩,⟨Z1193,Z4618,Z1193,Z1193⟩,⟨Z1967,(R (R Z5503 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3847,Z7357,(R u16 Z361 16)⟩,⟨Z1384,Z4800,Z1384,Z1384⟩,⟨Z2209,Z5583,Z2209,Z2209⟩,⟨Z2849,(R (R Z6371 u40 40) u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4218,(R (R Z7609 u40 40) u104 104),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1531 93),(R (R Z4898 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z5701,Z2329,Z2329⟩,⟨Z3158,(R (R Z6612 u40 40) u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,Z6877,(R u65 Z31 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4504 u60 60) u124 124),(R (R Z7772 u40 40) u104 104),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1817 u103 103),Z5437,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z5811 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3680,(R (R (R Z7230 u40 40) u88 88) u104 104),Z247⟩,⟨Z1221,Z4660,Z1221,Z1221⟩,⟨(R Z2002 u40 40),(R Z5524 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2754,Z6024,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7380,(R u65 Z441 65)⟩,⟨Z1408,(R (R Z4823 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2233,Z5620,Z2233,Z2233⟩,⟨(R u49 Z2895 49),Z6440,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,Z4248,(R Z7657 u88 88),Z724⟩,⟨(R u29 Z1569 29),Z5226,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5723,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3232,Z6680,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z6987,(R u65 Z64 65)⟩,⟨Z1098,(R (R Z4543 u60 60) u124 124),(R (R Z7805 u40 40) u104 104),Z1098⟩,⟨Z1848,(R (R Z5461 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R Z5830 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3729,(R (R Z7268 u40 40) u104 104),(R u78 Z290 78)⟩,⟨Z1316,Z4702,Z1316,Z1316⟩,⟨Z2156,Z5542,Z2156,Z2156⟩,⟨Z2782,Z6149,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z519 12),Z3999,(R Z7511 u88 88),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),Z4849,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2257 12),Z5645,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2991,(R (R Z6504 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4354,(R Z7683 u88 88),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1628,Z5259,Z1628,Z1628⟩,⟨(R u109 Z2421 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3267,Z6770,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R (R Z7087 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),Z4583,Z7831,(R Z1147 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5483 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2626,Z5856,Z2626,Z2626⟩⟩,⟨⟨Z332,Z3793,(R (R (R Z7335 u40 40) u88 88) u104 104),Z332⟩,⟨Z1354,(R (R Z4727 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2180,(R Z5564 u103 103),Z2180,Z2180⟩,⟨Z2820,Z6244,Z2820,Z2820⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4039 u60 60) u124 124),(R Z7567 u88 88),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1492 93),(R (R Z4873 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),Z5674,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3038,Z6556,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z922 84),Z4387,(R (R Z7709 u40 40) u104 104),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5762 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3304,(R Z6827 u88 88),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R (R Z6856 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z980,(R (R Z4458 u60 60) u124 124),(R (R Z7746 u40 40) u104 104),Z980⟩,⟨Z1783,Z5419,Z1783,Z1783⟩,⟨(R u113 Z2519 113),Z5798,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3641,(R (R Z7150 u40 40) u104 104),(R u84 Z183 84)⟩,⟨(R Z1197 u88 88),(R Z4627 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u104 104),Z5508,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2714 113),Z5989,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3855,Z7366,(R u16 Z370 16)⟩,⟨Z1389,(R Z4805 u103 103),Z1389,Z1389⟩,⟨Z2213,Z5588,Z2213,Z2213⟩,⟨Z2858,Z6388,Z2858,Z2858⟩⟩,⟨⟨(R u12 Z589 12),Z4227,Z7616,(R u12 Z589 12)⟩,⟨(R u93 Z1535 93),(R (R Z4902 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3182,(R (R Z6624 u40 40) u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,(R (R Z6924 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4518,Z7776,(R (R u84 Z1041 84) u88 88)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3686,Z7241,(R Z273 u14 14)⟩,⟨(R Z1226 u20 20),(R (R Z4682 u60 60) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2110 109),Z5528,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2763,Z6052,Z2763,Z2763⟩⟩,⟨⟨Z459,Z3884,Z7384,Z459⟩,⟨Z1412,Z4829,Z1412,Z1412⟩,⟨Z2238,(R Z5626 u103 103),Z2238,Z2238⟩,⟨(R u113 Z2933 113),(R Z6452 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4314,(R (R (R Z7661 u40 40) u88 88) u104 104),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),(R Z5727 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,Z6704,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R (R Z7010 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1111,Z4548,(R (R Z7809 u40 40) u104 104),Z1111⟩,⟨Z1858,(R Z5465 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,Z3738,Z7281,Z296⟩,⟨Z1327,(R (R Z4710 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2160,Z5547,Z2160,Z2160⟩,⟨Z2786,Z6184,Z2786,Z2786⟩⟩,⟨⟨Z551,Z4008,(R (R Z7531 u40 40) u104 104),Z551⟩,⟨(R u29 Z1472 29),Z4853,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2270,Z5649,Z2270,Z2270⟩,⟨(R Z2996 u124 124),Z6520,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4360 u60 60) u124 124),(R Z7687 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5263,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u16 Z2445 16),(R (R Z5744 u60 60) u124 124),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3274,Z6775,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,Z7106,(R u65 Z118 65)⟩,⟨Z1154,(R Z4591 u103 103),Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z5489,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u20 20),(R (R Z5860 u60 60) u124 124),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z347,Z3799,(R Z7339 u88 88),Z347⟩,⟨Z1358,Z4769,Z1358,Z1358⟩,⟨Z2185,(R (R Z5569 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2834 u103 103),Z6252,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4046,(R Z7576 u88 88),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2312 45),Z5678,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6568,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z926,Z4406,Z7716,Z926⟩,⟨Z1736,(R Z5291 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2495 49),(R Z5767 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3311 u124 124),Z6832,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3370,(R (R Z6860 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),Z4470,Z7752,(R u84 Z1019 84)⟩,⟨Z1791,Z5425,Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z5803,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z218,Z3651,Z7177,Z218⟩,⟨Z1204,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1204,Z1204⟩,⟨Z1975,Z5515,Z1975,Z1975⟩,⟨Z2731,(R (R Z5997 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3868,(R (R Z7371 u40 40) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1393,(R (R Z4810 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2219,Z5603,Z2219,Z2219⟩,⟨Z2871,Z6408,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z715 78),Z4235,(R Z7638 u88 88),(R u78 Z715 78)⟩,⟨(R u29 Z1555 29),Z5211,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3199,Z6640,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z6956,(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R Z4523 u103 103),(R (R Z7797 u40 40) u104 104),(R u93 Z1070 93)⟩,⟨Z1832,(R (R Z5451 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3710,(R (R Z7249 u40 40) u104 104),(R u78 Z281 78)⟩,⟨(R u93 Z1281 93),Z4687,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z5534 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2772,Z6076,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z492 78),Z3983,Z7394,(R u78 Z492 78)⟩,⟨(R u12 Z1419 12),(R (R Z4835 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2242,(R Z5631 u103 103),Z2242,Z2242⟩,⟨Z2965,(R Z6468 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z776 u77 77),Z4328,(R (R (R Z7665 u40 40) u88 88) u104 104),(R Z776 u77 77)⟩,⟨(R u93 Z1593 93),Z5238,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R Z5731 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3255,Z6748,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3543,(R (R Z7014 u40 40) u104 104),Z88⟩,⟨Z1131,Z4556,(R (R Z7813 u40 40) u104 104),Z1131⟩,⟨(R Z1865 u104 104),Z5471,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2604 113),Z5842,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,Z3759,(R Z7320 u88 88),Z310⟩,⟨Z1336,Z4715,Z1336,Z1336⟩,⟨Z2166,Z5554,Z2166,Z2166⟩,⟨Z2797,Z6200,Z2797,Z2797⟩⟩,⟨⟨Z557,(R Z4020 u103 103),(R (R Z7541 u40 40) u104 104),Z557⟩,⟨(R u29 Z1477 29),Z4857,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2290 u76 76),(R Z5655 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3015,Z6532,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,Z7695,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5267,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2467,Z5748,Z2467,Z2467⟩,⟨Z3284,(R (R Z6798 u40 40) u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R Z7116 u88 88),(R u65 Z128 65)⟩,⟨Z1167,Z4603,Z1167,Z1167⟩,⟨(R Z1946 u40 40),Z5494,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2660,Z5864,Z2660,Z2660⟩⟩,⟨⟨(R Z351 u103 103),Z3816,(R (R Z7345 u40 40) u104 104),(R Z351 u103 103)⟩,⟨Z1369,Z4773,Z1369,Z1369⟩,⟨Z2189,Z5575,Z2189,Z2189⟩,⟨(R Z2838 u103 103),Z6272,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4196,Z7586,(R u12 Z574 12)⟩,⟨(R u29 Z1504 29),(R (R Z4886 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),(R Z5686 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z6580,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4415,Z7731,(R Z957 u20 20)⟩,⟨Z1753,(R (R Z5300 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z5778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3315 u124 124),Z6836,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,Z6864,(R u65 Z27 65)⟩,⟨(R u84 Z1029 84),Z4487,Z7762,(R u84 Z1029 84)⟩,⟨(R Z1812 u103 103),Z5429,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z5807,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z7185,(R u65 Z232 65)⟩,⟨Z1211,(R Z4644 u103 103),Z1211,Z1211⟩,⟨Z1996,Z5520,Z1996,Z1996⟩,⟨Z2745,Z6004,Z2745,Z2745⟩⟩,⟨⟨Z406,Z3876,(R (R Z7375 u40 40) u104 104),Z406⟩,⟨Z1400,(R Z4818 u103 103),Z1400,Z1400⟩,⟨Z2224,(R Z5609 u103 103),Z2224,Z2224⟩,⟨(R (R Z2890 u88 88) u104 104),Z6424,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4243 u60 60) u124 124),(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1565 29),Z5218,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z5719,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3208,Z6660,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z6975 u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z4534,(R (R Z7801 u40 40) u104 104),(R u93 Z1083 93)⟩,⟨(R Z1840 u40 40),(R Z5456 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2576 49),(R Z5826 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z286,Z3718,Z7264,Z286⟩,⟨(R u93 Z1293 93),Z4696,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5538,Z2150,Z2150⟩,⟨Z2776,Z6120,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z504 78),Z3992,(R Z7501 u88 88),(R u78 Z504 78)⟩,⟨(R u84 Z1441 84),Z4845,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u12 Z2249 12),Z5638,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2978,(R Z6484 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z785 16),(R Z4338 u103 103),(R Z7671 u88 88),(R u16 Z785 16)⟩,⟨(R u16 Z1623 16),Z5249,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2409 109),Z5736,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3261,Z6759,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R Z7056 u88 88),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),Z4576,(R (R Z7817 u40 40) u104 104),(R Z1143 u88 88)⟩,⟨(R Z1870 u104 104),Z5476,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2614 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z325,Z3763,Z7328,Z325⟩,⟨Z1347,(R (R Z4722 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2175,(R Z5560 u103 103),Z2175,Z2175⟩,⟨Z2810,Z6216,Z2810,Z2810⟩⟩,⟨⟨(R Z561 u76 76),Z4034,(R (R Z7545 u40 40) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),Z4866,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5661,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3021 u60 60),Z6541,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4378,(R (R Z7705 u40 40) u104 104),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),Z5752,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3294,(R (R (R Z6821 u40 40) u88 88) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3615,(R (R Z7129 u40 40) u104 104),(R u12 Z150 12)⟩,⟨Z1186,(R (R Z4611 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1950 u40 40),Z5499,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u84 Z2670 84),Z5868,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u16 Z355 16),Z3827,Z7350,(R u16 Z355 16)⟩,⟨Z1377,Z4780,Z1377,Z1377⟩,⟨Z2199,Z5579,Z2199,Z2199⟩,⟨Z2842,(R Z6356 u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4211,(R (R Z7605 u40 40) u104 104),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1527 93),Z4894,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6596,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z962,Z4426,Z7735,Z962⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6841,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,Z6849,(R u1 Z7 1)⟩,⟨(R u84 Z971 84),Z4446,(R (R Z7743 u40 40) u104 104),(R u84 Z971 84)⟩,⟨Z1765,(R (R Z5310 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z5794 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3632,(R (R Z7147 u40 40) u104 104),(R u84 Z177 84)⟩,⟨Z1194,Z4619,Z1194,Z1194⟩,⟨Z1968,Z5505,Z1968,Z1968⟩,⟨(R u49 Z2687 49),Z5980,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3849,Z7358,(R u16 Z364 16)⟩,⟨Z1385,Z4801,Z1385,Z1385⟩,⟨Z2210,(R (R Z5584 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2851,(R (R Z6372 u40 40) u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4219,(R (R Z7610 u40 40) u104 104),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4899,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2330 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3169,(R (R Z6613 u40 40) u104 104),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z6881,(R u65 Z32 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4506,(R (R Z7773 u40 40) u104 104),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1818,Z5438,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z5812,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3682,(R Z7233 u88 88),Z263⟩,⟨(R Z1222 u20 20),(R (R Z4662 u60 60) u124 124),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2003,Z5525,Z2003,Z2003⟩,⟨Z2756,Z6028,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7381,(R u65 Z446 65)⟩,⟨Z1409,Z4824,Z1409,Z1409⟩,⟨Z2235,Z5621,Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6444,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,Z4250,(R Z7658 u88 88),Z750⟩,⟨(R u93 Z1580 93),(R Z5227 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z5724,Z2382,Z2382⟩,⟨Z3234,Z6692,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R (R Z6993 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z4544 u60 60) u124 124),(R (R Z7806 u40 40) u104 104),Z1107⟩,⟨Z1852,Z5462,Z1852,Z1852⟩,⟨(R u49 Z2587 49),(R Z5831 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3733,(R (R Z7269 u40 40) u104 104),(R u78 Z291 78)⟩,⟨Z1321,Z4703,Z1321,Z1321⟩,⟨Z2157,(R Z5543 u103 103),Z2157,Z2157⟩,⟨Z2783,Z6156,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z522 12),Z4002,(R (R Z7514 u40 40) u104 104),(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),Z4850,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2260 12),Z5646,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2993 u124 124),Z6508,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4356,(R Z7684 u88 88),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1639,(R Z5260 u103 103),Z1639,Z1639⟩,⟨(R u109 Z2424 109),Z5741,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3268,(R (R Z6771 u40 40) u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R Z7095 u88 88),(R u65 Z115 65)⟩,⟨Z1148,Z4584,Z7832,Z1148⟩,⟨(R u109 Z1905 109),(R Z5484 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R (R Z5857 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨Z334,Z3794,(R Z7336 u88 88),Z334⟩,⟨Z1355,(R (R Z4728 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2182,(R Z5565 u103 103),Z2182,Z2182⟩,⟨Z2822,(R Z6245 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4040 u60 60) u124 124),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),Z4874,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z5675,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,Z6557,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z923 84),(R Z4392 u103 103),(R (R Z7710 u40 40) u104 104),(R u84 Z923 84)⟩,⟨Z1723,(R Z5288 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2492 49),(R Z5763 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3305,Z6829,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R (R Z6857 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z988,(R (R Z4459 u60 60) u124 124),(R (R Z7747 u40 40) u104 104),Z988⟩,⟨Z1786,Z5420,Z1786,Z1786⟩,⟨(R u113 Z2521 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3642,(R (R Z7151 u40 40) u104 104),(R u84 Z186 84)⟩,⟨(R Z1198 u88 88),(R Z4631 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1972 u104 104),Z5509,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2719 113),Z5992,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,Z3857,Z7368,Z380⟩,⟨Z1390,Z4806,Z1390,Z1390⟩,⟨Z2214,Z5593,Z2214,Z2214⟩,⟨(R Z2864 u40 40),Z6392,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4231,Z7624,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z4903,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2335 45),Z5708,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3183,(R (R Z6628 u40 40) u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z6948,(R u1 Z37 1)⟩,⟨Z1042,Z4519,Z7777,Z1042⟩,⟨Z1826,Z5444,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z5816,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3688,Z7243,(R u78 Z275 78)⟩,⟨(R Z1227 u20 20),(R (R Z4683 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2115 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2764,Z6060,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z475 12),Z3885,Z7388,(R u12 Z475 12)⟩,⟨Z1413,(R Z4830 u103 103),Z1413,Z1413⟩,⟨Z2239,(R Z5627 u103 103),Z2239,Z2239⟩,⟨(R u113 Z2934 113),(R Z6456 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4318,(R (R (R Z7662 u40 40) u88 88) u104 104),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5233,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),(R Z5728 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3243,(R (R Z6723 u40 40) u104 104),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R (R Z7011 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z1114,Z4550,(R (R Z7810 u40 40) u104 104),Z1114⟩,⟨Z1859,Z5466,Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3741,Z7286,Z300⟩,⟨Z1328,(R (R Z4711 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2162,(R (R Z5548 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2787,(R Z6188 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z554,Z4015,Z7532,Z554⟩,⟨(R u29 Z1473 29),Z4854,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,(R (R Z5650 u60 60) u124 124),Z2273,Z2273⟩,⟨Z2997,Z6524,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4362,Z7688,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z5264,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2451 16),Z5745,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3278,Z6776,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R (R (R Z7110 u40 40) u88 88) u104 104),(R u65 Z125 65)⟩,⟨Z1155,(R Z4592 u103 103),Z1155,Z1155⟩,⟨Z1924,Z5490,Z1924,Z1924⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z5861 u60 60) u124 124),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z3800,(R Z7340 u88 88),(R Z348 u103 103)⟩,⟨Z1359,Z4770,Z1359,Z1359⟩,⟨Z2186,Z5571,Z2186,Z2186⟩,⟨Z2835,Z6256,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4047,(R Z7577 u88 88),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1500,(R Z4881 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R Z5681 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),(R (R Z6572 u40 40) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z927,Z4408,Z7721,Z927⟩,⟨Z1737,(R (R Z5295 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2497 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3312 u124 124),Z6833,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R (R Z6861 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),Z4472,Z7753,(R u84 Z1023 84)⟩,⟨Z1799,Z5426,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3653,(R (R Z7180 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1205,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1205,Z1205⟩,⟨(R Z1976 u104 104),Z5516,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2734,(R (R Z5999 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3873,(R (R Z7372 u40 40) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z4811,Z1394,Z1394⟩,⟨Z2220,Z5604,Z2220,Z2220⟩,⟨Z2877,Z6412,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z716 78),Z4239,(R Z7640 u88 88),(R u78 Z716 78)⟩,⟨(R u29 Z1556 29),Z5213,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z5715,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,Z6644,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R (R Z6963 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z4524 u103 103),(R (R Z7798 u40 40) u104 104),(R u93 Z1076 93)⟩,⟨Z1833,Z5452,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z5822 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3712,Z7255,(R u78 Z282 78)⟩,⟨(R u93 Z1286 93),Z4691,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5535,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2773,Z6084,Z2773,Z2773⟩⟩,⟨⟨Z495,Z3984,Z7395,Z495⟩,⟨(R u12 Z1425 12),Z4838,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2243,Z5633,Z2243,Z2243⟩,⟨(R Z2967 u60 60),(R Z6472 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4330,(R (R (R Z7666 u40 40) u88 88) u104 104),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1594 93),Z5242,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2396 45),Z5733,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3258,Z6753,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,Z7017,(R u1 Z90 1)⟩,⟨Z1140,(R Z4558 u103 103),(R (R Z7814 u40 40) u104 104),Z1140⟩,⟨(R Z1866 u104 104),Z5472,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2605 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3760,Z7323,Z320⟩,⟨Z1343,Z4716,Z1343,Z1343⟩,⟨Z2171,(R (R Z5556 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2801,(R (R Z6204 u40 40) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z558,Z4023,(R (R Z7542 u40 40) u104 104),Z558⟩,⟨(R u29 Z1483 29),Z4858,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5657,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3018,Z6533,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4368,(R (R Z7697 u40 40) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,Z5749,Z2473,Z2473⟩,⟨(R Z3286 u60 60),Z6802,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R Z7117 u88 88),(R u65 Z129 65)⟩,⟨Z1171,Z4606,Z1171,Z1171⟩,⟨(R Z1947 u40 40),(R (R Z5496 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u84 Z2661 84),Z5865,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z352 u103 103),Z3818,Z7346,(R Z352 u103 103)⟩,⟨Z1370,Z4775,Z1370,Z1370⟩,⟨Z2192,Z5576,Z2192,Z2192⟩,⟨(R Z2839 u103 103),Z6280,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4200,(R (R Z7589 u40 40) u104 104),(R u12 Z575 12)⟩,⟨(R u29 Z1505 29),Z4887,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z5688,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,Z6584,Z3051,Z3051⟩⟩,⟨⟨(R Z958 u20 20),Z4418,Z7732,(R Z958 u20 20)⟩,⟨Z1754,Z5302,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3316 u124 124),Z6838,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,Z6865,(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),Z4490,(R (R Z7769 u40 40) u104 104),(R u84 Z1030 84)⟩,⟨(R Z1813 u103 103),Z5433,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z5808 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,Z7187,(R u65 Z233 65)⟩,⟨Z1215,(R Z4647 u103 103),Z1215,Z1215⟩,⟨(R Z1998 u40 40),Z5521,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2748,Z6008,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R (R Z7376 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1402,Z4819,Z1402,Z1402⟩,⟨Z2225,Z5611,Z2225,Z2225⟩,⟨(R (R Z2891 u88 88) u104 104),Z6428,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4244 u60 60) u124 124),(R Z7649 u88 88),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5720,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3209,Z6664,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R Z6979 u88 88),(R u1 Z45 1)⟩,⟨Z1091,Z4535,(R (R Z7802 u40 40) u104 104),Z1091⟩,⟨(R Z1844 u40 40),Z5458,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2577 49),(R Z5827 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3719,(R (R Z7265 u40 40) u104 104),(R u78 Z287 78)⟩,⟨(R u93 Z1299 93),(R (R Z4698 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z5539 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2778,Z6132,Z2778,Z2778⟩⟩,⟨⟨(R Z509 u76 76),Z3994,(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z509 u76 76)⟩,⟨(R u84 Z1444 84),(R (R Z4846 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u12 Z2251 12),(R (R Z5640 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,(R Z6488 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z786 16),(R Z4340 u103 103),(R Z7675 u88 88),(R u16 Z786 16)⟩,⟨Z1624,Z5253,Z1624,Z1624⟩,⟨(R u109 Z2411 109),Z5737,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3263,Z6763,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R (R Z7060 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R (R Z4578 u60 60) u124 124),Z7821,(R Z1144 u88 88)⟩,⟨Z1871,(R (R Z5478 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z5849,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,Z3765,Z7330,Z328⟩,⟨Z1348,(R (R Z4723 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2176,(R Z5561 u103 103),Z2176,Z2176⟩,⟨Z2815,Z6224,Z2815,Z2815⟩⟩,⟨⟨(R Z562 u76 76),Z4035,Z7547,(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z4869,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5662,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z6543,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4382,(R (R Z7706 u40 40) u104 104),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5281,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5758 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3298,(R Z6822 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3616,(R (R Z7137 u40 40) u104 104),(R u12 Z159 12)⟩,⟨Z1187,(R (R Z4612 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1956,(R (R Z5500 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u84 Z2673 84),(R (R Z5869 u60 60) u124 124),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z356,Z3829,Z7351,Z356⟩,⟨Z1380,(R (R Z4781 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2203,Z5580,Z2203,Z2203⟩,⟨Z2844,Z6360,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z579 12),Z4212,(R (R Z7606 u40 40) u104 104),(R u12 Z579 12)⟩,⟨(R u93 Z1528 93),(R (R Z4895 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z5697,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6600,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4427,Z7736,(R u84 Z967 84)⟩,⟨Z1760,Z5306,Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,Z6842,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37971 ok37971)
