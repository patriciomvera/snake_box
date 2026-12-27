import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15906676941) (lf 7305649324896429572116) (lf 57349)) (node (lf 10330573028832560988180) (lf 878307490117713936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 8264898033328603856920) (lf 1515577) (lf 1515577)) (node (lf 7718232147) (lf 112162266251316) (lf 7718232147) (lf 7718232147))) (node (node (lf 13745036271621) (lf 7986913337) (lf 118760544075846) (lf 13745036271621)) (node (lf 88255274414894044026257412) (lf 954870333990141982) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 6641611578635998052380) (lf 12953559213) (lf 12953559213)) (node (lf 8191327264458147414166) (lf 15838699628) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7527046280383705464964) (lf 3473693) (lf 8560118003799113007142) (lf 7527046280383705464964)) (node (lf 11745452171) (lf 954875276826345539) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 98966650126366) (lf 1630279) (lf 1630279)) (node (lf 6510321749) (lf 1153022668803866632) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321931657363) (lf 3359055) (lf 8560262142076933308496) (lf 86321931657363)) (node (lf 16308936883) (lf 6715389541134645952528) (lf 16308936883) (lf 16308936883)) (node (lf 15772262603) (lf 95669054717996) (lf 15772262603) (lf 15772262603)) (node (lf 1876069) (lf 1153040261258608652) (lf 1876069) (lf 1876069)))) (node (node (node (lf 7158066364012550996100) (lf 17248936169) (lf 134150485868566) (lf 7158066364012550996100)) (node (lf 7969822186296669536392) (lf 878297595049787416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639449) (lf 7084360455804573614104) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 117659958689846) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 110511187370117) (lf 140753999085758) (lf 130856380121176) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 11274838056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 100066027552796) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332425) (lf 78074452492296) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 96216999387271) (lf 3260711) (lf 7969876246530466807864) (lf 96216999387271)) (node (lf 11611185293) (lf 15033983072) (lf 11611185293) (lf 11611185293)) (node (lf 57729259987013) (lf 116558836432926) (lf 57729259987013) (lf 57729259987013)) (node (lf 778327) (lf 9002947931467330224136) (lf 778327) (lf 778327))) (node (node (lf 6641530511650192507012) (lf 3490135) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 7379508356586416799760) (lf 99517816152213) (lf 99517816152213)) (node (lf 112713566560397) (lf 7527172396562072010796) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676901) (lf 134149948997646) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 10000375941) (lf 1990771) (lf 134151425392676) (lf 10000375941)) (node (lf 85837127663780156267462668) (lf 783715955829489692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 833265998702641304) (lf 112160387203096) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8117540287063797563540) (lf 123158187999296) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 13624254603) (lf 3514795) (lf 17181868148) (lf 13624254603)) (node (lf 31338833174537) (lf 864786796906020910) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559293) (lf 117658213859356) (lf 17248559293) (lf 17248559293)) (node (lf 119311441666201) (lf 101164197019656) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 10035389073414974177288) (lf 3359031) (lf 9076770962947600744504) (lf 10035389073414974177288)) (node (lf 11745419407) (lf 6420169578360718196752) (lf 11745419407) (lf 11745419407)) (node (lf 57729796874249) (lf 8264925063722461151272) (lf 57729796874249) (lf 57729796874249)) (node (lf 1585320401457315920) (lf 6789068428839538032652) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 100615582834835) (lf 3539297) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 109960827043856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7449665551) (lf 7084369475098456277038) (lf 7449665551) (lf 7449665551)) (node (lf 15638257831) (lf 1153012773601722382) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 4765048839) (lf 1103514964915290292) (lf 118759604551736) (lf 4765048839)) (node (lf 999903581552459926) (lf 10469531676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 6346436651858344083484) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215052822) (lf 10403020812) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 86321394720907) (lf 3457297) (lf 9076680879959936892964) (lf 86321394720907)) (node (lf 128104447402121) (lf 12215148598) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 8264916051025648255006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778323) (lf 9002749773083725561864) (lf 778323) (lf 778323))) (node (node (lf 10134659219) (lf 3522881) (lf 8707800059272789360708) (lf 10134659219)) (node (lf 12953428137) (lf 7526983229984559317008) (lf 12953428137) (lf 12953428137)) (node (lf 128107668906181) (lf 7527172394363048755240) (lf 128107668906181) (lf 128107668906181)) (node (lf 106994141370981130044981282) (lf 7231862344203410636812) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 6198817661073102192664) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750363153) (lf 116559910174766) (lf 53331750363153) (lf 53331750363153)) (node (lf 1925227) (lf 1153049057485979662) (lf 1925227) (lf 1925227))))) (node (node (node (node (lf 1204357) (lf 1067481769849749676) (lf 7969822183543728963604) (lf 1204357)) (node (lf 101715094462613) (lf 918813493921603600) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655861) (lf 7084324427007554584600) (lf 3825655861) (lf 3825655861)) (node (lf 14295916691) (lf 123157382692916) (lf 14295916691) (lf 14295916691))) (node (node (lf 79790579942186610048679940) (lf 7852597337) (lf 134153707094086) (lf 79790579942186610048679940)) (node (lf 99517413499013) (lf 774711505823563816) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 7895990175650529263644) (lf 12684992669) (lf 12684992669)) (node (lf 9076798001593970114710) (lf 16509788278) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1171471) (lf 3408159) (lf 8781587019075087368230) (lf 1171471)) (node (lf 59926403964965) (lf 13691805772) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 100066161770526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6241820701) (lf 8560172030501967134728) (lf 6241820701) (lf 6241820701))) (node (node (lf 117108525670547) (lf 3211601) (lf 1153051260938453072) (lf 117108525670547)) (node (lf 1482805) (lf 7822194185559232315408) (lf 1482805) (lf 1482805)) (node (lf 1679437) (lf 7822230229749414133804) (lf 1679437) (lf 1679437)) (node (lf 7047258149) (lf 6789077437138304417806) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 1153012774138593302) (lf 2483101701)) (node (lf 253979) (lf 954846689523949592) (lf 253979) (lf 253979)) (node (lf 3825541145) (lf 8264961083723387158552) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 7896107289032050409536) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 110512261243017) (lf 2105569) (lf 129757942218856) (lf 110512261243017)) (node (lf 127005338443943) (lf 810742501865848876) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564847) (lf 7896071240443822080028) (lf 1564847) (lf 1564847)) (node (lf 48933972287513) (lf 7231763262812585050120) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 6420178585566483398790) (lf 3375405) (lf 9076680890955053170744) (lf 6420178585566483398790)) (node (lf 130303739076749) (lf 6346364587667236257808) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 6641602578033813061672) (lf 44535120453641) (lf 44535120453641)) (node (lf 1843423) (lf 8707908112678497615880) (lf 1843423) (lf 1843423))) (node (node (lf 7822230220957683957892) (lf 3391835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 7084369458605781860368) (lf 103916265447573) (lf 103916265447573)) (node (lf 121509793800333) (lf 112161729380396) (lf 121509793800333) (lf 121509793800333)) (node (lf 9003074085041038983332) (lf 6789140487533087719438) (lf 9003074085041038983332) (lf 9003074085041038983332)))) (node (node (node (lf 13221666949) (lf 16443662515) (lf 108862791794726) (lf 13221666949)) (node (lf 990895282651873428) (lf 864780749122306076) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499763) (lf 117657945423896) (lf 499763) (lf 499763)) (node (lf 9003002018649834291348) (lf 117661166649416) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 7453250302387237781643) (lf 3211529) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 57728185999397) (lf 11678277678) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 6715371534432717832222) (lf 581699) (lf 581699)) (node (lf 123709622395033) (lf 118756383326216) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79724190736521) (lf 3506487) (lf 9076843020541638803512) (lf 79724190736521)) (node (lf 131403384971407) (lf 7379400270195359711248) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125765) (lf 7527082322370501181480) (lf 119310502125765) (lf 119310502125765)) (node (lf 141302345490641) (lf 91268860657676) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 118208171548823) (lf 3178857) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930791) (lf 8265096187314162008080) (lf 34638441930791) (lf 34638441930791)) (node (lf 12322920488879407022094) (lf 8264961095818015064110) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577781959) (lf 7305793436785970806798) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 13355786375) (lf 7986896983) (lf 134152767569976) (lf 13355786375)) (node (lf 319523) (lf 878296495940796446) (lf 319523) (lf 319523)) (node (lf 1564827) (lf 7527028272577902870556) (lf 1564827) (lf 1564827)) (node (lf 122610110881991) (lf 11007123492) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 112711552835723) (lf 3490067) (lf 8707908128071660404772) (lf 112711552835723)) (node (lf 101716168319113) (lf 918841539252813888) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713432342661) (lf 7379481342685233922078) (lf 112713432342661) (lf 112713432342661)) (node (lf 104576584825608356753915930) (lf 7674593206973476683784) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 1153040265016705092) (lf 7748434236364146507923)) (node (lf 1417361) (lf 6346436645261274316816) (lf 1417361) (lf 1417361)) (node (lf 119311039013001) (lf 109962437656616) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876163) (lf 7231952416195958210572) (lf 1876163) (lf 1876163))) (node (node (lf 7896026205551422750854) (lf 3375481) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 6715326495137909162008) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912724066449) (lf 8264961099116549947444) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943819) (lf 7674521155976508391444) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 1204359) (lf 16040943791) (lf 7969885233938512265236) (lf 1204359)) (node (lf 119309428007063) (lf 963849490866397200) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772715033) (lf 94568200896536) (lf 31339772715033) (lf 31339772715033)) (node (lf 46734814781461) (lf 8265006136212335362102) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 79791760605869320014209028) (lf 1693418338862694456) (lf 127557308317776) (lf 79791760605869320014209028)) (node (lf 8412526040113757855906) (lf 864783498371137576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 7084360458003596869660) (lf 4362592303) (lf 4362592303)) (node (lf 5973401685) (lf 936857582399258694) (lf 5973401685) (lf 5973401685))) (node (node (lf 2080514063) (lf 3522847) (lf 1153040263003439142) (lf 2080514063)) (node (lf 11068532865973856059428) (lf 14228414548) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575462789314) (lf 7896071241543333707806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101304989) (lf 7969885227341442498568) (lf 15101304989) (lf 15101304989))) (node (node (lf 117108525703317) (lf 3424597) (lf 9076843038133824847960) (lf 117108525703317)) (node (lf 64325255864357) (lf 7084333429808762830864) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928820162573) (lf 7822239236948668891180) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852564549) (lf 101164599672846) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 4630618117) (lf 17248919761) (lf 91270471270436) (lf 4630618117)) (node (lf 1302683) (lf 10939990040) (lf 1302683) (lf 1302683)) (node (lf 106115288719529) (lf 7896071238244798824472) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510599237781) (lf 7896125303430559924288) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 7379454317793297612932) (lf 3162371) (lf 17181769832) (lf 7379454317793297612932)) (node (lf 8486322024707362447522) (lf 900827139401121836) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 7822320292945868685340) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510288921) (lf 81372987424776) (lf 6510288921) (lf 6510288921))) (node (node (lf 783713206245908614) (lf 3359023) (lf 8781541992974418231352) (lf 783713206245908614)) (node (lf 61026049777679) (lf 7084234350616960499728) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852101) (lf 7527046293573482151976) (lf 48933703852101) (lf 48933703852101)) (node (lf 1826975) (lf 8781713103371979554824) (lf 1826975) (lf 1826975))) (node (node (lf 47830836387863) (lf 3539291) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 8264961079325340647440) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707800064226900869260) (lf 8265105209906579554348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927751) (lf 8781388847497343172622) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 1006706695) (lf 2007157) (lf 129753513033766) (lf 1006706695)) (node (lf 10551816850382935736334) (lf 900827138327379996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516147) (lf 6420178592157042720796) (lf 516147) (lf 516147)) (node (lf 48934106488855) (lf 117661435084876) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 24740152582149) (lf 3326217) (lf 7305739405685070168100) (lf 24740152582149)) (node (lf 11342766245) (lf 864790095440904244) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 7822176178857304195102) (lf 1630403) (lf 1630403)) (node (lf 977398781112287384) (lf 134149546344456) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 14026940559) (lf 3473723) (lf 1153055657374416952) (lf 14026940559)) (node (lf 11745468561) (lf 85771570872336) (lf 11745468561) (lf 11745468561)) (node (lf 128107132035271) (lf 7379517376979811090472) (lf 128107132035271) (lf 128107132035271)) (node (lf 141302345441489) (lf 114358605185036) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 100615985488019) (lf 3178861) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 6346382606463792283672) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223437) (lf 7822284274044454305838) (lf 6510223437) (lf 6510223437)) (node (lf 1908841) (lf 7969885230639977381902) (lf 1908841) (lf 1908841)))) (node (node (node (lf 11208417415) (lf 16577880279) (lf 114362363281476) (lf 11208417415)) (node (lf 1466531) (lf 810737553727979550) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 6420241642551826022428) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 13154345028) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 112710479126669) (lf 3211543) (lf 8781713118765142343716) (lf 112710479126669)) (node (lf 15637881001) (lf 13087801408) (lf 15637881001) (lf 15637881001)) (node (lf 125908377247941) (lf 8264925058224903012382) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810587) (lf 9002758780282980319240) (lf 1810587) (lf 1810587))) (node (node (lf 29139004497941) (lf 3260743) (lf 8560226107782356140102) (lf 29139004497941)) (node (lf 1581201) (lf 7379454313390888255504) (lf 1581201) (lf 1581201)) (node (lf 8560226109437932765320) (lf 8265096200508301541416) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892547) (lf 1153022669072302092) (lf 1892547) (lf 1892547))) (node (node (lf 48929945346069) (lf 3187075) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418967) (lf 7822131139562495524888) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101206729) (lf 8265006135112823734324) (lf 15101206729) (lf 15101206729)) (node (lf 59930564993069) (lf 107762072190996) (lf 59930564993069) (lf 59930564993069))))) (node (node (node (node (lf 1335435) (lf 16040943791) (lf 108861718052886) (lf 1335435)) (node (lf 119309428007049) (lf 734172511369134104) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542169) (lf 7822203197156533583896) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400632900) (lf 8265060179407863906358) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110511187370119) (lf 17249001711) (lf 135253889826896) (lf 110511187370119)) (node (lf 1368103) (lf 918841537642201128) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 8264952078723155656732) (lf 4228243487) (lf 4228243487)) (node (lf 53332287348761) (lf 1098992666543030352) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 3154370575) (lf 3260709) (lf 1153051258119880742) (lf 3154370575)) (node (lf 15906218155) (lf 14362001475) (lf 15906218155) (lf 15906218155)) (node (lf 1035945575395639430) (lf 7896125284738862252062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911))) (node (node (lf 99516339626117) (lf 3359063) (lf 1153055659521900632) (lf 99516339626117)) (node (lf 93091568025198314593222676) (lf 8264925050528321617936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939109294114947084) (lf 7527136367765052981292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241477) (lf 118756785979406) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 9463472261) (lf 2105577) (lf 118758262374436) (lf 9463472261)) (node (lf 10478020865789331144716) (lf 711654507528044572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703129) (lf 7896107267041817853976) (lf 106115288703129) (lf 106115288703129)) (node (lf 134705007206597) (lf 8265096213702441074752) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 1006739467) (lf 3293443) (lf 134156391448686) (lf 1006739467)) (node (lf 1384489) (lf 11543273516) (lf 1384489) (lf 1384489)) (node (lf 175926223011896) (lf 8265060165114212745244) (lf 175926223011896) (lf 175926223011896)) (node (lf 119311441764553) (lf 7305586267904576503816) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 44531361898509) (lf 3506479) (lf 9002947957855609290808) (lf 44531361898509)) (node (lf 11142328850567594819598) (lf 7895891089861657165840) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933166948361) (lf 6715398561528040243240) (lf 48933166948361) (lf 48933166948361)) (node (lf 12986944728738600517712) (lf 6789041407241773760524) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 47832447049751) (lf 3440993) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 7822284257551779889168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449747527) (lf 7379508373079091216430) (lf 7449747527) (lf 7449747527)) (node (lf 6912794663) (lf 7674593210272011567118) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 1543626759) (lf 134705544077493) (lf 17181229094) (lf 1543626759)) (node (lf 86441664369572064459407374) (lf 954848888547205148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417835) (lf 7822131141761518780444) (lf 417835) (lf 417835)) (node (lf 103367511432038939215151174) (lf 123159530176596) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 24740957888517) (lf 3244301) (lf 9002839860469435924516) (lf 24740957888517)) (node (lf 12416524455) (lf 12080930868) (lf 12416524455) (lf 12416524455)) (node (lf 46734412161093) (lf 6641602572536254922782) (lf 46734412161093) (lf 46734412161093)) (node (lf 761939) (lf 6789140484234552836104) (lf 761939) (lf 761939))) (node (node (lf 14026940553) (lf 3408193) (lf 9002902928456405270596) (lf 14026940553)) (node (lf 1433769) (lf 6641539514444890226704) (lf 1433769) (lf 1433769)) (node (lf 128106595147913) (lf 7527136365566029725736) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153045214564942032) (lf 130851279847436) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 118208171532423) (lf 3162479) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7379400274593406222360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223377) (lf 109962840309806) (lf 6510223377) (lf 6510223377)) (node (lf 15638241481) (lf 1153035863346249742) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1122313) (lf 16577650871) (lf 134153572876356) (lf 1122313)) (node (lf 55528894341157) (lf 900806791725080606) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074925) (lf 7527046286976412385308) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 14496784472) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112711552835717) (lf 3522841) (lf 1153055656032239652) (lf 112711552835717)) (node (lf 3154485291) (lf 13423108168) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7379508364282998194206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1728715) (lf 7674674271766769500168) (lf 1728715) (lf 1728715))) (node (node (lf 46732801187861) (lf 3539273) (lf 9002983994349209714758) (lf 46732801187861)) (node (lf 7717953587) (lf 8264898028930557345808) (lf 7717953587) (lf 7717953587)) (node (lf 1663051) (lf 123156577386536) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 7969930265536739541004) (lf 1925283) (lf 1925283))) (node (node (lf 31337759285257) (lf 684626312694005776) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 6641584554839210524696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229187940496) (lf 8265042163909842763828) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1639370194860736556) (lf 129752305074196) (lf 1639370194860736556) (lf 1639370194860736556)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15906676909) (lf 7231952420594004721684) (lf 77978150488493595035746308)) (node (lf 10330573028832560988168) (lf 900799095143424016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 92369177608216) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151123) (lf 116560312827956) (lf 5839151123) (lf 5839151123))) (node (node (lf 22541666230281) (lf 7986815065) (lf 127556637229126) (lf 22541666230281)) (node (lf 99517413531813) (lf 10940039198) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 6715398554930970476572) (lf 12953559197) (lf 12953559197)) (node (lf 9076798002144061571222) (lf 16375832692) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7527046286980976582794) (lf 3490077) (lf 1153022670817132582) (lf 7527046286980976582794)) (node (lf 15772016811) (lf 963882476215304259) (lf 15772016811) (lf 15772016811)) (node (lf 5839069255) (lf 7084369466302363254814) (lf 5839069255) (lf 5839069255)) (node (lf 6510321741) (lf 7305793433487435923464) (lf 6510321741) (lf 6510321741))) (node (node (lf 99516071190675) (lf 3457359) (lf 8707836094666878156880) (lf 99516071190675)) (node (lf 12282388627) (lf 7084324422609508073488) (lf 12282388627) (lf 12282388627)) (node (lf 13758980235) (lf 6715425585324827770924) (lf 13758980235) (lf 13758980235)) (node (lf 7315726437) (lf 1153051256375050252) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 1089541) (lf 16040927441) (lf 135249997512726) (lf 1089541)) (node (lf 972878684850667656) (lf 810737553325326360) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953443865) (lf 7379508360984463310872) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311307530437) (lf 123157516910646) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 92919001391241) (lf 140753998954686) (lf 134154915053656) (lf 92919001391241)) (node (lf 88859811120682653817520134) (lf 13087604776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 7379562406379015110684) (lf 12819292319) (lf 12819292319)) (node (lf 6510288981) (lf 6051171642093026263048) (lf 6510288981) (lf 6510288981))) (node (node (lf 96217938927759) (lf 3309863) (lf 8560172056890246201400) (lf 96217938927759)) (node (lf 15906218149) (lf 5756068777307456864272) (lf 15906218149) (lf 15906218149)) (node (lf 40136939708425) (lf 8265105202209998159902) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054815) (lf 1153035862943596552) (lf 6376054815) (lf 6376054815))) (node (node (lf 7822122132367603810436) (lf 3539287) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322573477) (lf 7527082309176361648144) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510062301381) (lf 8265042159511796252716) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443547845) (lf 135249460641806) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 11074117765) (lf 7986913395) (lf 135250937036836) (lf 11074117765)) (node (lf 103914386137229) (lf 878297595318222876) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495894168) (lf 7896161310237346398232) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406036) (lf 7822338331533634011208) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 11476787339) (lf 3547567) (lf 17181884534) (lf 11476787339)) (node (lf 57728185999399) (lf 878307492130979886) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 123155772080156) (lf 17248559289) (lf 17248559289)) (node (lf 123709622493385) (lf 107761266884616) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1225023080250851340) (lf 3408183) (lf 1153040264211398712) (lf 1225023080250851340)) (node (lf 16040452263) (lf 6641530507245635469328) (lf 16040452263) (lf 16040452263)) (node (lf 57730333745161) (lf 95668786282536) (lf 57730333745161) (lf 57730333745161)) (node (lf 1585320401323098192) (lf 7231790286609372577804) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 118207768879251) (lf 3162467) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7822338300747308433424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12322920488879407054918) (lf 7379517380278345973806) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577847527) (lf 7674674275065304383502) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 9597689991) (lf 1103514964915290292) (lf 127555697705016) (lf 9597689991)) (node (lf 999903581552459918) (lf 13087506460) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 6641584557038233780252) (lf 1548443) (lf 1548443)) (node (lf 119311441748167) (lf 9396248588) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 112709673787531) (lf 3490065) (lf 7969885242734605287460) (lf 112709673787531)) (node (lf 12416524453) (lf 12214362166) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115943859833552900) (lf 94568603549726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778315) (lf 1153011673687425032) (lf 778315) (lf 778315))) (node (node (lf 14161191059) (lf 3547567) (lf 9002947964452679057476) (lf 14161191059)) (node (lf 1417385) (lf 7822131135164449013776) (lf 1417385) (lf 1417385)) (node (lf 119310502109321) (lf 7822320299542938452008) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 7231871351402665394188) (lf 1892581) (lf 1892581))) (node (node (lf 7896026205551489900690) (lf 3539315) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669491) (lf 6346391613663047041048) (lf 135802102669491) (lf 135802102669491)) (node (lf 12396644407632368042000) (lf 117659421818926) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449976939) (lf 1153051256509267982) (lf 7449976939) (lf 7449976939))))) (node (node (node (node (lf 1335429) (lf 1957999) (lf 8560117993903508357140) (lf 1335429)) (node (lf 119307280507029) (lf 918841536031588368) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558569) (lf 7527046284777389129752) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430134419) (lf 7379562420672666271798) (lf 14430134419) (lf 14430134419))) (node (node (lf 79791760605864921497911300) (lf 7852597305) (lf 135253218738246) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 878296496611885096) (lf 125906229502117) (lf 125906229502117)) (node (lf 864795044384964764) (lf 8264925057125391384604) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1777753) (lf 2097307) (lf 1777753) (lf 1777753))) (node (node (lf 25839664226315) (lf 3440927) (lf 9002947947960004640806) (lf 25839664226315)) (node (lf 59927477723173) (lf 963886874261880899) (lf 59927477723173) (lf 59927477723173)) (node (lf 127008023060679) (lf 7379562407478526738462) (lf 127008023060679) (lf 127008023060679)) (node (lf 6241755165) (lf 9002893888271801679880) (lf 6241755165) (lf 6241755165))) (node (node (lf 117110136283283) (lf 3244369) (lf 1153052360450097232) (lf 117110136283283)) (node (lf 29140480991253) (lf 94567664025616) (lf 29140480991253) (lf 29140480991253)) (node (lf 42336231399437) (lf 8264952087519248678956) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852630117) (lf 1153003977508569102) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 4630585349) (lf 1958097) (lf 7305739397988488773654) (lf 4630585349)) (node (lf 221203) (lf 954870333587488792) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 100065759117336) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 6198790635083801870468) (lf 2105537) (lf 130857453863016) (lf 6198790635083801870468)) (node (lf 100616656707719) (lf 819749701120606252) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564831) (lf 8265006121918684200988) (lf 1564831) (lf 1564831)) (node (lf 5973385241) (lf 7969633025762309292040) (lf 5973385241) (lf 5973385241))) (node (node (lf 711647915559436422) (lf 3391789) (lf 7674737348549831868472) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 6420151563962208682000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 6715389554328785485864) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321375) (lf 8781695088973470040072) (lf 15101321375) (lf 15101321375))) (node (node (lf 7822230220957885309060) (lf 3440987) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 7379517363785671557136) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886822541) (lf 7896161321232462676012) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944167) (lf 7305649321597894688782) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 13221798021) (lf 16577880275) (lf 114360350015526) (lf 13221798021)) (node (lf 990895282651873420) (lf 878307490923020316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499755) (lf 123155503644696) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 123158724870216) (lf 1761367) (lf 1761367))) (node (node (lf 1155085) (lf 3227913) (lf 8707610890496253411364) (lf 1155085)) (node (lf 57727112224777) (lf 11677491246) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 7084306415907579953182) (lf 614467) (lf 614467)) (node (lf 1008925627905638600) (lf 127552476479496) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 9731956877) (lf 3522871) (lf 1153049060304551992) (lf 9731956877)) (node (lf 131403384938639) (lf 7526974222785304559632) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 8264952085320225423400) (lf 128106595147973) (lf 128106595147973)) (node (lf 123709890961617) (lf 101164465455116) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 100615582834823) (lf 3211625) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 116557896908816) (lf 31339772698647) (lf 31339772698647)) (node (lf 12322920488879004368910) (lf 100067235512366) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577781927) (lf 7969876223440722624526) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 10134610055) (lf 7986798679) (lf 135252279214136) (lf 10134610055)) (node (lf 1351843) (lf 783715955963707422) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 7822176177757792567324) (lf 1466539) (lf 1466539)) (node (lf 122610110881943) (lf 11006861348) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 86321394720901) (lf 3195157) (lf 8781695104366632828964) (lf 86321394720901)) (node (lf 128105521160357) (lf 12885426211) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377215173) (lf 7527055295275178770462) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827037) (lf 7969741112153366380552) (lf 1827037) (lf 1827037))) (node (node (lf 1220629) (lf 3293509) (lf 1153049061109858372) (lf 1220629)) (node (lf 12953395345) (lf 6641584550441164013584) (lf 12953395345) (lf 12953395345)) (node (lf 128107132035209) (lf 7822338313941447966760) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876131) (lf 7674674273965792755724) (lf 1876131) (lf 1876131))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 7084261376612771282968) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206733) (lf 100067638165556) (lf 15101206733) (lf 15101206733)) (node (lf 16040943787) (lf 90169885884436) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 1335431) (lf 1958119) (lf 90170020102166) (lf 1335431)) (node (lf 101715094446217) (lf 10939924496) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655849) (lf 7084333434206809341976) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610181) (lf 105565330604086) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 84122371432583) (lf 1693418338057388088) (lf 129756331606096) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 900812295390167080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 7379508363183486566428) (lf 4362592287) (lf 4362592287)) (node (lf 48934106603545) (lf 972886379418288198) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 3154255887) (lf 3178789) (lf 8707908129171172032550) (lf 3154255887)) (node (lf 11068532865973856059404) (lf 14227767363) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 963880284776317062) (lf 8265006123018195828766) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 14832804045) (lf 8560181037701221892104) (lf 14832804045) (lf 14832804045))) (node (node (lf 99516071190661) (lf 3473749) (lf 1153049062452035672) (lf 99516071190661)) (node (lf 64324987297813) (lf 7379481334988652527632) (lf 64324987297813) (lf 64324987297813)) (node (lf 59928551661581) (lf 7896026213243641315372) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852564517) (lf 107761669537806) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 2483200005) (lf 2105581) (lf 101166076067876) (lf 2483200005)) (node (lf 1269907) (lf 10201096216) (lf 1269907) (lf 1269907)) (node (lf 106115288719513) (lf 105563317338136) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704738771141) (lf 8265060184905422045248) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 7379454317793767399558) (lf 3195139) (lf 130857722298476) (lf 7379454317793767399558)) (node (lf 8486285992611741450374) (lf 918828892922937388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 109961632350236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 5973286937) (lf 7674512142180183867400) (lf 5973286937) (lf 5973286937))) (node (node (lf 783713206178758790) (lf 3408175) (lf 9002902921859335503928) (lf 783713206178758790)) (node (lf 11142112669538808283150) (lf 7379382255796850196496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874309) (lf 7822194198753371848744) (lf 57729796874309) (lf 57729796874309)) (node (lf 1843297) (lf 1153051256106614792) (lf 1843297) (lf 1843297))) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702859460773) (lf 100065222246416) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854109071898132620) (lf 117659287601196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927719) (lf 1153011674090078222) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 1543577607) (lf 64329148440629) (lf 130853024677926) (lf 1543577607)) (node (lf 10551960965571011592206) (lf 918823944650850332) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516139) (lf 6641539521041959993372) (lf 516139) (lf 516139)) (node (lf 65426915254295) (lf 123158993305676) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 24740957921293) (lf 3358987) (lf 7969822192339821985828) (lf 24740957921293)) (node (lf 101716168335525) (lf 918833290969448500) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 8264898036627138740254) (lf 1663171) (lf 1663171)) (node (lf 1008925627905540248) (lf 135249057988616) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9731940489) (lf 3506491) (lf 7674737355146901635140) (lf 9731940489)) (node (lf 1433773) (lf 6198817656675055681552) (lf 1433773) (lf 1433773)) (node (lf 114912455614601) (lf 8264961092519480180776) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445746397716005191888) (lf 118756651761676) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 118208171532435) (lf 3244397) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 6420169582758764707864) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436448785) (lf 7896071250339426730030) (lf 5436448785) (lf 5436448785)) (node (lf 7047028777) (lf 8560181040999756775438) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 13355901063) (lf 16577880247) (lf 118760409858116) (lf 13355901063)) (node (lf 29140078370853) (lf 819744752982736926) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 6641602571436743295004) (lf 4362575925) (lf 4362575925)) (node (lf 135804116164807) (lf 13288824902) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 112711552868493) (lf 3277079) (lf 1153051257985663012) (lf 112711552868493)) (node (lf 15637749897) (lf 918844280247222339) (lf 15637749897) (lf 15637749897)) (node (lf 117111747289221) (lf 95668115193886) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827027) (lf 1153012773199069192) (lf 1827027) (lf 1827027))) (node (node (lf 46731190542357) (lf 3293511) (lf 9002947965552190685254) (lf 46731190542357)) (node (lf 864786797510852752) (lf 7527028265980833103888) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 8560262138234951729288) (lf 116559507521576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892515) (lf 7969876222341210996748) (lf 1892515) (lf 1892515))) (node (node (lf 31337759301641) (lf 3219847) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 8264852997332330070040) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085524113) (lf 105565196386356) (lf 123709085524113) (lf 123709085524113)) (node (lf 59930162339885) (lf 108861583835156) (lf 59930162339885) (lf 59930162339885))))) (node (node (node (node (lf 1597579) (lf 16040960233) (lf 114359276273686) (lf 1597579)) (node (lf 828746454143238280) (lf 702645109250031640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 8264925054926368129048) (lf 4362543157) (lf 4362543157)) (node (lf 102762089264516544363790356) (lf 112162400469046) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 84122371432581) (lf 17249001695) (lf 17181573200) (lf 84122371432581)) (node (lf 30239724216359) (lf 963862690173468712) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 98966515908636) (lf 12953575607) (lf 12953575607)) (node (lf 5973401673) (lf 140751448006736) (lf 5973401673) (lf 5973401673))) (node (node (lf 87420906365067) (lf 3309861) (lf 1153052357631524902) (lf 87420906365067)) (node (lf 95119232770189) (lf 14362894422) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 8265060166213724373022) (lf 1646665) (lf 1646665)) (node (lf 6510338135) (lf 8560226073697495678984) (lf 6510338135) (lf 6510338135))) (node (node (lf 117108525670533) (lf 3408215) (lf 9076897090125446414440) (lf 117108525670533)) (node (lf 101716973740197) (lf 95667175669776) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724082885) (lf 7822284272944942678060) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241445) (lf 127552879132686) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 10000343173) (lf 1908945) (lf 127554355527716) (lf 10000343173)) (node (lf 10478164980977407000588) (lf 878288799225069596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716973658265) (lf 109961363914776) (lf 101716973658265) (lf 101716973658265)) (node (lf 121510330671253) (lf 116561118134336) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 80396297311661228071944203) (lf 3326211) (lf 135255903092846) (lf 80396297311661228071944203)) (node (lf 31338833174565) (lf 13087637548) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575609) (lf 112160655638556) (lf 12953575609) (lf 12953575609)) (node (lf 119311441764505) (lf 7674521149379438624776) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 44531361898505) (lf 3522863) (lf 1153035866164822072) (lf 44531361898505)) (node (lf 11745452199) (lf 83572547584016) (lf 11745452199) (lf 11745452199)) (node (lf 57729259970569) (lf 7084333443002902364200) (lf 57729259970569) (lf 57729259970569)) (node (lf 12986944728738600517712) (lf 7674485122781442850828) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84023517438318590189256710) (lf 3473761) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 105562780467216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436399631) (lf 7896017207143898185774) (lf 5436399631) (lf 5436399631)) (node (lf 16040927463) (lf 8560036925811680657422) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 2617368583) (lf 134706416615636) (lf 107764488110136) (lf 2617368583)) (node (lf 122606218043535) (lf 963859940924637212) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558540946620442) (lf 7895918118056491204636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103366625961301253300994070) (lf 123159664394326) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 42334217805837) (lf 3293453) (lf 1153022670682914852) (lf 42334217805837)) (node (lf 11342766217) (lf 12080144436) (lf 11342766217) (lf 11342766217)) (node (lf 97926681115943860034904130) (lf 7084324430306089467934) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761931) (lf 7969732104954111623176) (lf 761931) (lf 761931))) (node (node (lf 936828446616682632) (lf 3440961) (lf 1153030369411907652) (lf 936828446616682632)) (node (lf 12953444497) (lf 6715326490739862650896) (lf 12953444497) (lf 12953444497)) (node (lf 119311039013061) (lf 7896071247040891846696) (lf 119311039013061) (lf 119311039013061)) (node (lf 1153045214564909264) (lf 134149814779916) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 118209782210711) (lf 3211631) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 7526974227183351070744) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 8265060175009817395246) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638241449) (lf 8560262105793049591822) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 13745036271623) (lf 1112522164304265398) (lf 135253084520516) (lf 13745036271623)) (node (lf 88253503491431971867082756) (lf 900827138461597726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074909) (lf 7822194192156302082076) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068439) (lf 14496522328) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 112711552966797) (lf 3375389) (lf 7231952430489609371686) (lf 112711552966797)) (node (lf 11745468587) (lf 13422362691) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 7527082316872943042590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663131) (lf 7969822176946659196936) (lf 1663131) (lf 1663131))) (node (node (lf 46732801122309) (lf 3391821) (lf 1153040265150922822) (lf 46732801122309)) (node (lf 3691405331) (lf 92368640737296) (lf 3691405331) (lf 3691405331)) (node (lf 630859) (lf 6641611587432091074604) (lf 630859) (lf 630859)) (node (lf 1990851) (lf 8560226075896518934540) (lf 1990851) (lf 1990851))) (node (node (lf 48929945329673) (lf 702640711203520528) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 6715371531134182948888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 109963242962996) (lf 1728595) (lf 1728595)) (node (lf 15906726093) (lf 134150351650836) (lf 15906726093) (lf 15906726093)))))) (node (node (node (node (node (lf 1106053) (lf 15906480301) (lf 7305739396888977145876) (lf 1106053)) (node (lf 10330573028832560971784) (lf 900799095143686160) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813353) (lf 6420241640352802766872) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867))) (node (node (lf 40133852274697) (lf 7986815033) (lf 129755660517446) (lf 40133852274697)) (node (lf 99517145063557) (lf 10603749406) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058221) (lf 7084333436405832597532) (lf 12685058221) (lf 12685058221)) (node (lf 9076770979996205891734) (lf 16509747227) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 7527046286980775231620) (lf 3522845) (lf 8560226090190170095654) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 13691543628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6912925767) (lf 7527091324072197799966) (lf 6912925767) (lf 6912925767)) (node (lf 6510321693) (lf 7674728314962298044424) (lf 6510321693) (lf 6510321693))) (node (node (lf 117108257235091) (lf 3490127) (lf 1153040265822011472) (lf 117108257235091)) (node (lf 16308953267) (lf 7379472327789397770256) (lf 16308953267) (lf 16308953267)) (node (lf 15772246155) (lf 7084360466799689891884) (lf 15772246155) (lf 15772246155)) (node (lf 7852597349) (lf 1153052355886694412) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 872488965) (lf 1958121) (lf 17181098006) (lf 872488965)) (node (lf 972878684850651272) (lf 918823944382414872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543145) (lf 98966247473176) (lf 4362543145) (lf 4362543145)) (node (lf 134704738771155) (lf 7527172407557188288576) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 110511187435657) (lf 140753462083774) (lf 135254426697816) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 783720904101576748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564855) (lf 7527136358968959959068) (lf 1564855) (lf 1564855)) (node (lf 53332287332377) (lf 6124958618387998687240) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 96217938911371) (lf 3326247) (lf 8707746009480191049784) (lf 96217938911371)) (node (lf 12684992653) (lf 5829855753602429288464) (lf 12684992653) (lf 12684992653)) (node (lf 48933703852103) (lf 117658348077086) (lf 48933703852103) (lf 48933703852103)) (node (lf 778271) (lf 8560262102494514708488) (lf 778271) (lf 778271))) (node (node (lf 7822230220957885309074) (lf 3211609) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322573461) (lf 7822230214356251344912) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306155323589) (lf 109962706092076) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547813) (lf 17181032462) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 13221601413) (lf 111830139851395719213236274) (lf 17181212708) (lf 13221601413)) (node (lf 846763051944411276) (lf 810737553593761820) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845361676440) (lf 116558433779736) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9002984002601856041108) (lf 112163608428616) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 13624270987) (lf 3383707) (lf 6789149506826970382372) (lf 13624270987)) (node (lf 57727112241161) (lf 963877534318641198) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 6346436652957855711262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709622493337) (lf 108860778528776) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1225023080250851336) (lf 3424567) (lf 8707908139066776682552) (lf 1225023080250851336)) (node (lf 16040452239) (lf 6715317483540607893520) (lf 16040452239) (lf 16040452239)) (node (lf 99135164195684672269221896) (lf 7084360464600666636328) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 123710025179345) (lf 7305577262904345001996) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 87421443301511) (lf 3195235) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 8265060158517142978576) (lf 1499191) (lf 1499191)) (node (lf 12322848423588385046542) (lf 7527091332868290822190) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040911047) (lf 8560117990604973473806) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 10134560903) (lf 134705476960436) (lf 129754720993336) (lf 10134560903)) (node (lf 8191210140077751713934) (lf 878294296917508126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 7084306414808068325404) (lf 1564851) (lf 1564851)) (node (lf 135804250415315) (lf 10403037198) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 95118293049483) (lf 3522833) (lf 8560181053094384680996) (lf 95118293049483)) (node (lf 11342749833) (lf 13087719478) (lf 11342749833) (lf 11342749833)) (node (lf 117111747322053) (lf 6715398556030482104350) (lf 117111747322053) (lf 117111747322053)) (node (lf 680011) (lf 6789149491433807593480) (lf 680011) (lf 680011))) (node (node (lf 12013723795) (lf 3178821) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 12953428113) (lf 8264852992934283558928) (lf 12953428113) (lf 12953428113)) (node (lf 128106595131529) (lf 7896107275837910876200) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925349) (lf 7305658327697637818380) (lf 1925349) (lf 1925349))) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 6420178589958019465240) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 123156980039726) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726091) (lf 1153052356020912142) (lf 15906726091) (lf 15906726091))))) (node (node (node (node (lf 1597573) (lf 1648378493627318318) (lf 8707691946493453205524) (lf 1597573)) (node (lf 101715094462601) (lf 954842291477176336) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558553) (lf 7822194189957278826520) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929188018558074372242) (lf 7527136373262611120182) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 79791760605869319544422404) (lf 7852466233) (lf 17181491270) (lf 79791760605869319544422404)) (node (lf 125906229436549) (lf 783718705078321192) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 95667980976156) (lf 1564735) (lf 1564735)) (node (lf 53332287348821) (lf 2097275) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 25839664226311) (lf 3473695) (lf 1153035864956862502) (lf 25839664226311)) (node (lf 59926403915789) (lf 963886881576763476) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 7527136360068471586846) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101305045) (lf 1153029265873731592) (lf 15101305045) (lf 15101305045))) (node (node (lf 86321931657349) (lf 3375445) (lf 1153055658985029712) (lf 86321931657349)) (node (lf 64324987412517) (lf 6641611572038928285712) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928820162629) (lf 98967589650476) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693637) (lf 90169483231246) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 1409392645) (lf 15906709713) (lf 7674674279463350894614) (lf 1409392645)) (node (lf 221195) (lf 963853888912908312) (lf 221195) (lf 221195)) (node (lf 101717107974313) (lf 7527136356769936703512) (lf 101717107974313) (lf 101717107974313)) (node (lf 121510599237829) (lf 109964048269376) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 7379382255801213173892) (lf 17248821441) (lf 134155988795496) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 864785697394393132) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 105563585773596) (lf 1581121) (lf 1581121)) (node (lf 6510288969) (lf 8559928836122088685576) (lf 6510288969) (lf 6510288969))) (node (node (lf 783705509597364358) (lf 3457325) (lf 7969885253729721565240) (lf 783705509597364358)) (node (lf 1433647) (lf 6641512492847125954576) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 7084324435803647606824) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827031) (lf 9003056017858387312648) (lf 1827031) (lf 1827031))) (node (node (lf 1237015) (lf 3473755) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7527091316375616405520) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132676) (lf 8265096202707324796972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274567) (lf 8560027918612425900046) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 7231862348606289805445) (lf 16577880243) (lf 118758396592166) (lf 7231862348606289805445)) (node (lf 8117414155484147122316) (lf 900809546141335580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 6198817663272125448220) (lf 499739) (lf 499739)) (node (lf 48934106587207) (lf 116561923440716) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 15944059559947) (lf 3260681) (lf 9002758795676143108132) (lf 15944059559947)) (node (lf 57728185999369) (lf 13087653934) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 7379454321087469649950) (lf 680003) (lf 680003)) (node (lf 8265118743802991411352) (lf 129751499767816) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 114908697059469) (lf 3359035) (lf 1153051259327840312) (lf 114908697059469)) (node (lf 8781505959233624260750) (lf 7822122127965194256400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 98967321215016) (lf 110514274869385) (lf 110514274869385)) (node (lf 141302345474265) (lf 107761535320076) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 118207768879239) (lf 3309929) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 117657408552976) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 7379562416274619760686) (lf 1712209) (lf 1712209)) (node (lf 15503777959) (lf 8560172033800502018062) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 11208351879) (lf 7986667575) (lf 17181376568) (lf 11208351879)) (node (lf 1368227) (lf 783713201077731358) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 8264898035527627112476) (lf 1400987) (lf 1400987)) (node (lf 135804250415303) (lf 12349300792) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 112709673787525) (lf 3277077) (lf 9003056033251550101540) (lf 112709673787525)) (node (lf 128104447385737) (lf 12886237248) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 7822203200455068467230) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643))) (node (node (lf 29139004465171) (lf 3162439) (lf 1153055658179723332) (lf 29139004465171)) (node (lf 1581225) (lf 6715371526736136437776) (lf 1581225) (lf 1581225)) (node (lf 8560262142083443769540) (lf 8265060171711282511912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925351) (lf 8560117989505461846028) (lf 1925351) (lf 1925351))) (node (node (lf 13745439023113) (lf 3449251) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 7379409281792660979736) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556881) (lf 7527136372163099492404) (lf 123709085556881) (lf 123709085556881)) (node (lf 1071986469458493610) (lf 91269397528596) (lf 1071986469458493610) (lf 1071986469458493610))))) (node (node (node (node (lf 1597575) (lf 16040911023) (lf 91269531746326) (lf 1597575)) (node (lf 119307280490633) (lf 9664225296) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825655833) (lf 7379481339386699038744) (lf 3825655833) (lf 3825655833)) (node (lf 48933972254741) (lf 109963377180726) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 110510650499207) (lf 1007731) (lf 130855843250256) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 900812289283219496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 7527082315773431414812) (lf 4228309039) (lf 4228309039)) (node (lf 53332287348809) (lf 1071971068778758224) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 2080497675) (lf 3195173) (lf 9003056034351061729318) (lf 2080497675)) (node (lf 11611234469) (lf 14228676692) (lf 11611234469) (lf 11611234469)) (node (lf 1035937878814244998) (lf 105563719991326) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 14832803997) (lf 9002902895471056437256) (lf 14832803997) (lf 14832803997))) (node (node (lf 117108257235077) (lf 3490133) (lf 9003083083436616695896) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 7527055287578597376016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939109294114947140) (lf 100067101294636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6778560549) (lf 108861181181966) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 4630683653) (lf 1941713) (lf 108862657576996) (lf 4630683653)) (node (lf 1269899) (lf 13087473688) (lf 1269899) (lf 1269899)) (node (lf 101717107875993) (lf 7527172385566955733016) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311307415701) (lf 112163071557696) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 7379454317793767399556) (lf 3219847) (lf 134156257230956) (lf 7379454317793767399556)) (node (lf 8486322021408760414342) (lf 918841537910636588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028284) (lf 7822338307344378200092) (lf 175926223028284) (lf 175926223028284)) (node (lf 103971162662587912732344344) (lf 82472499068936) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 1187857) (lf 3440943) (lf 8560226100085774745656) (lf 1187857)) (node (lf 11142328850567594852390) (lf 7526956208386795044880) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535120437257) (lf 8264916056523206393896) (lf 44535120437257) (lf 44535120437257)) (node (lf 53332690018385) (lf 1153052355618258952) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 47830836371475) (lf 3375457) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859460757) (lf 7379562399781945344016) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854107422429315212) (lf 123156845821996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798663) (lf 6789149494732342476814) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 2617319431) (lf 7852433461) (lf 134151559610406) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 918820090991370268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516123) (lf 7084261378811794538524) (lf 516123) (lf 516123)) (node (lf 47834326425623) (lf 8265105231896812109908) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 42333143965709) (lf 3178765) (lf 8560118002699601379364) (lf 42333143965709)) (node (lf 92919941079177) (lf 954862087988478004) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 92369580261406) (lf 1728707) (lf 1728707)) (node (lf 1008925627771322520) (lf 17180983304) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 114908697043081) (lf 3350935) (lf 7969885260326791331908) (lf 114908697043081)) (node (lf 12953444521) (lf 6346391609265000529936) (lf 12953444521) (lf 12953444521)) (node (lf 128107668906183) (lf 100066832859176) (lf 128107668906183) (lf 128107668906183)) (node (lf 1013431976714764496) (lf 127552744914956) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 118209782145171) (lf 3260781) (lf 118209782145171) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 6641530511643681980440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223433) (lf 8265006131814288850990) (lf 6510223433) (lf 6510223433)) (node (lf 13282128667113555558440) (lf 1153030365788028942) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 13356032135) (lf 16577781975) (lf 127556503011396) (lf 13356032135)) (node (lf 24741763391493) (lf 864780749256523806) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362575917) (lf 7084324429206577840156) (lf 4362575917) (lf 4362575917)) (node (lf 118211661586583) (lf 13288562758) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 95118293049477) (lf 3375385) (lf 9076870031144286797860) (lf 95118293049477)) (node (lf 8560118005452542083208) (lf 918844288233209928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907840311429) (lf 6715425577628246376478) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827019) (lf 7231952413996934955016) (lf 1827019) (lf 1827019))) (node (node (lf 46732801155093) (lf 3342663) (lf 1153035867104346182) (lf 46732801155093)) (node (lf 1466419) (lf 7822176171160722800656) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769480) (lf 8265105207707556298792) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990891) (lf 8560172032700990390284) (lf 1990891) (lf 1990891))) (node (node (lf 48929945346057) (lf 3416479) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 86871619387416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027399313) (lf 7822320306140008218676) (lf 14027399313) (lf 14027399313)) (node (lf 1639370194860933196) (lf 118757188632596) (lf 1639370194860933196) (lf 1639370194860933196))))) (node (node (node (node (lf 1335443) (lf 17248936173) (lf 118757322850326) (lf 1335443)) (node (lf 972861642219094152) (lf 878288798956634136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638497305) (lf 95667712540696) (lf 31339638497305) (lf 31339638497305)) (node (lf 102762974726248130400632852) (lf 116560447045686) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110510650499205) (lf 17249001663) (lf 127557845188696) (lf 110510650499205)) (node (lf 30239724199943) (lf 1008898686447255592) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 7084369465202851627036) (lf 12953575583) (lf 12953575583)) (node (lf 48934106505241) (lf 76974940848136) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 96216999387275) (lf 3162407) (lf 7305793459875714990136) (lf 96216999387275)) (node (lf 130303739125901) (lf 15033720928) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453701) (lf 112160789856286) (lf 44535120453701) (lf 44535120453701)) (node (lf 794719) (lf 8707800026287440527368) (lf 794719) (lf 794719))) (node (node (lf 117110136348821) (lf 3424599) (lf 1153055660595642472) (lf 117110136348821)) (node (lf 101716973740181) (lf 6715425569931664982032) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724082829) (lf 8265006130714777223212) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443613413) (lf 129751902421006) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 11074084997) (lf 2105553) (lf 129753378816036) (lf 11074084997)) (node (lf 10478164998020038606868) (lf 756694358065217564) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992488) (lf 7822338305145354944536) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134704470204565) (lf 8265105220901695832128) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9597722763) (lf 3449251) (lf 17181818990) (lf 9597722763)) (node (lf 22542605918217) (lf 810743601377476654) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 7896161312436369653788) (lf 17248559295) (lf 17248559295)) (node (lf 123709622509769) (lf 90169080578056) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 44531361882121) (lf 3391797) (lf 8560262128882793775160) (lf 44531361882121)) (node (lf 11745452175) (lf 5829873768000938803216) (lf 11745452175) (lf 11745452175)) (node (lf 57730333810761) (lf 7379481348182792060968) (lf 57730333810761) (lf 57730333810761)) (node (lf 1585320401457348696) (lf 1152999579327774732) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84023517546404981246148614) (lf 3490145) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 7527172381168909221904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449747471) (lf 8264952088618760306734) (lf 7449747471) (lf 7449747471)) (node (lf 16577798375) (lf 8707610878401625505806) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 2617434119) (lf 134706416615604) (lf 108863999754296) (lf 2617434119)) (node (lf 855771350710796430) (lf 963856087936163868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 8264852999531353325596) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215151126) (lf 698136016694919176) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 81000833945388945089052676) (lf 3375377) (lf 7305793448880598712356) (lf 81000833945388945089052676)) (node (lf 15637749927) (lf 13087703092) (lf 15637749927) (lf 15637749927)) (node (lf 97926090784102505085681668) (lf 7527046288075924013086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007709) (lf 8560027915313891016712) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 3473729) (lf 7969930296323065118788) (lf 1543675923)) (node (lf 1581231) (lf 7084261372214724771856) (lf 1581231) (lf 1581231)) (node (lf 128107132035269) (lf 8265006128515753967656) (lf 128107132035269) (lf 128107132035269)) (node (lf 1153045214430691536) (lf 135249326424076) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 118209782145159) (lf 3285391) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407757334) (lf 7822122132363240767512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535388905489) (lf 112161863598126) (lf 44535388905489) (lf 44535388905489)) (node (lf 15638012073) (lf 1153040261392826382) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 22541129293831) (lf 7986913385) (lf 17181474884) (lf 22541129293831)) (node (lf 88255274378863047984037892) (lf 918823944785068062) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 8264916049926136627228) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 15570526312) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 6346382602072256233604) (lf 3391773) (lf 7674674288259443916838) (lf 6346382602072256233604)) (node (lf 11611234443) (lf 13423370312) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 7822230222052832739358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 999920077649821850) (lf 8560117987306438590472) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 83417800140907063963435012) (lf 3440973) (lf 1153052359779008582) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 6420241635954756255760) (lf 12282405043) (lf 12282405043)) (node (lf 876619) (lf 7527055302971760164908) (lf 876619) (lf 876619)) (node (lf 1990819) (lf 1153035863212032012) (lf 1990819) (lf 1990819))) (node (node (lf 48932092846101) (lf 711647910458277904) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 7084306412609045069848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 7822338320538517733428) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 135249863294996) (lf 15906726061) (lf 15906726061)))))) (node (node (node (node (node (lf 1138821) (lf 130307497500845) (lf 7674674278363839266836) (lf 1138821)) (node (lf 84122774184073) (lf 900827137522073616) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 6641602569237720039448) (lf 31339772813337) (lf 31339772813337)) (node (lf 16309199059) (lf 117659824472116) (lf 16309199059) (lf 16309199059))) (node (node (lf 40134926016521) (lf 7986683961) (lf 130855172161606) (lf 40134926016521)) (node (lf 125906229469349) (lf 13087522846) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061472918) (lf 16510050422) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7527046286980976582788) (lf 3359007) (lf 8707800042780114944038) (lf 7527046286980976582788)) (node (lf 1417261) (lf 13690830915) (lf 1417261) (lf 1417261)) (node (lf 5839052807) (lf 8264961087021922041886) (lf 5839052807) (lf 5839052807)) (node (lf 6241820749) (lf 7969876220142187741192) (lf 6241820749) (lf 6241820749))) (node (node (lf 99516339626131) (lf 3539279) (lf 8781695128555888640080) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 7527046280379342618640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1053954476615417994) (lf 7527082324569524437036) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047258181) (lf 82472901722126) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 1409359877) (lf 17248936145) (lf 7305658333195195957270) (lf 1409359877)) (node (lf 237595) (lf 954852741401444376) (lf 237595) (lf 237595)) (node (lf 4362543129) (lf 7084369463003828371480) (lf 4362543129) (lf 4362543129)) (node (lf 119311307530389) (lf 7822320312737077985344) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 110512261177481) (lf 135255903944894) (lf 17181638744) (lf 110512261177481)) (node (lf 100617059377319) (lf 878297596391964716) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 7822284264148849655836) (lf 12819226783) (lf 12819226783)) (node (lf 5973385289) (lf 6789041405042750504968) (lf 5973385289) (lf 5973385289))) (node (node (lf 96217938911367) (lf 3457321) (lf 9002893914660080746552) (lf 96217938911367)) (node (lf 15906218125) (lf 6198790635077291409424) (lf 15906218125) (lf 15906218125)) (node (lf 57729796874311) (lf 123155906297886) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101321431) (lf 1153040260990173192) (lf 15101321431) (lf 15101321431))) (node (node (lf 7822230218758660702340) (lf 3359067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 98965710602256) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724033677) (lf 8265060173910305767468) (lf 114912724033677) (lf 114912724033677)) (node (lf 15369543845) (lf 6125057700878335901710) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 11074183301) (lf 16577896691) (lf 101166210285606) (lf 11074183301)) (node (lf 990878240020267148) (lf 819744752848519196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 8265105198911463276568) (lf 516157) (lf 516157)) (node (lf 9003002017000365523092) (lf 116561655005256) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624500363) (lf 3178761) (lf 7969741127546529169444) (lf 13624500363)) (node (lf 31338833158153) (lf 11677319203) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 6420223629252828135454) (lf 565315) (lf 565315)) (node (lf 119311307448473) (lf 114358336749576) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1225023080250834952) (lf 3473719) (lf 9003056044246666379320) (lf 1225023080250834952)) (node (lf 131403384971431) (lf 7084252365015470014480) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614661) (lf 7379508369780556333096) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345490649) (lf 90169349013516) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 100615985504407) (lf 3309923) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796967) (lf 112159850332176) (lf 31339772796967) (lf 31339772796967)) (node (lf 12322920488879407054862) (lf 7896026214343152943150) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040911015) (lf 1153022669206519822) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 11208302727) (lf 2023543) (lf 130854232637496) (lf 11208302727)) (node (lf 303139) (lf 774708756708950046) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 7379454319987958022172) (lf 1564843) (lf 1564843)) (node (lf 119311441748119) (lf 10403102742) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 112710479093899) (lf 3358995) (lf 8560262117887677497380) (lf 112710479093899)) (node (lf 15637749925) (lf 918839888039215168) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 7084333437505344225310) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007699) (lf 7305658325498614562824) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 3195205) (lf 8707836088069808390212) (lf 14161207443)) (node (lf 1581229) (lf 86871082516496) (lf 1581229) (lf 1581229)) (node (lf 128107668971721) (lf 8265042157312772997160) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990885) (lf 7674593209172499939340) (lf 1990885) (lf 1990885))) (node (node (lf 7896026205551489900678) (lf 3309943) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 6641539518842936737816) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 7084369478396991160372) (lf 14027432137) (lf 14027432137)) (node (lf 15906726059) (lf 1153055654555844622) (lf 15906726059) (lf 15906726059))))) (node (node (node (node (lf 1138823) (lf 1958123) (lf 9002839851673342902292) (lf 1138823)) (node (lf 119307280507017) (lf 954842291477438480) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543159) (lf 8264916047727113371672) (lf 4362543159) (lf 4362543159)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981))) (node (node (lf 79791760605869320014209030) (lf 7047159865) (lf 118761215164496) (lf 79791760605869320014209030)) (node (lf 6641602578041397330052) (lf 878297596123529256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 6715425576528734748700) (lf 4362592311) (lf 4362592311)) (node (lf 48934106603593) (lf 1071964471708991556) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 25840603766799) (lf 3490079) (lf 8560262118987189125158) (lf 25840603766799)) (node (lf 11068316684945203691532) (lf 14227767331) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023044231) (lf 7822284265248361283614) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101305037) (lf 7674737322161552801800) (lf 15101305037) (lf 15101305037))) (node (node (lf 99516339658901) (lf 3391829) (lf 9003056061838852423768) (lf 99516339658901)) (node (lf 31339638464533) (lf 6715398548333900709904) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388872717) (lf 7084369473998944649260) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693605) (lf 91268994875406) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 2483134469) (lf 1941737) (lf 9002947939163911618582) (lf 2483134469)) (node (lf 1286299) (lf 1008913529116033048) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 7822284261949826400280) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007239381) (lf 7822338327135587500096) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 7379454313395251101828) (lf 17248821441) (lf 135255500439656) (lf 7379454313395251101828)) (node (lf 6715398561535624495238) (lf 878307491996762156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 7527172387765978988572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332287234073) (lf 8707502788712033533960) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 783713206245908618) (lf 3506477) (lf 8560181064089500958776) (lf 783713206245908618)) (node (lf 61026049810471) (lf 6715299469142098378768) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 7379472340983537303592) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 1153049057083326472) (lf 14967038111) (lf 14967038111))) (node (node (lf 30238650343447) (lf 3490139) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 7822239221555506102288) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117504253868195217548) (lf 116559775957036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274535) (lf 8707601871202370748430) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 1105927) (lf 1108019665060905138) (lf 127554489745446) (lf 1105927)) (node (lf 1302559) (lf 900805692213452828) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 6346391615862070296604) (lf 1007677) (lf 1007677)) (node (lf 65426915254343) (lf 8265105227498765598796) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 24740957888523) (lf 3293449) (lf 1153012775078117412) (lf 24740957888523)) (node (lf 10920940896786378424328) (lf 819754099167117364) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1614019) (lf 7527028273677414498334) (lf 1614019) (lf 1614019)) (node (lf 1008925627905638552) (lf 130851011411976) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9731956873) (lf 3391803) (lf 9076897063737167347768) (lf 9731956873)) (node (lf 11745468585) (lf 8264843985735028801552) (lf 11745468585) (lf 11745468585)) (node (lf 119311039013063) (lf 7084369471799921393704) (lf 119311039013063) (lf 119311039013063)) (node (lf 141302345474257) (lf 108861046964236) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 118209782161559) (lf 3342697) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508503) (lf 123154966773776) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448841) (lf 7527136368864564609070) (lf 5436448841) (lf 5436448841)) (node (lf 9076870068535266164902) (lf 7674737325460087685134) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 13355835527) (lf 13798700558169410289718) (lf 108864805060676) (lf 13355835527)) (node (lf 1400995) (lf 878297595452440606) (lf 1400995) (lf 1400995)) (node (lf 855787295240175770) (lf 92369446043676) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441649815) (lf 13154607172) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 95118293082253) (lf 3162391) (lf 1153049058962374692) (lf 95118293082253)) (node (lf 12416524425) (lf 12885450816) (lf 12416524425) (lf 12416524425)) (node (lf 125907571875973) (lf 7895990176750040891422) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810635) (lf 8707610875103090622472) (lf 1810635) (lf 1810635))) (node (node (lf 15944596496389) (lf 3211591) (lf 7969930297422576746566) (lf 15944596496389)) (node (lf 1384593) (lf 7084306408210998558736) (lf 1384593) (lf 1384593)) (node (lf 7969930299079227113608) (lf 112161460944936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990887) (lf 8707691942095406694412) (lf 1990887) (lf 1990887))) (node (node (lf 31337759301653) (lf 3539321) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 7526983234382605828120) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027432081) (lf 7896071253637961613364) (lf 14027432081) (lf 14027432081)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1204363) (lf 1958063) (lf 101165136543766) (lf 1204363)) (node (lf 119309428007061) (lf 13087408144) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542185) (lf 7527055291976643887128) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327403610133) (lf 7896125297933001785398) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 92919001325703) (lf 1007723) (lf 134154378182736) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 918826693899681832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7822230220953321111580) (lf 4228309023) (lf 4228309023)) (node (lf 6510288983) (lf 1098992666072973339) (lf 6510288983) (lf 6510288983))) (node (node (lf 2080497671) (lf 3227941) (lf 1153049059096592422) (lf 2080497671)) (node (lf 11611234445) (lf 14362632278) (lf 11611234445) (lf 11611234445)) (node (lf 8486466154191170060422) (lf 109961766567966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14832738461) (lf 1153030365385375752) (lf 14832738461) (lf 14832738461))) (node (node (lf 117110136316053) (lf 3539285) (lf 9076897081329353392216) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 7822203192758487072784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344237589254090412032012) (lf 7379562415175108132908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443580645) (lf 114358739402766) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 4630814725) (lf 17248886993) (lf 114360215797796) (lf 4630814725)) (node (lf 1286173) (lf 734173611149213724) (lf 1286173) (lf 1286173)) (node (lf 106115288703145) (lf 7822320290746845429784) (lf 106115288703145) (lf 106115288703145)) (node (lf 134704738771093) (lf 7896161332227578953792) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1138699) (lf 3260675) (lf 135255768875116) (lf 1138699)) (node (lf 8486322024707295297670) (lf 11544059948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028280) (lf 7896125283639350624284) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709622509781) (lf 6124994647185017716744) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9346855575561) (lf 3457327) (lf 8707800052675719594040) (lf 9346855575561)) (node (lf 11142328850567594852366) (lf 7822104113566684741648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333745221) (lf 94569274638376) (lf 57730333745221) (lf 57730333745221)) (node (lf 53332555800657) (lf 78074720927756) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 47830836371463) (lf 3408225) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702322458773) (lf 7527136352371890192400) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898083468) (lf 7084360467899201519662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798631) (lf 7305658328797149446158) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 4764803079) (lf 134706483601589) (lf 135251071254566) (lf 4764803079)) (node (lf 10551960982613777399822) (lf 954852741669879836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1007679) (lf 7526983236581629083676) (lf 1007679) (lf 1007679)) (node (lf 65426780905495) (lf 117661971955796) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 42334217707533) (lf 3195149) (lf 8781478931584518651940) (lf 42334217707533)) (node (lf 128104447402149) (lf 963869287243235380) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 6420241643651337650206) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 6125057697579801018376) (lf 778333) (lf 778333))) (node (node (lf 14026940557) (lf 3375425) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 11745435793) (lf 6420178585559972954128) (lf 11745435793) (lf 11745435793)) (node (lf 119310502125705) (lf 7379562412976084877352) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153045214564942040) (lf 129751768203276) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 100615985488007) (lf 3309933) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 7084252369413516525592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436416017) (lf 105564793733166) (lf 5436416017) (lf 5436416017)) (node (lf 15638257865) (lf 9002947934765865107470) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 7305658333200028598407) (lf 16577781943) (lf 129755526299716) (lf 7305658333200028598407)) (node (lf 29140078338053) (lf 878307491057238046) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575901) (lf 7379472334386467536924) (lf 4362575901) (lf 4362575901)) (node (lf 135804116164759) (lf 13959913552) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 112710479093893) (lf 3424537) (lf 1153052357497307172) (lf 112710479093893)) (node (lf 1400875) (lf 963880277192015939) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 7084360459103108497438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826971) (lf 7305739390291907379208) (lf 1826971) (lf 1826971))) (node (node (lf 29139004465157) (lf 3457353) (lf 8560262136579375169606) (lf 29139004465157)) (node (lf 3691421747) (lf 7895963147455695224848) (lf 3691421747) (lf 3691421747)) (node (lf 8560262142083443753096) (lf 117659019165736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925315) (lf 8560181039900245147660) (lf 1925315) (lf 1925315))) (node (node (lf 48932092846103) (lf 3383707) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 6420223625954293252120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206673) (lf 7896107282434980642868) (lf 15101206673) (lf 15101206673)) (node (lf 13429720636300764741676) (lf 127553281785876) (lf 13429720636300764741676) (lf 13429720636300764741676))))) (node (node (node (node (lf 1597587) (lf 1958125) (lf 127553416003606) (lf 1597587)) (node (lf 972878684850667668) (lf 774708756306296856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825639465) (lf 6715425574329711493144) (lf 3825639465) (lf 3825639465)) (node (lf 102762974708232082422267924) (lf 8265105215404137693238) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 92919001325701) (lf 140753999085790) (lf 129756868477016) (lf 92919001325701)) (node (lf 56628540203047) (lf 11275624488) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581247) (lf 7527091322972686172188) (lf 1581247) (lf 1581247)) (node (lf 5973401625) (lf 6789032397843495747592) (lf 5973401625) (lf 5973401625))) (node (node (lf 87420906365063) (lf 3211559) (lf 7674728341350577111096) (lf 87420906365063)) (node (lf 12684992677) (lf 15033172035) (lf 12684992677) (lf 12684992677)) (node (lf 48933166964805) (lf 7896161313535881281566) (lf 48933166964805) (lf 48933166964805)) (node (lf 6510338079) (lf 8781587002582412951560) (lf 6510338079) (lf 6510338079))) (node (node (lf 117110136283269) (lf 3473751) (lf 1153052362329145452) (lf 117110136283269)) (node (lf 134702591025331) (lf 7084360451406527102992) (lf 134702591025331) (lf 134702591025331)) (node (lf 130305886871749) (lf 105564659515436) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676933) (lf 130851414065166) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 13221568645) (lf 1153052362330144976) (lf 130852890460196) (lf 13221568645)) (node (lf 10478164998020038606860) (lf 878294296783290396) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495992472) (lf 7896125281440327368728) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834406084) (lf 117660629778496) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 11476770955) (lf 3482023) (lf 135256305746036) (lf 11476770955)) (node (lf 57727112241189) (lf 878301994572759086) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 116558702215196) (lf 12953559225) (lf 12953559225)) (node (lf 123709622509721) (lf 91268592222216) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1224988445433233416) (lf 3424565) (lf 9002983986652628320312) (lf 1224988445433233416)) (node (lf 12819226791) (lf 6346382602065745772560) (lf 12819226791) (lf 12819226791)) (node (lf 48933703852041) (lf 7822203205952626606120) (lf 48933703852041) (lf 48933703852041)) (node (lf 1585320401457348688) (lf 81373255860236) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 7822320286348798918672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5033746447) (lf 98967723868206) (lf 5033746447) (lf 5033746447)) (node (lf 15638257863) (lf 8781397854696597929998) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 4764917767) (lf 134706416484532) (lf 114361557975096) (lf 4764917767)) (node (lf 999886538786652302) (lf 10940022812) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 86871887822876) (lf 1548467) (lf 1548467)) (node (lf 103367511405016791359471638) (lf 10402988040) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 81000834017446539126980612) (lf 3408145) (lf 8560172045895129923620) (lf 81000834017446539126980612)) (node (lf 101716168335497) (lf 954863182198366262) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 7822194193255813709854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761883) (lf 8707601867903835865096) (lf 761883) (lf 761883))) (node (node (lf 82814444134824463330082835) (lf 3506497) (lf 8560226106682844512324) (lf 82814444134824463330082835)) (node (lf 1433745) (lf 7379409277394614468624) (lf 1433745) (lf 1433745)) (node (lf 114912455598217) (lf 105564391079976) (lf 114912455598217) (lf 114912455598217)) (node (lf 876611) (lf 17181016076) (lf 876611) (lf 876611))) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 85772107743256) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395921) (lf 7896161322331974303790) (lf 53331750395921) (lf 53331750395921)) (node (lf 1049465172316979368) (lf 8707908115977032499214) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 40133315338247) (lf 7986913369) (lf 114362497499206) (lf 40133315338247)) (node (lf 88255274414891845003001860) (lf 954849988058832926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 94568469331996) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061571270) (lf 15838961772) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7526974222789667537028) (lf 3440925) (lf 7969822193439333613606) (lf 7526974222789667537028)) (node (lf 15772000427) (lf 954875282128011340) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 8264952079822667284510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810525) (lf 8707691939896383438856) (lf 1810525) (lf 1810525))) (node (node (lf 83418980840614172431630340) (lf 3457357) (lf 1153055658313941062) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 6641602564839673528336) (lf 12148170899) (lf 12148170899)) (node (lf 614411) (lf 8264925065921484406828) (lf 614411) (lf 614411)) (node (lf 8929278100447367282850) (lf 8707836057283482812428) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 48932092846089) (lf 783705504496336912) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 7379454317788934766616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7718215763) (lf 8265060178308352278580) (lf 7718215763) (lf 7718215763)) (node (lf 130307900154029) (lf 17181081620) (lf 130307900154029) (lf 130307900154029)))))))
set_option maxRecDepth 524288 in
private def p40141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98a970c7290ea94b7e25083f4a5bb1df401052db82c2078296cc8a90eb52f763518bdca5af035c65c52d592aa273a13ec267005e0c3413e52d3817a04b2968c0bd02514b3e05e8100a3c708c48f186fca597062496542b78f960ada3aec12d05fa02f4195475b8eba1bac3ad494593da2512966c4cf0f4613fc38a863d09714b2e38a84b8849708bc12552c98e561d52963c0bd01fd4b1611a822f01fd4b0e303884ea58302f4095519784de0bf401043cd879a0a8a8a7c0130efd45068a7888b111245028a7d14f111e465a95fc37d08dd21fe440887f22794af602481a2a57709b43e3877ea573247446352b785be1f1c03382b2a56b2e9c42a8bcaa567022c48ac915256327cc46452af8c461bf2956c91d139125b64b689f1118d4aae768887d1da526464f68990a553133c2b1803f09f94a9e3bf884b0df94a96133802f0f120a02951c003122627c445852a184ce480c14049eb892212ca45ec8bd13d54a7e26384de9e8700bc01b8f42a53b27c44b6529b84ce09f294cc06501594a5e593842716dd4a5626387870a66137a949c38f0f1200cc13f529182c2068a947c57b0e06165a946c1c90e5e0992083c73109562292081c103000e041a945c5df0285472625191c8a4ff49fc39e52898e2613942d752878e5a21e445152858452125c0d78254a50708a424c811904ad4a0639f927f896a49f64de89bf12bd09861188260a4f71ca44569279893e2292937c723045206c412982e98cba06ae904890a834b069400481aa816b09ac01e87a5075a0ba414a40b3816a0014059526780ca02ca928c04909f1399e00b80110e5e04aa45ac8c91167000c45a88b291ef1fa42c3455181821674080451380e6144a28cc9ed11ed144e268867d0f92146216ec4a9114d04c63cc84f680fb014c02a805700a2013c03e8f95203241241a0826d24ea420c09887cb2116221482e82d907d60aba098d275210609b492882b720ba0fcc442908a80ff1e2413e407d826a014c02a8051009e134403e8e671f0e40541a087cd02621464911872f0946098203ec13d00aa0144027807d1f2e412c1a087cd24ea488c928909107e6417c442909880fb01f403d807f026a0154028804f0a261f342a8925105ba49ec93a92671f350b763e692510aa20d0416e92679f32223c7c8525184da49e22a8c4d124a10b7613687cd06823e6c2a882dd24ce49ba93dd2230f9a134409881db0a3149e616c83eb0569499e93382b4a4ef129445046398cda145a314c6290c721bf293ac26d0f820b7415952738c4618b437e52718e2616ca937c4d10aa21efc28b526d86fa0fda935c049034d49a60b081e4a4cf073c5ff4513809e144c933904c8a2713442895267809e495482784d124d214643e49266a4d3013c92a904f0cfa499e4419056a4cb151c9245263899e09ac0258020a4c3181437e525f8a96494a475c9f311d549764e489d993e2276292dc7a7009613ea4b5c9b312d549664f98914a4af211c43d45138cde153c28952558aa2494e3df9248a4a319bc2a78516819308d4064524f867e0cec237524d818a04aa925c4d10a2549262688514a47f134491f48c392221cfc46189c0a463005c0f44907a462241a923c5c5248b22fc486524386820bd2920c2b70f8e1f2c453523f8f9a145291ec7cb056948ee13682b6a47305840ef52378bca1d528d9c711236548d62448248a4671c7438285c50e7e26064c0923193ee26d2917c19b03120082916c185032a0082124c715049148ae3898640a4531f24913c4d10a31489626887cd0a31481e1179206a44709b43e682b6a44322ac720521f8c0a191a46cc9e511b148161179204a43b22a4729521b93ee2602476c9dd11d9274e4f289d2a4331c4465d5217908e216a90ac8051b69484e38785aea42327cc4b3520f8f9a0ad2906c9d313ca25a2905c9b5133327dc4cc498391fa26da45fc8bf130524ae4fa892a934326fc4d05209917a2672903c717240b120c125520392d626cc48d49a592ce27cc4d251b58e2e46d2900c93f13da23fa8ffc96713e6272a8fed1fd1112222c83051fda0c6223484e51fba0d2428c44790aca3f309cc81951f781ee092a8fac26f04e211ba8f9c87f10fa42728f8c2bf208547be03180af000e04aa8f6c48f239947ae45f88e1028547a64ac88fd93ea23f2471c95f0286230646088e2a3cf202c45351e5824e098a8f1c16704c124f64fa893ca3c3134c26a86fca3bf1a442fe861ca3bb17f432e51db81f20a2419551d986fa0bee17d848508dd475e1f788a6a3ab121c8e9c18f0971474608c8b5e918b23144cc865ca39f092c1238487034d370e248848f1b8547361bb83d8a397065c11251c98462071c13051c78f4613f28e2c913123b27c448e412f825e003c09849619186258249dc8c3127524de4f08936926327dc49851c382c200828e0c23104c546fe3028642a37b0a1417a51bb92ae46e64fb8906921f26fc48751b78db6171a4e1c761139227c44e151b5845e03ec8d9c489049546c62488477044e12d4069895f047e240e4608902a35f089c069823f235b050c8d5c8fd13ea237a8d4c71d0e7d092611781910491469e3ba876d046209840e481c710f512e61178248896f12e422384b6a34b089c38284770479468e114871f092609523a1c5810b591d063a186d70e814686206848f096d) (ReplayFast.packedGroup 6 0x138e26384e29353100c8f642598452096212ac22904a9094e1148252854b09a4152450989921422150c2690541269e25391e492c714dc9c9494b92c6252a488c963122124164b1890491f3258c47c48e592c6239245bc9bf116d26564df89bc930b26fc4ca4955937e261245dc955117522e64d988b891b726cc46d497f93c225fa4bbc9e112ed249e4f0892691c32784470493f93da24fa474c9f511d1234e4fa88d292f727d44bd494f93ee253a0afc9f702bd02ee4fb80ba928327dc4a0498b93ca262a46bc9f311ad22c64f888b0908b278c4224761938e1d82374c9b10dd1254e4d586e892a326b4374494f934e1ba2474c9a90dd1116e4a9845a91cf254422d48d3929e116a0afc8e702bd22de474815e8177234c05d4003916e000a458c8b1000522e645c8002917722ec001534d845e4d329d4c7c50a214c4635b9310a67b018499e43fd89a20ff21e1c4d107854bae13592eaa56f09b495b427d8f1e09f27a1c0331e854a36118928c91ef134c47b52838e4a4a0a949c2c92525494626792508263133c09851b3845e46ca90cc70f243105a61198168860b09bc18242b384da0aca158c26d0561161e2698586848b08bc1224247845e091a126c22f04990a5e1358296852b09ac14a429184d60a42149c26b05250abe13682ae89f3133c27c44ff899e13fa28bc4d10a2d0e1e13883868c1b1354306428f84d60a3a12fc23104bd0996118826484bb08c412e44fb899e13ea27bc4cf09ed48f6038923ca6cb1f249b2431984de0c6293ac06d24e94a1e2529286a44701d4911525b899e496a9d3c5a709f5499e16d814f24cd4e960df8020a7470b6c0a780aea7430bbc9cfc15301554e7608d8020a7371c540d343a5874a11ba996c16126594e66033826d05b60d0415953978a9a49229c6c2ef029e02aa4d7c6e908b64e344d7531d8a6e4c729cac14f266d4e4e01a931ca72301a49c7c7c5249148fe034923e8b571e7c2d551d9894247629c6c9bf12a54e2e1c481a6924b2554492534985864d229c4c6ed0cfd4e1e2c185b287bf0f7c23744df8062035c26f52ada55a1f5298bc03f0ac64c5a9c2c0ab2707001c096523d84da0fcc91e5327a64e1f529c0c8b312dd4dfe13683ed0f960ac215ac26d056a0acc1ef924ea5e71c5c979534184da4d02985c7c926154df630c937b936e263e4fa898ea63b131c3c3931ca41f0b649075379a3d212ba9b6c4c926d94dde3e583ed24ad489603a9224a5d3058c37e463b8c764ba2270c4c709c10a8e13482a2a69309a43d79348a6eb1e1c3ea43198fce0c629b9c2d907d6110a9b8c13701150ade038826d07e60ada907c26d241d4dbe01381fb01194db63288508933b1ba44ce89ed1355483e1f5920ea6d7030437e536980de489a9a0c7cb26814b5627286ce91a34b54468536782ba07c40de535d84264d72313c6270df94d9626880730cfa145a490c05d12414d8e3898642a6c31efc28ac4d100d214529afc01702654d7601d80b0a6b718cc36853398f324ce29acc8a926af1ca43ac53398c6a4ce24a6c9f7129a116a4b9c65109920b043dc897326ab0f2c99e5353842a00ec056535189a21efc2ac8514a69f09b490746498c6e1b52322c6450dda192227ec4cf09f925ce4b98508a69b1c54123534b8df21bd433f43cd8aca0f32477c9f111dd4d261e582a28b57133c02285aaa68f0ea41ce846e87d31f8c3fb43e387c60fa4997534590722094083532b82ba06f293ac34124e94c66196812c92e74cac4b945ab8b5613ea4f3c5a90b421bf231cc4d10f7a155431c49c58e5a229218cc33d0632030c182444184121102437c9f3138a1d823dac7b509924c6432b897310de26cc4f3534384da0ad23dbc7bf0a960f363cc87de812302f40a5812c811f09a402a87b707990006047800101214d061f682b4a67f131c01584e0a4d308249345339899e4ce2958c8fd1211259e9588966a673012499c533d84d21ee4151533b89561cc445153398ac213f299bc21905de02ca99ac4ab26671cc41305331800a00543d1863309f9273e4688955139e1f52997c325062e11ba996c3af034d4cae4d98922a6531bd42d6466b864e16ac08046678cd6199c37e5327a53a2722343c77510b51a1634286f30d0d4c9603a923ea6471aec990c6050d054c7e42387a30efd4c7630a84e0a6371e8c31992a8a38f133c8e353198f6a195c28448cf9366233a98bc20f00ca02c21fec7c900d2145a1fdc3fb08ca0ff298ac03902924b3a989c7970fbd4a4e133929293bb09a416082a125720232288c4d10a212486134815d03de0f2c15181bd124223ce4ee88f2878701bc28a43bf8786117c1df53118e1a1c9c3aa520f80ea483a987c1c90e5e1a0a986c1910e2a190a985c66d0a214c266f9930788e611d46c65305894a228a981c0390156003c08041e783ce3fbc0fd906083cf07e40ff8ff483c7079c00881e2a6034c04981903b058e418a981c2cb059a40ca980cecb1d820b2475e52ffa18241141c98ffea5fb3ac476883931d794bee1358043051d4be6249871f24fd4bde214842518414bd60b081a090cb1c34361875490bf21943b3885ea5e7005c07391cea5e3179438785b6925b278449652ef90aa38ea976c2f9066d4bae3d38296a5d318ac37e52e7817a03f2972c84710b94b8e42387a310b9098e231845d0e56)) (q (ReplayFast.packedGroup 6 0x27baa69c5f725b15346388948ea99f1c9408c8258a99b063c1de54cb85060eeaa64c6050d01531e42a8890a98b0a6c1eb54c381de0912a60c5f70eb552fe39386bf0ead52f62bd85c6a977065c1de54b9926e251a922d2450b8d52de39591c8a96b1a5c3a054b38f921442a58c171047952be302863ea95b067425c54ab893e1312312c6250df952a62818660a94f1c449e254a583660f62a51c3771299526e393949aa92f525c2cb54a188f21c1c06d81790481527e3868756a93b1c4424181570495526e35b8756a9331f04158493b9276261aa4bc97f120152563e48514a9271e9414854918b0e1bf2a47c0ef04955236023828ea91722fc2e254898f360a42a43c71124095216148828f0ec60014159528b8e22092a813c07324953b9e24d843309893ae606b810f04ae4a2c75bc8e112190176813805d00c2017c75b405da04e3b9c02e8eb8a04f014c02a8057204d520e02a852d0f7202344b68508a5b7081c96d548196560464592547f8f3651f601e8292a38701ac8e1547b8f720a829afc06b26be07a203ec789005223244639259123a01fc13f939d08f20be4a3c4001811a01f400054798f5e01549ce82a306ee1254473c337126e239aa3bc7af28eb1e243ea536f80de4e3a98ec02726de259c98e47e780da1f9aa39c38904fd16a602285a909f551c60218292a8b31e9ca2c42eb808e0baa9c5c795271551be3d3804b282551b602387a5076e0a52a35c04509f151a63d3804b09fd519e06088f6a8cb256425954638f5a14bc014878928a95186182846e8fd70c543f58304a8bf00ac0465371804a01449b8545d8cde15244fb545b85c60eb414a5459809613f2a2bc0250f5604f4a2ac9cf011519a62cd85a30cc719a433186fca7f74fec13f545386820242466c8ed1199514631a9250a89f1e642ae89e2a75701249d549e3808a278aa0ac2d7282950de3cc943685d70bac3cd944d87560a52a25c07524bd51161c89444a89301cc92954478f2a4a7aa22c79304fd510e2c087eca8830df41fc53fba7f605fa95cc7b300aa04ec198808b25720a822aac7bf0aaa1f7aa1fc151025950f60389414a87750e415a8763052a0a4c1cd8315249e11bc1f282aea8730c7c1d3828ea86f152c27d54358f9a0acaa19c31508dd50c603380b0a533083c94c5403a8064a7aa17c063029202f498c542d806a0e3c13f542b80ba0f2c15154299322254aa13c7a5052950963758682a8471d8c92454218ec60a4aa0fc0f30b6150760e18168a837019410680b0a8331e6c14954178de61d52a01d211280550563e0879b28274d0c159829523b20a4aa08c7a70529503e01f855f015d50363d38292a8170c84149540980ca0834055538189924e0418e5407807a0a3aa02d2592807272c3ea5401a4b2102413f53ff80ce0b6c05553fda4b209fa2acc0690ab202ba9a8c06926a14fee4768918a7f300fc2b280aea7ef063c9fac48727e71c5c25c5315806e1e243ea89cb2422496494f929b0b120c1c98a53f1868a02429c5c03709c209fc307938aa73b1ebc16282a0a6db23244639259123a09fc94d82a1054611e41c582f9092a234c4a183d88b6f0154162936e8b6316c437785b6a6331ee4030891d26320a828d7c161273a4b6a3f3c34b235d18c6872931e8c4f18c4313431d80be4db205fc31d0fce02fa9f7c73d11d226da9f6c16124d54fae1be83b8a7a71f2c15952c38c7a0eea94ac38525854a3e181877ea45318f427f50f58fd602fe05f8304a1bf3e3486f90eb9072411286fd3d321bd43862c69294a1bf4a3c86f85572069437e81c93d321be40dc947868b09ae15b403485bd21d6489c44187c90f8a43d286fc68b251e4fac2b690df00d2220c91490e0a7d74a3c2a69034a7d3129423753e791fa46929f2c46104950f861f081e4a69301749a453e3891209329cfc039273d4f863e29226a7bf1c3432053dd89564f6e39891c0a7b316ec86850eb8b7a489c3e290eaa7af07f481c53d5831605a298fc031263d4f4e2dd9036a7a306cc28453cf88ba0ffa9e6c03f0f3213ea9e5c6f50eb14f263de87dea78f019c16d80aea78b120c25c53c3893a09729e0c37f02d14efe1c18168a77b1c5c12353bb8e264ee632093b78df216ba9dac73104bd4ece37a8754a7630b6c03391ce9317262c4b453af848e1c5c27c528f9f1a4e9c94753ad8e56097a947d28f206d4eae31e91c6a74f01a492553a38f760f329d0c5d516f14e4e2c180c8a4833e3409c8f46a3ff272c9ba50e5a3fe4dd286ed24121ca14cc86e538da6ea1e1c01a89cb2422138261cc6970d6230e29aac7c50a2d4c7e2c79294a51f16ec81a52418a4e147486f52218f3e13ea8fed039111e40ea8fdc0e1004147de39591c0a3db1c441234fb18b7616e47d851e58e1e1d628e7c343235f1f1c15949f78f9a145a4fac7bf0a2d0ad616c82b493bb01544ee49f3845e473a4f8c47d235d137e26384de8f6b017c3da497380c225ca4f6c26d248127968fe91fa93c7133c9d349e180da4e8a4e3c039274126fe031938c937b133c98f49b380c24d5243fc87d10fd01fe133807e9363174494749ad9152488211ec22704790946114825084af08a412b49ab8e2e47da140c267050109ee133827a84ff099c13f423f844e08fa120c227048108e611382388477089c11d44db898e136a26ec4c709b9) (q (ReplayFast.packedGroup 6 0x1224a4754ad8e2a52b2a1cc2e328715176039945ca61713449855657893a47da8a0d14110fa2214441913e935708bc4d549a78462269aa3fc483049148a63d19228a81b012ca0642ed85da51fa9e6c565279927de03a89f6a5d7012c97556558e62041c99d91c90f8621eab29c49d2b010e561ca830eab5b1c2cad656518e561b143ab564f8e1612cc8f495acac9b1c1423d86b10e7a260cacf564b8972092c05e922eac93066c1265647854e4b7a982c7292609591638785eb0ea5590e23a84aeaad713dc38b956aac831c24aaf56218e165882b1fc0ef2a4149e64559278ac7b03c4aac563b835e468ab1cc71b0e0a1cf2b1bc427096d0ba61748254ac6b095c75b8144ac67121c12456318e4606c412a562f8e5658b64578758ac571a348ee5629838e128c1fa5627893e38b2b12c0490c76539ab11c7170495588606a823eac3f12a440b88a0ac3b1c94451889f091a202c9228256ac3311642479619095d586e24782f9095e116cb0cc3c706650f7601e82e52a3d0f6e1ee845107b5585e3f1880cab0b1c842fe95850cb54e7602a939ca717484492c938aa453012491453618aca4d82b0ac0370f2a1382b09ce61026e3992b08c39304fd572e3cf95caac1f4844b04560d85c656ba956d2ad054139e67378e790a3e39ca8e8d1d11725582e01b87952535453e00a914eab871574ae1542d8f2a50b2596d60b165a05cc5a1560b82f205d459141bd922623bc0de56098f0e4a7ab03c8790d1158162a395c28653010c1945603808e547ab00c13302b557fe43c83feabfb39b41668e7cabf7073c10f55f9840e02aa194c7a106520a4aafbc7bd0799574e11982352ba5547e191951ea8b71e94a2d55c58c7a57129fdc79307264fea46cca4101a62a92465c8d91195245648a9292ab931e8cae455f5a38a4a6aaf9c0450b4e4b12430c63310c157c601c80aea5674acc94d55ef8df608bc3788235020603f402285acabc70d04af155ed857a022a318c7b30a660afc31855eb87d60abaaf4c6c90d7e1442af3c0050265262e4c5929eabcb1e0c16287d4abc708d411895e180da04caaefd2832bbb46ec259543580ea50d2aedc5410f120b2ca2b55d9925a2572aebd5d7106611a623486f71149575e40e8e8a8b17162c4a749738a5a25caaeac1f50ca2520aae9c7690ed60082ae8c54d26dd2e165de8b4901b62e12ae7c19f0c8157262ad95c8ab9b1ef4453555b808e556a5bec0db16f9572e2ad85a52b9318cc27b55c78eea2022a31c05728c5142602b8508ab8b0edc0d455c38f3e570a96ec233046a1dec96e55c38b4a13eaae0c5330c6156fe16081ff011956e63b688089b4356e413e4c77970a31dc06a8da0ab7b153c9c755bb80a607b404455b99236233c00055b78e3e5592995c64b078a014c0f6932aab6b1f0415948d191a24dd2053c0a70fba15c2ad9c493096556c60d88252a8df1f3403a946eab5f0eb414855ad81b608faad5c19708760882ad4c7fb10021dfaad3c79f0f3a18faad2c94512b5568e3f486fcab431c5406286fcab3f1c14a58559d8bce13a42bb559b83a6076401055998d0a1a2430286d4ab2f181435c8640aab70edcaad5595899e134c2d645998e061662ac9c083028d270e3f987f113855646251872f03b60982ac7c76f0ec62182ac6c5770ade1efc913558b8e0a557aac4c4a3038e0972ac3c72f0392097aac2c5c52b0722fc4cf55818e5e0724130557f8946075c12e557d8e0a557cabdc9830e7955e62ec871d2aef1c14aaf957593061cfaab9c1110bb2095c4838740aae31d040a1956f91ca2702ab6c7d70a1615b2ab5c7a3275613f4ab4c0f70499559e37c86f50d05559612b9563920e1cf2ab0c6bb2a91557e23e80d3047d55768af8f1b0a4645c24e1c9c30fa943a62fe86930c39432ea3386fc9dbf3b7c87482c52195556e3d28296aab306449a65521890e5482aabc5fd129d555615383faaaa722a4aa8c8172a89553e4548756aa9b1c449ac554b80421de42c3552990f254a2aa4c1910c81551e0e68222a47f0fec91f8684a98f106ca63554589522292aa1c81710ce0b72aa0c71123a954fe0b591ecaa7b03c4123425986ee044412c553b8e4e1afc3aa553990aa391aa9bc49f115a54c2a9ac7cb056154ce30581689f07036c7c154e18e22120c25c849f115a1ca4a7084c4aa6311fc21c84c4aa5f01b4157552d85360cd2a95d36513ee0fdaa94c1cf07f1549e3948756aa4b1b143ad55238e5a49e21ccc47904e6107c1cc5521831e0912a8fc7a1052524ee19b893b0b8d54760b1951b90961832a4ec711293a4d5a91cc3eb00e248e2a8cc47f0989545e388927b10564d62a8ac80b24f54d5e4569356aa27543c19b55118f420a42a87c90f1271543614d8332aa17044c7e355098bd61c3c9ac549b8e1a526a1cac4590729541e0b58244aa0b0ddc2048394aa0724c419b55018e021a8c39c54ff81e2481aa7ec6a30c3916662bd8598a9f717f4348865ca9f31c44a7854f78e1a53c2a7ac86d07b10ab615692dea9e7200c3fe877ea9e317dc9ac54ef882e27aaa76c9e9112553ae14183b8a9d31bd42d954e78f3e13f2a72c86d1351538e15583f4a9c3085c3ab4259892e1c8c0dc886d04b20f64a6fc945121553763d184faa9b71f1c158549f8e52527aa68c48929a153663048168a9af24144cb54d592c2) (ReplayFast.packedGroup 6 0x54a424882f91cb612d44ab91b9126259c469381c72c524ed414c8109066554b66618477090a0df409a8de52a52124472d84b512ae46e4b38971b1a4d0c4e71183132a5a0d4cba5c48f1b6a5cd420796431a4e5c5e4ab9667a3725a12a96c48f0626330c23b840f0966255c4ac895d237223f4470962106a648746da80d32c82557c11c8e590dfe05aca96962bad0a349aa96c81704621cc489880790ce6392c04383591af119ce40b84e50d8e179c915856f0df219ca898d67d028e04fc08485bd0b7644c49da49d5895e590c23b8c7c86f736d41bd962b2c851fe609a97168627388c6e481eb081e1fe425b895712b223f44958312923311dcb10437b9bca36d417c9666862724c41c48cc3044e11dcb108de51b6a0be48d8964101a60c3c36e823906261e3c4a6803306f605fc47689d512321fd413f87e32a591fe620787f920d95c866bc829b1bc91fe66618477081e12dc4ab8959237223f4b1087f906c65d2a3fcc307026a20cc414883920ca419c83187e30ff21eac4e889d9101a044cb90574b881e12dc4ab8dc9067324c46bc8de50536044c19c97132e93202c433967cae8f12ac3989714ae8b0844130574389265a12ba0c1cd0a1a1a12b9fc6ed0df216d2b9ec19706fe5caab9dc425096d5ce62eb89f0ae6f09c4b6b5735902e041a8e9c485094e54848e980e501ea1bac4d382fb0041447e2c9911ea9d31baca7457338dfe4752b98c2ff08dd5cbeb658144a74b07149d2572d80c602ba188c2f906215b4607d96d0ada70be4b6953db895604249ed51eba3d62432460c8c1125d5cae0df94d8ae53175c28185c4ae4f06e43919725895e46ec12a5713928224c414d840b2e255c8e112821f00ca02bab90c12f1f22102c1b1969aa61b1aec302930c859f021c3e982ce865f116419783d6ae3f126412b42fb84660dfc17d56dd824e5b72b8ec6710d9d55a60cc9568adf70df41178487031e52c41dc87a52d8e0a4c16e80432df559c608784992ce15b8eb1481c72dc60acab8dc4a5046258a40e3846f276a0bf4036812cae3324b44805717825e5a5c7c85715ae225482b89d4c508b20ccab88d1c1017a5a4a195c83306555b563f6832b0dde5b52b87c5d302855c36242880305160caab85c485094a0df4117818f296211bc1dc828305160c6c126871510b61dbc43983f707f25c2603882b2ae0f1cc48e457058bce4a22b81d1c101865a4ab80c85b07795bfe09693b4ad83061c0cc80209a0f341c39296c0adfb216c1df56c19a0e5b0412b56fb8dd60932b7cd1bb04a144c62899130adef47a425a56f58e265a22b79d1bb09695bc624984272bba58c2b77c4e50b615bb62138f4aadd746ec12b56e9884a109c600525da4ba2032b73c491092633c2b72c5832d255b8e03693b493db27b403693daadc306cc100446d88d61184236928e97e7311c0dc8bf2adbf11ac23083baadbb049401051e38306008270fc26123c60792614cc291c3e06c468343818702213ab6dc3bb077a5b660238292adaf0dfc01056d587420932a89d2830932544ab69d50311f55b4638b824cad9f031405e85aeacf321dcb3c56cd830e0082b65c8c112bd5b262c0858306094b562b892d50ae919ce16e86fd0f92212c339887aabdf1bc437d95ef0b655b1e254887710e64a3ab62d091206e0afc82556c39f1e3e3415f8f9aad6712e4b59824aa51f47d4947846ead83044468356bf8926123c68356bd80865062b5dc73123af475c13056b982124f6cb4b56b780864b9a6e4c4911b914d060369340ad6b01b49a156b380820402b58c24b0972010496756afa3d212dab56c1131f495aae14d8f8e9b93123c6e456a9870211bab53c4eb2d4b21643d456a38ece1d8c43d56a1acb60f02b4fc12f2d2e3e92952c3071f3e3e6c7cb8f9d1cca1f8c3c194331f1a0b2c09f8591254a1fdcb4ec9d3122d5a6e6a0928319a55a6623791f505fe1dfab4bc113022233c2b4ad5dd25095a4e13091c100d604b2a19c485073650cab48c01703c95a3e03193b4ad1b019c157568b88b20cd2b44c4e50b595a1e0618304ad0b04443928256ad0713943638644ad030e6c237567f901659f639884ab114d59ee0ce824cacf321cc3bf5677822659d62e98144ac971c54b25567385fe510a8e2c27f238a0a8aaa4c6c72a9159c63918256acdf256447e962090332064a21566d92c212d2b35c4a308dd59a621384b2a9eb06b4a7a540b8086502ab33c113066d52b624394acaccb06e43918254acc712140ce80fb049959864058334acbf139c3d4565d884612dab2dc46b065559661d0832aacab0cdcb15c93112ad584624384b8902b035cac94811902220543bf4eb989323ae2a2bc54128ad50ee169943aac1b594cb2a55e58f5e5792ad0c22f2b4155ce38e9572aa97134caa555bf80aa56fa6d0c02f1b4153f638094fca63b14dc98e543d85ae50f2979c00725e555ae3d1956aab771c6cb1555b18f265842a94c4a52a51558630295608b3317442cc54cd8e4656c2a65c0272b7552c624394cca8c711eca584001804a000261cc485299516de2a185b6916f0b2ca3143e182ca0f82335c0450cd521163568c38845708ac45b415f8456057a116c895108902ee11680baab5b11f4ad6545380da514aa3dc7a52c19511e01b944680c30184a3d55af8f4a56ba91cc20924714b6e03292daa91f)))) (q (q (ReplayFast.packedGroup 6 0x22acb5c837b086e5dac23f8439181e0ce41c481352d2e08c439881072e365a4cbc6881f10562094237800701560e6c77297c6afc73b2c75f82bf1d795f1e7a48f551d3a0b14bf55697826a37940978e231f1e0a6c6bc4c0f86f60ce409a8c0f06e60b6417882ef05c60ae4bf7883d10665f1c1c48135025e5a5c7c78f9b1d423e347cb97e31f395fbe09a969f2f8f1cc4952c4ab2e2135c6002812c981f0ce41bd8135087210dc24f84c32d725fbca5697f127ba4a947508c0f2f8e0be462580831aa635c466986ab2a2606bc7cc880b1f0e1b3c33888a0a54b0dec21c8437093e130cb5c976b25495fc605e97ed025d4a964e38063254a3e3abf7c1352d725c74be897ad1d415f46be88090afdb1cc4b4957eb9e923d5474e8f471ea23d5cbf1c0290f1209fc2a0925913965792beec51b0daa3d4abe3d7c718354b5e96b8c7d01aa369abd6d7dd18955c76bc38039001e03f2607cc0f010634d2b85c37b067204d421d83729cab1aac72a52d781a64b5ab66c3391b6a121c06583472cf605acbd68e58aad31c5c2439568a94b21b4a52569b8c161bf2b37c487033259bab30c47509694b4614c9660935b242c28c82008ff352b4243822f0e2e4fdc4d592f32d350dee1bd92d1135a0c4c62584270ff21cc425594ad04c2396441486ab2cfa5c74830569bad9a5842a38d7e928e20ee21bdd7e306260ce496881352d3e041c405970b1b92312cb4d837aae1708bc243970aafd30ee43d283bcafc75f8c72057e789460fdabf2c0d71ca5538e25194e2acd70df4b3557e3a5a2121ca5557e1a3725332bcac7230d265e52befc0cb240d5f760418d78afb75b2423757c9827e0c3c49b97c89d6f3adc09f57d98076068aa96c1932a595f5e03581deafab0be418757d380c602aabe7c72f04c95f2e24f97b7915654c2968d2d119855bb68f49636a5a304d4bdb97cb2f9e034c96884ab0e62312c72097112dd94b46bdb97cb026a0ce4be697cf01a64b4462584271c814b467a58f9125a25f4600292e6af9f0ce46da57cd82124f74b4b57cb86263902bb1c37d2ec55f2615e8332af8f020c6a057c590f659f2be1c7130b595f0624a8336af7f1cbc0ed8264aedf12648dc893104ae0cdc38c976eaf7b21b42fe869103721972bddc37d2a5122d645a808cae335c641874eedad0e11ba772cdb501a6330a76bcee51dae0b2477657b9af224f4c1fc57b7893e5ecaa21c80f28855ed67c890470662419abd9c47f11561312bd8c6eb0c813a9e09e8ea6af5f0be4496830eaef75dec7609047058a418abd6c6ab0409573639891e08f771eecae657ab8ba65ea60898142af4f21b42fe82e98e460ba2bcfc7092f3d5d96bc380392ec95e9624b9634af4716e482e57a18e1211dcbcfc17304795e7615f9046af37072c1565799893a1312bcbc0d504755e3ebc7890aad57043cb5557958bfa0ba2bc9c5211e1d5e461be83f4af1f1464101568f80ca5a3abc6c26100d64702bc5c485033203d4122578981565e1c01d8244af0f00e4055578590b60eeabc1c03901595c86b908ef2acc71c54b3157819d463a9c1648eacabfb57f472f577f8f9601b415954b1a9623dc2bbed77d058e0b04818577d9d7e0aec75e577baef60b0c1608ecaaef7413c1668ebea70b018c9c25779838e58a41fc87cb2dc55dde8818ef3058e433abbac2c920615dce242828903320ee2bb8c06d00e23e1abb7c80b11495db603281e486730ce41b38e40aed7536ca9a88a0aed300240f2576780ce4d0abb2c00f01fd0ce62568338a9c7075ca7151dd8d264772bb1c1db07f15d860d783d8aebf202c19b575d835a09824e8c9d913a15d6e04286b3040959ee38a967aaeb354d491182af00e21a12b90cee3057e3cbab87c1130bae0512b74c48f081a12ca22cc44320d90f56199845907a90ce61a9833893db1cc425589ecad37103471152a5ae42388a19cc36306265c3cb7483390ff2110c252895723725a6c4ae88e125495d5e43c88a6a54b4a94b4fc1352d3d4a96419883d107220a41c48135025e5a5c952570b86fa5d5a19cc23106265c3c4ab8135090a5c2c19c975789465d4e237971b8e625c0ab87c4b7084e312ab85c95706fa0ce2b7dc957096d5b1e22584aeacb7072410f54438ff6510ab15c4852cb60ee2a58c1371e01474e21795fa868f032c06b824d0e2e394a189c31323a658ac1be822f090e128423791d9031e10bc1dc94b10f4a2c84b6383f7054e0d1cb7d562ba3a60c4c217837d2e1636d423a971aa3a70c4cba98e23091e103c25b895712ba46e447091d31b6a58ac25493f70e62394c8e080d702125c3a8e9cb21163a474cb1557538626388c20784b712ae46e46f281352e8e5d4abaad6f72c415d2e9589620acdf0a141dc552d850a0efa683c7cb2cf92756b3784b686270c4c217952c8ce7044479b431386265d541a984010ce65cd4b5f89d512ae46e4ba58d068ce7100466184b708ee388c6da895712b2123c069964f2372486c47e921d047e08e4b2086db0dfe1b5c0b58e592c5612a411887312b0209848e08e5b041a0424b9486731c955d56189843b080212dc4ab8339a37237247118de506725d4e9418d26ae9b203cb43552d86260df4661974d2a595d461539628ae9b11dcba68d272e9f124cb8b84b4ae9b071cb148341276954b6661847706fa54b4b8dcde51b6a) (q (ReplayFast.packedGroup 6 0x4284826909f1d921e0c02a9456b15b11ac23083c0b1571a5c3518e36adf746e4b7d58a98ede1832c53c1c90d821a02c52c0d518e9628e0878ac0b1431c0c68e589fa4b60eb4322589d8e0638d2b6bc487045e47d4b6b846eb1371a8c3568bbeb1331dbc3b1885aaf0b09ac138978497e31ac43518bf0b12f1a8c690589581e2588abc2c77d0ed65e1289ec71f092643fe39f890704ad434e243822f0eea5a1cb544efba1fe44f415f82c521a600f477d58898d626222c49d5dd04ad624624c95b6b11f332c2098d0292431ecc490588d892259846714e278d5a1a8c7134d618bbe3582a62c4952989622e38187011c9962263518c2eaacb1c7c2499564b10f108c2068b6cb10b0ef44239701afd25c02c41c6b1112562062078b2eb0ff11d45c5572fae5e12dac3ec6970d5a3592c3dc71b0cb161e620a8ba8ad23003cb4858778e2a523ac3ac011000a06a2c39d5ad23d347a4b305871893258c2c37c2312fca0992c36c2f9066961ae97d85b0affb2154bfe58698d3e06c44d69630b0cf4beca468244985322fcc154bf397e630a2203c497080d1e963d2885cb06b60d470455618e2a5582c08c715049552ae24194aaaf0360f4bc0877eafcb0fc423757d7b0225f5a5f9d7e517e55ffebff8d531a96100c6ae54b181ea24d60c6824487e30fc449a4441a9623f1a1b0d33b09065e64255873104c20fbc9ee8107045e24d4237834906c24cbc22082449ae3001c6b85865841a0982bb6d7fb2ed9618e15e8f8eb023005c0088128a54f47849535781a29e006c0944fc5af020b34c084fa99f523f1416597809f6b3ed47d482bf1f89615e1c3846eaa8b1cb4aa2493582ca24ce426838691cf0ddc23d822705f2125419b88e7126624d436e88fd12562514120830f071e0f62a6fc49729bd5a2e14d84132d165312b23c717031a615aa8cc1c12c8d10de21b9518ada31224b685861835a4b7ab24c715091203d4b24585f821e58d2c2ec72f26410d1ea468346b0b73d2c97d9032b0b30ddcbfe439788e60e5ac2bc0f7048d615623984751b15614e42f90c0b0a317f426c8618adcb1bd4b72584f82ea43a2203c90b128a101abb0c2f908f2234a203c377080e5d82c26c56926a5612e0038017034d612624d84310989611ebf895a507b50f5e1bb848f2fe256941eb574bae965a12c22c9a908065694bf842a7854e10d4b145843a3565eaac20c41b096d5ff623d97fd301560fe9589670b07b00640098128b07721b43488890b073005c008812cb06f101c1ec583590aa3962a51c49529455b8634f96e09093212442e583390f24c8ac0dd833303637c2c19c41b08123842c18c553015960be00b800901fd60b600b80feaeab11dcbaa582b8af6174c2e357fd82f25ff2c14c1b10401609e47184b693bb14b43dc89dcb04b0444a66415f82da057ac11c12f1e6d5d5e2529756b04305e4c0fc855072d60762fe861aa98f1a44a63581b881e37a2c0cc1092f7f128cbdf581787160c3aba6c41b0965591e1c1964686930d24ba6570f810a5c3a45dc16d02ee22eac0ac8ab2e69604e8f59684addf179cb775811858e3eb2c07d7c70df24a22c06d5a5095d602e23d870902f208f2c04c03b0341599624b9664b00f1d8c42e580591fa08f2c01c2cb229550460259410a9bf06e439183d929be0952c00c0cb0b615ffebff8de9082e3842bffc405081637c2bfed201072d5fee004801101555eb62a98680af3b5e748315769808601041dc571d82063d7a7e1cf6b1df204dc7e156cd86f65da408052d788764b5a8ebd2912e1544c61de804707750dee007800502010ce601c93c686270decbfd8339094e5b3472083130e62205c130967d07de0d642214ee589e6067c91549ef8e62205c8eb43478e2616d437c864686730decbfd913106fa27bc1ac96cd1c820c4c62583391b6a04d46bc97ad08463b04bc380ab1e9600ec7728487068d44c6b668e410626312c19c97fb06f604d4711840d06b25eb48988ec11dca5c747a55471890e51c2bfdd6cd1c820c4c6258d27067236d423a8493084e5fe6b8b84aeafef5c2c01e83b8afeb146ca235471831e51c4a9056cd86ba0dea779c2c31de544c672083391b6a11d47118c4b081a123c257895b0a322574470837b2d9a39047118c4b081a0d64221881722615fce18080e727255fc624784aeafdf1e6c3cb83beafd750342d857e5836606bc69157dd8eea1db443d57cd8d721814be3c4e5245527be0eb82ac9297252c4f757518e5a229ab8dc4872cf60674a38570b87725fa414956b98c0a1ae438984e50c7d5a7e0eb81d100414b5e1be9750981f125cb42439d8082010c1df437b86720dec09a839d085610b41b9439d873a5c2c607837b06720e2409a92d7090e52b412283af07560dcc16c82f105de0ae4b5c969f103e20acbf556b9a5ae121c607824b0e2e0ce4bf28db4ad3f3d247aa8e9d1e8e3d647ad87b30f1200a413f925913961f5444497dca5af0e74b858c0f06720dec1c4813506e60b6417882ef05c60ae4b5c873109565e341309693002e00640f292d7107a20cc77297eaa5af0ce41c488a51146207c415880f102619c4bf592d70b6226f4b4f813d21355ae609a83392f9a303c0978ee51e6d5a7e7658ec911123b42b4bc71324c10e7624f837b08fe303c09a88ab2d2e08bc122839d08de5c6cb4f5697893e) (ReplayFast.packedGroup 6 0x66f638e873ca0ef164483b59bb8d2e2c32515c6b1145566e64548f5eb36f1ca48f059b58ea23a2ccd9c7450e964782cd8c4cf20f966be26884cf0a7e14b48a9514fa29e04b21f2c6f92f850f7e1f283deb35b019c9ae59ab80a204ec2a0808aa7a3247494e93d105454ace02b802925655ec630297b129914b0638892c10e561d5acd4c4832c95668e3ce92e4a53f1e3494f4653b346427484785272101193e32790190ca6422a327c6510c9e408acd3d9a71fe2184c7fd59a78c2e185483c59a58c82537432152a382ba4a8acd1d9a3212214ac83f59a38a7a149484159a18e1a1d52ccfc9950e79667601b84e0b3371f244de5999a89a4d8aafcc0652bf1665e162805525596656196939cb327154c0ac98b2a53f00c494f520ba4161ceacc8c057004e07e4046544d808e5132cc7c1590165023e160808eb31b014c0f9945eb31700ac87059898f0e14ec99f598780860c84cc2c14b259d571602595c4b307009409e808aa53f164c94f545f8a76517acc0c66f204d262e2c6878d1316178a16ac067007a0b54057597f8e96198acbec7a3237d65ee0d19531035165e62418244b2ef1f8c18687f6a76f1c4c9db8646a55b1ebc9565975afc60b2c1629030b2e7124c38f9280a1cf128487359718222176489e596f881e5fc2cb4c72b093a0982950c7952541659ecb399691e2d65b61868331154919e633c94b2b2d765accb6917b0a524612cb6c52d0a7e45d2cb5cf271e46149478b5777aeee0b0415d8ee2b2d3456c29c917ab2cf659c793852322d1659e28f852d1e195af607885b085cf0b9cb5e55ed805257b2b5ec3212d7965968199047057a3b02cb1c037050165861868eccb2bf5bdc8d2595d88ba117c9b2995b93ee0fd2cacc6f90dde18faaf8d9252be1655e389863ea5434a842715955a06e46341c8913ab2a706bc24b93e8a37f1c3435b91beb2a3518c9589630a9770df421794bab29f129c39893dd04c206fcb6e594d8a061962ca5c4b324fa1d02ca4c4a91141651e13990368f7f1efc2885945ab222d12ca1d91529696506239974ca48b0464922593f8e361a5c39e4fc588f608f27d4cfc51f515ef639197bcaf2f1c2cbcb55498e2a5522979c22f25e564ce23b9932aa3310d4a8c433982a60ce2a96c43b2a595e662419798ae570614b95481986062062b28c70d2ca156c601995b0ab3f11ecacf593d805240da9b6c03326d951e61629478ac3724e4b0d407d858a01f21cac47907294e0602f9380a35f01ac8d7552b80e654aac9dc4ed27aa0082c9cc5db0e8164b623b992cb26f63e4c5d8f070a663c92c9ac47d047d64ce23e8d9eb263003c0028104b25f1a8c62c592da6f208faa0ec183283964ae3d184feb253043cc485927892658c2427c857109d5c7e087971eb24b003c00280fcb16362c439f59239bc21a346f15921808a13ea77bc54116e13bd677a85211ded448e8918523225d5a86b5084f8b23f63e4c7dcf0731f63c92c6fc6f90dde637c323591d8df21bbc321591b88fa08f2c8cc46508ba0eeac8bc741322b49f425b5913802e002408059118b263d42c87c6c70ae964362b884cf09ce1dfac85c7031add64263828b50b20f1c14659590580120dfc0c5970aacf7121cb3d59038d5a640a9eac60927a9640e3588b32acd708c4b35590183fe2ffac7fd6c1097163f623b823eb1f363e48b2852322ed63ee2908f10b1f314bc29d9154b1ef1c0c3808e2eb1eb55f462a439d873a4b3aa0ec60b283963ce381870117853bae0e797909ac33bac6b08b70b1e3496c27b92510f460efa343c79d0d0e2022b6dd6db0ede216ac77c7970f360eea71bc7011c7530c68dd9660985f30c461786991c6d30c6352868d186126164c2895eb1db05cc10056a180965a8268fc6970d46347ab27c47d2c9d63ae2438199008a0912ae3c7672b8d63a62439737077a0eec13596c0b1cf62dcad958e584d609b417a58e3891e49fac70cec7212241fc45b9036b1bb63745aa58dfa4b60efac6ecb3d2b5a2d82c6dc0d5189d63662488accb1af13ec005877eb1ab1ab471458d38d5a3922bf0d7e1136963466868cdb2b5a3152c67c0ed004163361be98cb894a0fd29eac37f27a963263d0947ca83b0dfca0e55b98ec656e2ab1c71f2ac6094ac4fc3ab313d631e0cb821ab18b1c143818cbab1871c0c5e3579daf3a40ca317d05121520afc81e4129800e001409446258c5e1892c60d67d09564d9413058bf92ce56fab4cc4852d3162f63828701197d447e88f9136a3c701048f158bba2de46042978f18b11f40cc18690648f3f1e7c27b4cc9b11e10942078cc8b173064c02658b788ee11d463f58b59f22417c09c8f4aad035a04c5a98b71ea1310e3588c42b16f04dc76358b5827204ec74e58b380d200f405758b1920e0952b40cf971e6e04f475053e98e3e558c12a510f81ae034c62b510189265baa873d679114d310e34b86a31885435601e972ca1930e9cb4050c786fa4fa276ed6a3242d3b666c78ba92afa32725fdcbfb081e2ff276bcedd218e3b6415f82cb1dad431e76e82cd05863b5a76cced9058a431276ecedd218e0aec1638ed6a18f440415e8efc9dbb435486482c11db93bae2f085db16e53b6e8738edb057e0b2c7754edb9db60b1486350e7a1ce3c9415e910eb15f1ac43568bfead43121402280492d41515e7a9909d211e))) (q (ReplayFast.packedGroup 6 0x13544db88fd047e032c05385af0b6a17bc4028a172b162aea053ca63003e11dc5008a2f161213544e0896132de2b944db88fd234a05ac3b88769002a00343bd86f10e26216c58a80a7301612ccad98add09222a1c1be842f159a58a41df82a72825029e531801f084a2a8c20d8add140211dc5178b0909aa27044b0996f143a192c57289b711fa46940b58a430e661bc43898a4b162a2aecb208a17014e2bf4365853089ab007c23b870509a6133cc9f8b1b143a1cb4247840f32de64b44ac80cb11fa46940b584d50b9a16bc389871d162a1a8c39e44d5b27e133c26a873f0e821c7c34586ad0d4648ac5158afc945f007c53184770e0a28045328a1d32de257c4ca8a2e94cb007c53184770e0a64fc4db88fd2c4256b450b83691575292e3b8848506fa10bc8ec83b9159a0a0c94196e3150d290e53191b9136a255c500801f0e0a11dcc9f996f143928be38e8a218ba21cfa50ec4d109aa2c6c572872d039e581a500c01f14c628843788a350d6211dc38284d314021c7439e964d136e270456e88fd12c2469411f8a1d3392032cb824a21803e298c51a84270d6211dc382871d0e7a27044b095b3150e08c4ae64a0195fa1bfc3998531145e1b5438999bd136e270447e8a0112c2298c50ec477047e28d4584996f01b6109c5728abb09664764c6c4a0191fa298c8d28a3502e22b7200fcaf106e2007a3bbc8bf13761cea00fca01002a006c50b8a4b14ee04ac5788a2114ca22ac3bb8015001a006c1b3835d060a29a453781131476007c0558a1d01063a8251dc70513e1007e24f801f0ef628ec962822f090610e4219985694431c7400d801502561dc43b4800d06ce0d7414982b314422a3c545811125063ae4484890d153223f4470958b02865f7c51f4a2186ba0d9c455811115860514bd2963511ba237c24c91b911fa2a9c55f958b250e290c51094cd1589290e2198a4295873e3c15e82c5206e20ec7d64aaf857a40da53bcaf109561cc400d88ab2e6a5a4a525ca171402005400d836d06b20d8c0968ac3155e292c9ee8a769497044c38e84d3099e4a0c75c8909121a2ba447e88e12b16050c52580cb0e2e677acf4c703161160ae089982ab3cb241c39d51e1845e1c5c8f059e18e26191a505c42b0989280650099e133c9280650585cd099e2014a0f83671401679650599e533b6298acf3c6b132a528062ec8a00b3cb176450b59e194162bc411b8371001a173426984cf003603f42d785b10dd6207c93c4a0bb3c217442ec83711415678e0b88200b3c31744574585f8932617aa6bc833103e041a891c85523bd3bf6c0594d70c393bd677a91231df9677e2da88350b5d677617c95138232544acedc4d3099e1c5c2f780f10b5d6766078967ab3af1c5c078824c877b11fc1de59d589565602a9ec7172a793bd677a852f0a764472053c5f5014d674e82e8ec10a5e418ace8c5231d95537e1bb840910da537ace7c47f08720daca98846506ca5c2ace6c4ab2d25629e39798a6877b0df421583bcb397260c3a059c9962a05cc51a59c78782085c1dd59c39daa0af482c59b79056041acd8d82b243623eacb3d0a320c20e4481c58f9aefa6592962d4ab1475290ea558a42a213177c39f4fbfa37665ba7dcc12d27b92ac62f892d894a329442e085b91f71294688485bb1f7d281e11799b08e9322a4298875b0bee17ac2f88af5140e1d247af80d501ae29448d98ab0a303044c79b47498eb617c42f585f7001a006c962874901fd45960888fa4a03b193c80e51558e4e1a02517c6ad0d6628ba783c72d0d0114c678391810a4a14c48b299cb22a9459678391810a5614c48b284cf106e41d28c0c4cf0a62134483745319e0e147c29b853109a2672c84151659e0e1344267908d0a3e41f28afc72b0e221d5a8aac4d1099e45548ab853d22a54556295852522bd3c1e78384cf22ca4604c7c82f322a963e68b28f0705e620f4c7c58fb8dd612e2c7cd193230214842679168a3031344840516589a2420428d87710ed21f7c267909d0a4241ca8aad15522ba14848c051558a4e14748b24f07899e13448aa8f07316220dccb358b1b1f214b42a1853922ad45567839155106e62c4c7d59b38e5a1bf2c58c4d1099e62c4cd7c51f0a563c22783d9af1e0d4a8601b92a0b1f7134426798fab1633c0cbe2c5371e25455626884cf32cd3c6683990810a463b22783c4d1099e45547838f110a3a3c628aac4d1099e5f14294853522a95f1626884cf22ba148c8b755958e3e125cc5852c18ee21dec0e497c49cf3129c8e04a7b8e1e56523a4ce790bee281c38899b3002a134c26a87490dfa4b043958fa5022229eacd8c711336d39e626884cf3362670c73c8e730a3a2a02ce1d9c33362134c26a8749338e1d1c3a686fcb38f1344ce499cb0ca51d2626984d50e921d3c37e59c3b362134484699c70a3e2a0485359b1b3621344267907d20de39bc29299c320e5672e41c883b21356726298851d2101671e26884cf20fa147484659afb35e134426799c6af2714ecbc959c7b36a3c0c2928f04b36b14c428f8f0eb35f14e4cd74b0d885e3baa308c611129d2a06cda8e773386426a515c4d109aa2a0458698a7145567162f385b0a92f0354a4b40a789a2133c05359b1b38a66c426787490e9e39bc8f059c5899e41c2ce1c74d0e8e4782ce0c8ff1322186acdfc42713d5) (q (ReplayFast.packedGroup 6 0x247c4919259119e09fc210808c8b3f0c9ccc2450fa4921db42c3438180aa01f47bf433fa4b6160c2cd859f0b421624a06830728b2504419f86330c6a1d7c19f87f724b6166c2d0940d27da1abc1c0907f1e9e3b14841813d0a820da45b84381801a5164319925b0b02160c2cd85a10dea1be4a0887a704d64c2ccc0838127aa1dfc931850f00de097c0ad9681164e2dc45a98b770362406c75a8541203d1abe19f93ed28b218cc35799810422420c844888b20b91abea089459067e18cca06848529761aec36281eb0fee18d492d85830b36168437a860f07124f5493186af00de097c0ad968116e22d4c5bb8b6d274206e480d46afa0fe3d3c7628ff32032009409e815d02fe2334a65433f8df2496ca2c941111b60cfc8e58197075a4d8a19fc7a7067e1edc84088db1d8a1abc92d85a11e9e166c83f813d0a7e2ffc59993e702b649d482446af83f607fc7f9944d20b90cfe46d925b0b06166c2d086fb0dea012ca2c940d28221e9c4eb944d032e062c93186af21023b14329833f32024172357c6f528b2496c2cd99a10b421beca37806f2ef6056cb408b2716e22de435793a1211d275e00688db0dea516492d859b334216042cf85a10df61be4025940d28221e9c1359363075a215c8e5877f13ae51bc3e2977b28ae62bc6b386b31801275e7628653067e079c5ff48db801a496c2c186f928b2504402587a704d6236c84280b100424f54a0e820d204e275c82e5085a72e01a44ebd081111e420a46dd25b00965034a0993610b3641fc0318f950b7a4e8c84347f7a4b6160c2cd859f0b421624a2c940d060e5044319863525561d7e98b93d524c6013c033806900c6412483f8f4f210a42247f990191f2a09a43c5802d02ba02e409c80df11aa236c45889d70ebe1fda955c00d28b218cc92d85810b06166c2d086fb0dea1be4a06941100961e9c13593ed067e4c2ca37998107024f543bf92630f8a01bca0a92ab1d955056a0a82c521563e6c2de9090a82b414c82585bd1f1d0cfe83f8f4f1d8a420c166813d058a150482e9049287650cc0368071067e097c7ca815b23a14fb63db883921194f9e14c925b0b361be40259459281a50443d393ed282a4f9c3db8ec505824174175945b26c55056a09806900c641fc8418f95104a16f4843541386d202ba9f6c00d0532160c37c826b0fa20b0c9f39397016200849ea941d041a409c82e53e7aef6516cccc539780d2417405a9998a6b701a49cb52c5808e5052960c2d128dd4ab617299928ccf08442ad95c926b6168c2cd8666a3f747ec762851f1d8547ee29c852d20dd47ae31a820b27d9478631a926aa35300fc27c5183a7a60fe415751678052014c046515d8f063dd286ec7891ee940d642f92e30c810d3e1a78351015d27760ff89dc85c31f0417097669f070b6ca184f7f80aa57b27bcc71d2c993dde1a095ea9eeb0cc402d92ac9ee7054c99b4f67aec225627b2c2ef331d3d8e2ec91a89ec3124c23b87052dee08fa7abc4190ee13b8e30286b70c7d08ee0b9823a9d73127cba84e7988d611841dc4d45801a038cc674bf9801a03ac8fd4b21a02e3b040f68fee96372c6c5fe841b17f12c6e21084271a892c5658a8b1b1ef216347b94b1b8b22164c8ae4b15a3063dfc2c791669613602c66f4afd882e12da57ac18f29d52bc61ec844909652ba624993e895cb05ac8d246578cae420256ec5031f292b3623b996e958b128c0e3842f28812b0e091958892fb26444be4abf90aa3e8255dc4932ae5007e84a801f20fd2ad69f389b6954f11cc20c84b295031cbc5324a438e52227a3a4c9832f3d003652188a90e9200345404aa3894a229254cc72d299129ee24d8a7a951f1ac45344a8ba0ae42ec1988fa2950f11f4bcf4a7b8856510253bd721057a0b2c88b4a6fb386411251fc2cd05923b8a50bcf59207e0c348594a079e9e40d418690848ed320f486044d18d2e55f2267c49f114109d610c820d0d09007e2e08f96801b0034268908d0b7242f200dc5270a823c0a006c01f1642281c00f8b21001a17ac40f8a7a802b136428185cf22a5003650b8a6f0ed2005400684cf0036207c412836f06d2473c1498105147e2a8c13a85910b1a3dd47b182bf1ec109d600683690ed20dbc1498015239e209400f8b210bee04d43a484d1099e2ad413a90dd15ea1af42b8814f21bd09d600f84d1099e09d41868a87057e3d8c53b8f64950f007c26884cf1eea3ddc53bc51d131528fe00687690526007c59088a9147e43cc85482bf223128fe006801b020a2a6451f8f831515298e7b382bf1ef5285e00f8b210036003407f99b914c6285a537c01f16422a043a44a63961203545314a69b396567a532c1231cf1292e2c7858d1ead290e00f8b20946b124425a4a2fa0e264448494a2b82e65e5a50ec697230928068f582568ef7048c9ee4771b24e1bc68dd95b28a631c1423b997289a714bc78240a792fe26ea00fc0a7045e007c26999db0e2e4784ae6872d150e2c6c50b849309ab1a5cab944d3961267a405384d3045e573426a44d389a6135638e85d10e7e26d48dc801f150e65c49418a1706be2b32269c0a70af6174438e801f0e7e27044b084d32c6e28d2269d3dd021212ac37582610e2a1c748e495812582202c2e388bf13761ce4a8099ba854f49f425940a7945e007c53184770e0a280426984cf1612) (ReplayFast.packedGroup 6 0x1dac005801d0efa20248ae81a710c63fea8aec013003213940968f9294b7296c09e88331da9296e41a88332135293606581350016004c1358109027204dc52d87ef21ba02b40558a4d106a40da86ec8352d01296e005801304d6296c05599611d79296e005801304d6296c1868ebd206e02b4179856923f9296e00580131d9a424c05682f30ad242a4447909e9493035c25f813508ba292409c81371fea09b4005801304d6296c8188ebd206e0bcc0568835105640ec28d903d22ba40fa52dc30d14b53fd60658a3d2c462a5a52dc26d0016004c1358a4d015a67c417a4a4d84da146c3ee8a4d20a242a484987891eea20ac8594a4d906a207c825909121ba4252524c4a3094260f424d826d0016004c1358f8d1f1e0c347ce83731fea20d440f98e51f363e5c7cf80ad0c6216e47c9854d1f2915ae200826d0ad62934c6684bf147a034c13682712c5228dc09a826b035a073c52d872314920ee40cb820714ae0bd4aeb830d33e204dc129890b24123fd41fb886729f53fd6250983d105e3e72524c0d308fe29242498c3104a9293625f856b147a034c1358a4533de02a452699f3040e073c1078a5b0d3640e41c78ff4b3e710041368271319567be25f856b147a09ac136840105ea09c4b1495d7061a67bccf8c82f1d9967be09e882f107620e48c455d7826a004c13580192bad15ae20080cb2a4255642b595ef95b2215458855d79d7a04dc0958f8c955f09b41388717277a092c103845d07e915ae06595210ed61df4aac88630ef209b4138826b20820c3485a88090e2e4ef441a824b212e117409e83f5040e3b4225fc56b097d287e24d848323e912fe50f8135155e2bfcb8384be95ff0ae4136800b002609c413599f2955f287ccf880d301ae0ae4065813504da09ac25f842f08660dcc2508aff33fa04f4557883b106a65d4854830d20752abe136826b155e412a57fc2b9026a002c137801304e202bc109821915fe179ccf7846f2bae57ba57fc76b00161df41358a5315a65564139886315fe13fccd39038b3df4ef424544bf81ae0ae409a800b002602accf799f9093612fccff80831cbe47d2cffc0cb33da481c51259fd84da09acbf18ebd105e658250fc2b9026a002c009924114ce67c4cfb80ab143e020c72f99fd33de67e2cfec49b33f712fc8fa59f985721112cfbc42f08662aa455699f5892611ccbfc59f3b2ca58a40555241ab225c1c15c81350ee609b4005801304d602ac50f80832fc620ec41292271d8e3b3c2dc8ec48ad70ae409a826d0016004c138826b08025df40559629057204d4005801304d609b4bbe80af0196006492082b9026a002c009826b04da5df4057801905760b24827856b209604e40958f8ea48340c4161903b0ad640dc0959240b3e30ae4065813504da002c009826b00325e74cb280af0ad604acc5a59efb3e20ae409a800b002602accf78ed4b3e3032c136826b00f2020cbbe9965085e67b450f84870496035c38b8a24b3df09b413588392fc528f654480d3147967b650c80d3143d60de1bb9836b0b33ad493b5007880661627f4c817114d3ace84393dc83e707cc75d902d03f23fa20f9d9ed1d6607cc80359ed83de07b477c4949932a2522cdac5d116c164dec589937336a3c0ecd78f02b3d7003c00280fea39b06e4204886d092e4732bd3c6912f4d0ab61be82acb203003c0029900b3d31c2c06a992cb3bf41ac830888320c5676e39585ecb3971244c3959c989265bccb8f59c3894e47dacd8d9b12c4166ee39085d70a061722cdcd69f11f566a638185df32e566760d8869927d16666253812304b9664e39899ccb30b129cb6b594f835a0942c9dd1bb2505644621395b2b2031cac8cb811f04bd63fe3cb9216b1d3241c7b158d9aade0512c6bc6990e79633e08d800cae0b120c388928b2e0a12e2c64d1c12f1a2de2c57c71b28ad615e2ef8740af4b182c0e98682af2b21d4438875eaea31a64b1c5737a4fa1cf2b82d9692b9a595ab03d0e92c0e58c230ec68d0bfa1cec9bd861cadef1ca4456849f11455b8e8dc91a2adbb1cb444f56d78e5647dc0068260ad83124c4d6c9ad04a95a7e8dc9282a48b4914941569988ee109cb3cd3792f3d549e38895269dfb1c240bc8efcac9706c4bca56079322242aafac029057a0154afa82a2abdb1ef4426875eabd7028404c8020ab9b02f4020800cab534704acdc45d049553cea0698c90b614ff6b57955ea71b00cc3ea938d139605d49fe54eb83da459a4b3c79522ce259ccce54cd80de492aa37d0991f4604ec76954578e021cf2429c4e901ee16ba2f6c70f0bda1d623c8c791098e582c13f8853138550563e3834307be0ac2a09c7870f56164ca015411a18e21eaa00c0c10b0d470e4509277093e10f2006c00d23854fb600699a8a1cf003487353e7801a653a9d2c00d31ad4e8e006993aa72f0034c7f52bb801a63a2955c00d2d314a3e0069736a45f0034b6b51e3801a478a916c00d2d8146be006969ea32f00349d247f9801a1fe2843c00d2db94216006928e88db00342364eb5801a59e25bcc00d2c952dde00694f2902300344084b6d801a566a593c00d2459275e00695a891b7003491748cd801a46ba3fbc00d232d1dfe00692ba8ebf00343bf4021801a0082357c7af00aa0b1c01486af05461d7c20a808c8ebf1e24a0088c88d5f01543c482c70052))))) (q (q (q (ReplayFast.packedGroup 6 0x4d947a9851b2b7d0d5609a80ab01020344135826d05ea21440058013003203f495d87dd04d609b417a813504e220ec1ac883906aa0fdc251983d28de2204836435595f204d43bc87730ed61df400c9365229e42349b2876b06aa12fcb568abc897f214413599670ce2140c58b4355a3f614b429289e31d8d034625280d084df002c00c80fd27e60402068c0d1010202ac15c802f026a1dac136800b0efa09c41358019078a0fdc1fa835501fa3d1c7a48f4b10b6183c13786370c663cfc7a68f430f2a50b4489891b123a25ac99e84e11e9e146c9b2426f805e04d4005801901a20d5407e8e6104de1df43b580ab010209c413683f508de216c7a58f4904d63d1c7a984bf1e7e07f45188225111e0bcc7aa44bf8c1e0ed431e92f51e9a081c01b87951d3a14e4c5f933e86ab09b4040827107ee1dac005826f0026006491792e481a300640058081002604d40178f5b01fa4aec068906906aa12fc250983d1f42156420d98a314e91566538810f157912fe00c800b00264aec135904120d23a0c137827108de090c7fd838f15b10d5600c800b00264aec068826b208241a4741826d04de09c4251962908de090c7fd838f15a2109c511408181560ae401781350ed609b4005826f0efa09c400c83c5085a10d404080fd020208bc1aa885d20aa1564ac884a308de090c7fd82f105de42b476887af00aa0a8c48f89232422233c2db90a310c647dc7d086cf0c1e12fa431c35910c51566055876b0efa10b442e835506b204d4c1e8fa105de3b4409d84df8ed2425a25fc13b212e0bc42d390ad331241e21c9d737096d0d56055842d086a04d40058019078a00bc04080fd02022adc56c84351462214411782b904d60f1442a8b1106aa0bc425291f504860e4c97e8feb207607b443e901307de410a1c9c58904da09dc1c98eb11fda3fdc02a80850f5e2be415184e5123e583c7f84355886a004c4e340818ed61df442e8f5b146212fc1aa808105de3a7225fc26d1e9209ac7a382b9001600741c98f3f034e0bc41778f551d3a1ebc4448055010a0a8c7a9891f0c6a4e2c7a6435584da3d241358f4705720bc41778f551d3a1e243d78055238902ae017813504da002c009826b00320d5454484bf0802137c07e8f471e920af49208e9d14ce67dc05544df826a00bc1aa84bf08022a24005826f00260064068924106e6299c25099f7245e67e225fca8904da002c137801304d6006421880fd02021c5c25f979d32ca2bfc068883b27f220bc1b985ad09422094926834c897f002c00c80fd02022a24136801304d65df40689787155a4fdc20b8aa886ab2a7c1aa802f026a002c00c843101fa08bc50f800b00320404136801304e209ac1b984a125be0fdc25f90332efa4e7c0579629039e179c09590de897f002c00c80fd02021c5c3b5826d002609ac25f977d05760b249cf820f209e4754826883925ca223486044bf84da09acbce883920d910c6136826b1e8e3d2415d8f4a86ab00bc09a826d001609ac1aa8f471e922a7c15f82bd1eaa3a742ac883b104a3d3c7a885b91eb10d5654f81350016006407e8355090e090c080876b00261df413584311fd612fc75e89c7015e086481c885d20825a0c30b8b10897f09ac1369031058a43ac81d4431826a002c00c80fd06aa121c1398ad886ab04d4005801901fa034411787730ed61df4138837309424212068c22f143d00be25f8a9f06aa00bc06980d1019604d425284df23ea10c452084831582218c9ee8a6b09265c5cb21443181a20d5401780d301ae04d4135886313de044c065843105de43724f7d3dd094a032c1368013003a09c41fb83f51f2221e409b810f03c23b0451b8aaf14f9218e00980190259137e09a8231307a39b4b0982ef1cbd0d56250826d04de0d54084881706990d5601780d1026a137c1aa8833250d0d561ac8354901306c47c344df8942004c1358019311e10c409583452d7510c67c6830d1f390d5625f802f01ae0d540688a9715362a44a848a9d0bb2650a1aac355147a120c7fa427ba20212da017c0d1097e2a24017842d08622aa4556847304f6137c533856b89265fe226fc4a513dd09ee06884bf151200bc2188aad094a10b45548473026a00645528491095e255c8dc97ed155a2a94248968514cd00be068813509be2a9401784a314ce60f40878f90805f09b4068904704d640cc25f8a890ed609c41e283f707ea00bc4899259123a272c99e905d26ca146c3ee947720c500be017827b25360e243c992e520d1137e25f83591511034655b8401097e032c136800b04de0074138826b01ae034c2b58a4907ee0fd40688863140e2894186846f09be179c81b85b1027a139475e88090346158ccf693d71fd52896065800b04de0074138846f09be179c84985b1027a139476688090346158ccf68ff903fa427a503c26b019604d40058013015a4d945038a25061a3b3409e909310762932512c26b1d7a04f481b883b31ca289481d4a4db1ca42a4512c52f1525218e734830d1cfd2026005801d0e2e27ca26fca53144a121c2418ad308322b9a068c4bf0ad6293452d81350016004c05580ad0ef21dcc3b5877d04d600643ee8359103e20cc26f80d1229e3e3226fc135002600640968f9a81a3146c06881350f12218c4e5921124b2137c13f944525260e2440448638faa1eac85e48098ef2) (q (ReplayFast.packedGroup 6 0x6b46aa840f15e12b565608cd50e0235ccc85870518de1b5c07894ff2c7a59ec6af8c031a9a124c23984192e4a3d5c0d681af1aee3554302872d094a21e422286891fd250d41fd4ac18e0a31bc3808d73153e642c5608b7b2a7a62540cd845d15a74cccc6793dc95a35c44aac4ac18e0a31bc3808d7309561cc456088ab1abe2b4c4af89950bb22b42569cad3096e109c6014ad384924724238996f1aa92b463a094b50d6235dcac08c02959f124436b86db0b8e24ec4c3844b2cd92b063828c6f0e0235cc36b86db020e5cd44058d430bb2044c2e3898712c22b046af8491096a112c49d4ac1a95a0d82153c2a70e792af6b4f89b4955f06e48124aada3e2415a555c71d25012aa623b84930e3e14c425a81392dd52a36136826b1e8e3d2479b8f551eb20cc415f8a8c953b11dccaf4a9b880212da54bc5d92f512a460898a3a948f291c0698aaa94fb11ecb104a5f875e10fa52bc729114928f63069490944b1afcb2d485b89763e4231bc21108851566136826b20a640fc15f90aa8883083410c8682811f023c58e40ab8d2a58e2047c00b003a110405585590d6e068c31b808f0d6e57bc3b5877d10b63fea31bc0ab0882156435b86370802297c51889ef144918de3b5800b003a1df413581a32df9156631b80ab0882297c138826b146227bc2138a57147a0ee40b5847704da09c4259895712b246e447e823d0dae1564541928525065c945709861159128f652f8441015618dc518842714ae09b4138845d090a2adc51e8ae110f20fda52bca310ed6002c00e877d10ba068456c91bf02e257bc8074a3d88c602ac5188427088227bc31b872714be11dc3b980132fe2593c520895b160a2c4428c870f0c0a1bf453e924915f2532433f86b3035a219c43182030a5e44b2512ca41162118de2208a5f0c6e27be249848f150628f45704637880227ba055c44114be1afc31b8401015610bc51289ef94ea27ba512c48d2b0228924f7c47713de2a42055c4010ed61df442e80ab162211dc56c980b2ffa23f4228946481571afc393870d1dc646fc10494c90156668231bc637088209c4454952920da106c2078ace8c6f110435f8a5f04da295c22e84851dd656045128ae1156e103cb278a75160917ce35f94d2888354243b5877d0882217456c8a5f160a1c2c31b94630be628c231bca5f162e110456c876b0efa217454d8a83152e117420d872911f623fc4a08519153a28c431b81712eba080254ecad9083652dc5709333091e0ddca7a4a9b960a1c2c20d84770926654451885f311fa2564ad945f3960a1c2c23b876b0016246411e980b142605ac588870d0d8a4b8432285f309f52a5e582841b0ab22a0c2498a972c9e2ada54bc47713df4de44f74441962e297c22084850ab22a0c24987232a1227bc47d91b9324e599412a8a3115c206b452d49ef960a24641b48a1288832c5c3948a5f08ee1dcc00580130efa006455b8a97153628c421396f1096e2a0c4ac84ab11fa5e8458888a914e2591445199db0d8604b443d8a1301fa02b44f78440952f2c14ce58a96953722a439487730ed61df4138826b15361b1442d99c708ba228c43d8a5b085e082c1df4a9b8e52591254bca7115912a4655b964f1609295e138826b14ad2a26454933a94fb002c00e84e52f8e65641da81a094eb1ca45294a718e52554a52dc26d04e209ac217979108ba295e1dc81972f09294e4549644949b1af43ad4a498d3e21b4448455984621562522c1b92f4d290623b9678947b128c136827103b657fa513c6a328ad2896249848f14e5288e39386b70ea5287e34f80809433034c11c46a58d4a515a503c89129aa12da31bca310d3e2c5a2acc4ab23e9023e0478637144d023e047855915a927be009801926760fbcb7f49c78ce21b4a431c4b30f275354449467b8e3e5c7a33bc5e72d1118e629994028c6f288c0bc8a188ab305c452b44bf84da004c00e827103c25f9c0f24391a3f63c621aac489020109becba97e3209e0af481d424384da09ac8229059057e20ec85840d18ee6004c2f8924881571dcc0099264811f05cc0ba8a4481031c8c0d896c0805f04d4136800b002609c41358019005e02ac04080d110a2023c25283f504864aec1df80fd040e3d2c05687dd11163d52121c26d010209c42528243011e01e4055802f155209bcb148a2327b60d5455e813f11c225741b68ad108ea66fa1aac359015509be136827107ea06b41fb8a7102223adc129872310f22b5a121c08f01a2214404080ab005e04d4005801d04d600641c484bf01520e4407e81010e2e0d542ac99670486117413781a709ca52ba121c22f04da09c41fb83f523ea19dc33d8717045e214412189e72b2e669c588455984da002c00e82710d72069c137845d07ee19c41fa4355826a0074009808f015612fc054835503c20d6400980191f710d5609a808101a209ac136827107ea4b7c251835487233d1c1c88f4a897f0204068808f026a002c25f929910a202ac17989e489c3044c0888a6a897f02041368271011e04d40058013015a58a4068826b25be0d56c1e8355022209ac04080d1026a09b413892df307a0d540898a6a86ab3e441c88f8c811f02041368271319609ac055826d01020bd406882b9005e004c1e283551e8e3d247a58e9d0f260e44014827f1226246c48e88cf267a023c7a78f5d0c72) (ReplayFast.packedGroup 6 0x42942b6906b03e21584857817d211615b483588eb214a017c7698ffd004e3a1474487890596151c82b80550b6e4db446488c7035a496448e821d04fe0a8c1c483c5087e130c86145478ac242bc02f8ed305961e240be908b0ada41ac4758ffd214a07ec2a18027241e0b64811821d17fe50d40298547068225bea37945491d71ebc3d59057217601d43e2c2d9239d15b62b0856d215d05f68528561215e479c2b090af1ffa429402f8ed302fa07c6821804b28b64aea0bec40100ae1eb428081fb0a86009c7428e890f120b2c04688c9118e430c92c929d098609fc284831d0712193c9b6905705b20fac21e405fa14a15848578ffd007e4b84821878925fa1f1484587ad111e41ac86182ef267e130c4b7897112ea23ac92c88f3124a38a402f9023041a4dcc2219057078a0afc99e405f8066099c0ae805f03e219449b39381078a02dc221843d014a0e24140817d060e033c11b80fd1eb938a685292e120864bf43e2908b0ac242bc447906b05de4cfc4b888f312de23ac86184c3111242fc3d18ffd006600fca0d84fd2046193c342860f02ba017c0f893671c5235940bf82bf07ad4cfe2b090af0f5a00fc18e9023283650242af814f2667426498cc5bb1f451f163e290a4a3e34c9482b47c58ac242bc01f854d23e24264034888f20d60bbc057935b029e1f147d185bd21754bf601f8561215e146c295853d211642648f8c06902b247c405752e18ac242bc85291e7016a4aee44490bea49b151c1e1520da64a422a8aec9d10fe924867d193611241414e4128b389ccf20ec7d190990b76399a59cc5c121752a4e7d18075124320ec845866b8b764262173c00500f242947d182e71eba04dc33586850c9e2ce441d815a8cd70b9ca8f85010a9650dc41d9459067e49c22b0c83921850e3e41d909885e30c2c76982bd05e214a409a814b1efe16e47ae88c92176496440d827d216d0e061858ed3057a00a43cc800500d601bc811908b2baa42942b09339266213f47fe90bf0c1e07b40ae93fa85e30c24857830b1da60af41c082f120d60e3c28d85290a7e422c85289f526de4ce4337864b21763ff44909022871f0c24857830b1da60e04178906b0cd60af40148055011a23244639259288a42fc1c78ffd2756152c8459319017a2a4a1c7c309215e0e04178906b06163b4c0148055057a19ac04688c924b20e3c13f878f105e42da733d25f211519ae0ff81f9214a4ce47fe4381861242bc1c0854b0cd6422a549c5b91eba42ec6d0920c8cd70c2485785b90b53209485d4381861242bc1858ed3057a0e0401480550f323a1c5b88a93027a3d7402280bd0b5213f427d80210b42182437e8e6713ea422c98c88c7122602348ae90a5267218cc7fe8555ab6242fa1c0c7990a5214fc845855521490c2e031814f05e64fe2184c3811eba01140a583091da6018c185851b0a7a02bc85282ef26364904835430b80c6052c02282bf0f5e1e243ea89cb1392496448e942f2116153405780ad05de41ac949942b24990c261c08f5d029602f433590b7057e1e240848e851d1200a42a095e5332e272c4e4832d24b2247403f827f06160c24a3c85b9211601bc969438182123a1474490531da601542a0813d2bb60e02829d05321164a6e2dc90bb1052430a932d31b2483222c85f5053807e053c03182bf2ba2153485d80af015a414c17790b720d6539c920856ca49b3ff41039022a483153435d94cca41b206c85b51fd859a3b4a16dd3b1217641ac16d82c9208600f41ee90b70ada158c2b4907b2132163444590bf28da509c1d983a31ffa5fdc01a830721c248341f4456d911e42922a9d0a50fa2223c44490c320d642fc05a9043057e415c9d890bb23fa3e8c2b685530b7a42622b6c7d10ad947f69cc87cd0adb20f42b651fb907a430a8f8c2ef23cf223c83551c5ab9a3ff28aec1fb03ea3ff4ae69022a29f001492548f78182167447b5101845e1cb430289e72ac143ae12f825d0dd6566a86ec6fd0cc61d1436650ab801200140f25055807a50c2829c5910f1e09f4b4e9976a07f567c4c19750a06311dc93f501388360a9a7f4c72d1fd13fe623b895712b246e447e91a303e208f27fbc5ef2d790f5e23983d69feb1254b894a918bb22a4233bc7130ced214e38b8852948b125c5224f5788e63d5a11dc70904753fc629699ae9fdb0b34cc643e98f060fa27f5c5332f253fa60e7983294471c34511427184e257b27d0c03b2bf13e1e39797a49eb312a47f44ee38e1a3b8a16fc2df33593d4e3ca99628f2f1e5c972446d88ce11b23ffc7ff2ce53cfe2a993909c3f5e3470f4f1992be586a03ec05500f93bae24a968a9d9b1124b0c43d788060f5a75bd6912d993a0e3cf96a09cff121c9cb4e6d88e66112734c415294935de20a96e09aab1c84b94432f892a0cba588c73131812c16396979511452bfe20d827a95af106cca14ad583225b42560cad71aee2b0466a8ad516f61a5c57f8abb1abd2bfe56b8d771582335456a8b7b0e0235cc3828c6f28fe300c573c5d902225f84a5a4ad79582335456a8b7b0e0a31bc3808d730dae1b6c56b8d5f28fe300c396849f0bb2044435887412ae626d424b921b1aaa171c43c91e695af2b0466a84930e0235cc3028ad516f61b5c36d872d2ae6176408896850d16243448591b9117e25144ab85c50a0219fca64886710f2))) (q (ReplayFast.packedGroup 6 0x556c8da95c484cf009402a851b330656fc84c855b214907b6169944c82fb009c0248e8702fa0b34165906b2876410a0bec163211600cc0be90bb0686473c3e282d120d6410c44790a50ab642642dd8fa3116e04d409e92d31eb905f60b1908b0f5a00cc28d802700923a1c0be90a5111e41ac16c943b208607b481181f5063a25b48b341ed84da009c024816124720fac15790870b823e8a0ded229257505f6019855b04cd058e0198549214a009c447888920d642fc1d7863d10bd017e15c91ce8067009c9d590bf1116009c9d590bf0066410ca2c863503e100ce835805f00660b6482b4033a0d6009c9d590bf03e2017c1778ed300aa1ebc0be8033004e012474382170c6a4944a7390b703da06f42d3859b0b46058c0b08f5d21ba408c13e8da121164f44489417d80be009c74382ef1da6150c2978541214a422c84c82170c6a06f492881630b36168c86e405f80be3b4c0be9057052a14bc9064295806635a20bec027275642fc0be821703e105f601393ab217e05f40f8c889214905f60be805f1da6009c0248e870c6a494427e876303e214bc2a0908b213219a428b41f1804e012431a94e7216e494402f8ed300aa1ebc0198e8717fe07b40de85a70b36168c0b18f5d21ba09f4845891327a2058481141ed9da601543d780290066009c9d590bf0f0a4264184896e82fb017c7698033004e0124008817d211601bc039902303da429431a91e1037a49440d183a9213251bcc4a8ef683db150c0fa8bfe837b012431a91e124a2068c1d485a70b46092a0bec01100aa1ebc0148033004e4eac85f87850a5e2ffc2a3909902fa3e8c035902303ea4f44852891328e647820bec5c1105642ea02fc02726ba084c03180691f46422ccc7866a8067009c15c803320d6017c82182cb057e3b4c16f905680bf1e9ca2640338572009c02482cd05920b0c769904320ae41543d39459032e0a52013c561215e009c019906b02fa017c15c82cd05920b0c769904320ae00fc98d90550f4e5164149829500ce0c7c1a794bb2d19017e019906b0ac242bc920817d00be422c019906b004e15848578ffd263618cc76994590a5e664448a904282fb017c84580270ab64a6c84c415d905242ea02fc03320d6009c2b090af0a92017c82194590c66490203ed9812045017e013803320d61584857805f24ca3b4a02fc05f006641ac2b090af00fa415c0f886ae80fb009c2a4932480bf00cc83580270ac242bc7fe8e870f5a1ebc3d5908b20ae42ec2a492c128ba27dc9d883432086408c3258ed324464a4c02981ed02ba0f140de40338ac242bc019804b8f5a23ac84540339d0e017c82b82d90066410c02587a728724b04a1d8293211601b418a8fa3009f505459c4033804e017c82b82d902fa3b4c2b090af0596013c7ae833f239e42ec03e80330a92156c1f3d08b04cf16e484c407d8ac242bc01382d902fa3b4c1658ffd00fa1504478909924b2169cad895c9217d00ce02f905705b2009c0be8ed3067e473c85d8561215e0b2c0278f5d0b5642dc3f187891ffa00cc1338a9528ea272c92c886f2b6209fc42090bf07121e8c430433f8ac242bc1658ffd004e01b403a80711f46422c811852f0b7653ac84c88c90ab64964998855482fb00fc2b182192861013e02f905705b2009c7fe804f217e4c6c769817d0aa253ac9b890231f465dc47bb417d8ac242bc7fe807d0a8223c484c9259067d013e02f905705b2009c2b090af1ffa56c448988ef009e01f4769803f02f901f628d82d90a5e422c907934f13ee4cac811404f9ffa56c448d88cf04ce017c82b804f1da653ac00090c3204607ac261937280bf15848578ffd04d2017c82182bf07ce013c769805500fa001c00280451eba15b485f95b11226246c48e88cf05423dfc9b8832d026a04b47d1456d80fa01147ae826900be410c2b090af057e0f9c0278ed300aa009c7fe8e870aa2660ca7590990cce408a2a8c561215e1e244e7407d84d2017c8218561215e0afc1f3804f1da601540138e851d1215447ae856d217e1e8c31984fd0a92156c84590990b7216ec03e99828adb158485782bf0f1215b47fe455180be410c2b090af057e0f9c3c48ffd0aa242fc2b6d4052b6115462b090af004e1e8c31984ff09fa169c2a490992116151e1849318809f3ff40198027007e158c98d82ef272a086498b80b11ee62a5485f8fa32046013c7ae95b101724a8a1f3c05f2086009c2b090af03e23b4c01f82ef02f907c628d8561215e0afc14c802700aa14bc2a0908b213207c40038005008a56f47ae833f12262474150832d287e2a2a19fc0271ffa56c413e90bf2b9642da0f8c0271d0e581485b81f1060e0c347ae89e30b4e055c3b1946b06f6154431686630a2d07c6b0290b70ac242bc15f8ffd00660a6403f8913122e24744e982a1105642ec54583e9249a16243b184fa80bf009c2b090af1ffa3a1c02587a705c6502c1498f5d060e00b402f851b28b2496c316858902fa3b4c162852f21160cfc33194cd1f46660409b80b92046532c46580de82fb146c10c80b1331e01a484c85272115017e02582e30f4e0a4c0138561215e017c162817c80bf012c3d382e305263a1c14a94330976502c7ae945b217e009c2b090af1ffa017c0beced30ac60da499b405f8f0a017c4e7800080bf07ac0f6844307ce408a013c561215e) (q (ReplayFast.packedGroup 6 0xc402790bb0ac242bc00685530aae15a41f340dd8ac20374857404f8ac242bc027905701bb0b1415f8ed307ba410a027c2b90ac242bc74380dd016e4ec482182cb1da500a6018800d0ac242bc0149057058a0afc1618ed3208641ac2a9803d0432155c2b489bf2666422a014c031001a1584857802920860b2c76985532762155c2b483e7217500a601880dd0572003483d8561215e1e1c743804f239e42ec3f1943b00863d7494f8593005103762b090af20d60b6c8fe404f857215848578e87001e0014036806700ea3e8c769908b059a41aca1c80dd062a013a06ed439051e0a4c1cd87630eca493c158830507bd02de3d083232a3e0a440038005074e0e6c15a924f0eda0c141ef82ae80bf003483d8561215e1e1c09b99870b3e517c8218041271a3ff2018d1fb006100ce2b08033215d00c601890c280671ebc8f8403180623b4c006907b0ac242bc015805f2422582484c858f1eba438485b80b70b1266243c380dd21761eac3ea89cd119e66ac7d18033330e410a019d259001a41ec2b090af0f0e09fc42a8033217d02de2b090af057202da06ec00d20f600c4769802b00be48442b090af2132438440e90b6816f0b2c194904280bf00c47698561215e3a1c48f80b705720b3416282cb20d6415c82193252116057485d805f01ba003c00294db28721fac1ef415d9d0e17042dc8fa321320d040a8806d270650ea09bc05500a6415c9079022816f02dc86140dd8ac242bc1968343273a415a025c561009642ba05bc9cb001a41ec2b090af0f0e1f543d5815c80ff1d448614033a4224964a2396152c16162430783070d0d00c6006907b0ac242bc0199057276242ec03f83391eba00c4a0980b5a16e02c641990c280ff01fc8458561215e0ae40589043059241ac05a90a504324e54cc79332816b00cc82b8561215e02c482182c920d60b7c7fe93b1217601fc84587ad001a41ec4b18965253a0c742e090231f46083493340b180fe422c019905705aa00f44f080dc80ff47c4019c561215e00cc821803d00fe0ae4161906b016a42fc05b908b00d202c410c81f0816f003483d803320861584857807f07ba42dc05b8f5d253e259494e82b9007a0b0c835941b20461ebc18e90a5266e4e5406ec159266502de01990430ac242bc03f82c320d602d485f8f7303e101fe019904300fe0f7485b407f8066410c2b090af0f5e003483d87870faa272c908929f1eba01fc84582e502a662ca03fc00d20f6158485787af0f0e1f544e59211253e3d744e4891d0066410c030942f1f46044c172815316e100ce2b090af0f5e003483d82bf23fe158485782bf001a41ec01b925900fe1e1c13f92112c2a58243d7826900f2131c01990b721c2270c2c98791213217fc1bc822d02b223940a38bc08067158485782bf0f5e003483d8787103e20d485d90990c623dd47ae93151f4500a64b489d30fe9009e2fe87210af626ba012d3b12175003601290af001a3b4c1858920804b0094845800d1da600cc2af90992632009c82180252116003476980330abe42641849057276216e485d4027806600347698027005242fc31e92292ab60edca3691b501520692014c033001a3b4c2b181f0804b003476993610a9a00cc857400d82c642bc09b9023001a422c039925e801b009c0b190af0052410c175906b1d0e012409b9023287a415c160805504d2058499c90a503fe09ac0b58e851d121324296817d1f4601acae6800d1eba02dc0628025000222d44ee94831192231c325864d11ae247499e83c507920f1c0f4822b04b618eca2c94690aba162484c813d01ba037c23e82f908b505f60b19053215d04de0138163215e4ce4852802920860bac83581ff00f23a1c0d68223026e422c4b99057258a0b5c03682e6826f009c0b190af267200a482182eb214a41ac2a593ab111a42fa014c163215e04dc845854b2896415c014838124a500a67d18163215e0e3c0138163215e04dc845944b20ae0af40149339214a14fc95c85a8826f058c8578137057a05f209bc163215e04dc0bed05724ea414c7d14137804e058c8579339214a14b40be80290f32012474395d50f72408c0de9099289e1574ae1859b1eba13f485b863b0f1e09f41868da1122657d495981eb123a0f1409a813700c23e8c196825b2fad06f6014802702c642bc99c81bd214905f6014802702c642bc99c90a50f320124a1b84fb2116157484c817d20ae0af40ded5d5204616ec7d1806b05e105f60b190af24ea2a4c7334163804e00cc0b19229217e05f42ad81f082fb099c84c4163837a415c0b1908b03da05f484c4267837a415c0b1908b02fb16ec7d1806d02f907b6019851b004e156c2d385a5214a3d7485b81ed20860b2c6d081eb03ea0c7c81141ed8b46169c019855b09ce13940de905700f2009c024817d03da0044038822313e6068a0dec03305a2139c1338027037a0a5482141bd837a233c4e682c50f5e00cc28d947485a300cc0139229217e222485286350a92156ca34908b2132151c82141bd80aa0b14019851b00f2009c168904300523dfc04681eb05a6156c85281f5204606f418fc161009213942d385a313e64a42169d099061251ba168c267004e1e9c14ac2e32899099e16280330a36009c83586af20860a541338f5d0642556c9204295804e231c48e93491116408c85f81612452) (ReplayFast.packedGroup 6 0x941369050845b02c4005835f00260064099802504da41440ffc0250456209441d81ff045a0af475785bd1e6108b61358faf0b7a43c2115c26d04d607e2045c839011507fe136826b220e40dc15e8f1c83f70afc0fd40b1905e20cc05841fb857a3cac78d85bd1d5906f601281bc83f33b7c0fc9113057a3ca20fcc2cb057e3bba0dec26d04d618ba068c029006b20bc40f826d04d60342012c035107220f4414826d04d60094068d6c50ab216f4b614035837a00d441280b0806b1fbc005836904d643dc01a8159029e054c8c58fe51f0a0c342c88ab30b7616c4068917c837b002c1b4835f04da07e40ac814f02a607ec0de8fd91efa65b488641bd801605640a781530fde0da413585bd1e7a06f42c88ab30b7216c40688fd483f709ac81b85bd1f6507e6136826b14dd07c6243989483db46248cf85bd1fc506f67f1830d1f6505f610591ec82c73b5c0aec3ef087904de5258f4c82573dc489d8591229903769cd824481a31dcc9ad40b7945e292c83b40b5aeee440c86d82bd1e0102c6136826b011f411485882bf20b1022e136826b223243cc15e8f3280a30aec88b4047a296440c15f90da806b09b4135911b21ee0af479a403194ee5c8486782c521dd0096005814f04da09ac012402f8e1a17c43618752803b20ac7ec400b803a011c26084bd006a007402384bd098200c4509801d06ce00bc005801901fa011c41e88291072130c1b6835d0ef21dcc3b5877d2f0202c454698b50826291a023c01d06ce0d7450987790ee61dac136800b0efa00640459781016200bc02380fd011e014452396ab11b101467308051097610c2047c02f04da299c5358a37011e29ca023ca13003a022c3be876b0ef20d743b997810162120c270826d04d63e3c7c680470576216a058c36d153d023e069829b1e91022e00980192e6a3ee202bc5e10d5a1d0200eca13003a2c7402b808b0bb2426a045c26d20b220ac12190bd153e0d6456483311f4a041cc1e405f890a431a02bcb1d15da20e441e8057162e176434b826d04d6650cb62908f0802103c20d8427153e63945708ad91462083c52d4057907a20cc414883904da09ac4f785d92096424c81b90952d8a2a7c1ac836315922adc198830d11c6598200ec8a90e662bb404787111426004c00c801d0eb21cac541812b22c900765098aed01161ccc0478711045e09b4009801d0efa09ac00c85eb107617c402b874500be4d4c13786fd0c4e2a7c306836305ea1afc01796b3075210fa045c733011e1c443bc87730ed61df40458a83092622a43ad87570b9a17ac41d80d10be21c6457c93a5022262c4b1a408b8e22022a046c72b14e25a4a045d2c9107a457a03fc8a92a4d014e386805280fb449c8a385332271017e388800b003212e41aa91ec80af002c009801d003217acaa540538e565944362883d0ea90146cfd8430809712a452b40479cca47d201ac22f23e900ce14d8fc0806308c48fa402984da09ac81e90511f3a0afc19890a9104a42ca012c26f107229ba006d40d008e1912000c00d20f6158485780010a361484299853b211642647698025264a4ab455640258ac242bc006907b000214ec7698533213214848458025255a410a012c02520d6000428d800d20f6158485785332132148484580330a763b4c0348537214a4c940ac905726a63ff49498913123a50ac03e40258ac242bc006907b000214ec7698533213214dc852851b04323d92000c00d20f6158485780251da6000484c802911924844cc580b4805315840068025006200042bb8571213241ec769802b005242bccd58fa300de012c02a90570f9a00d2025c5610062003401280010ae215dc769804b20d641ec8578fed204619bc0158029213266ac7d1808d330607ac0fc8f5d097e4712025c5610062003401280010ae2426483d8ed3005600a4857804b026e01444e589cd2422233cb04998b263e022c2c490b71eba017ca3740518ac20034025907b00524dd48574001801a41ec0148561215e000484587ad21ca158485780251da6003483d99890056183c000908b00ae00a4028808d03d61eb401885730f0e1f544e4929d0a12192c03f86ce80a31584857800121161eb4006907b00522342000c0310ac242bc2a790a5000223ac8f340018062153c852800d20f60094769802b005215848578001123e248c90888cf3312223c355906b026e0232000c0310a9e42942b090af005200947698889217e01447d1815100de014c0588f5d000207ac0ff81f503f641ac8118ffd026e0ebc907816120ae4e74151832d078a04b40979269000e096c33a81a72b424bd2058c0251da6158485794530122665482b4053801a41ec014856111a242ba028c0310a9e42942b090af0052003483d80251da6222485f80533312183c46880251da600a42b090af001a41ec028931d1ffa4dc4a2f8f5d03d607fc0fa804120d64cb4811405380521584857800d21ca41ea027d8fb04c100d602992270cde408a012c029001a41ec2b090af0f0e02c485b91fb2132163401287d50c7257044e589c9004600d401b8f5d242224747fe904302a60c8426d955b05ca501c85f8fa10756184c811906b214a4d2410a93ff20ad00962b090af0f5e1eac0129056805300a485b80b7009e3b4a05bc0dd20ae0ae42b090af1d0e0b34165906b016e410a027c029216e)))) (q (q (ReplayFast.packedGroup 6 0x13dc9288b010f463ffc30b90c08ccf133426486668b4b26142d24639aa1218e458347a7a7ba4dbc58846a98236090ca9e467584ce00842798640835706e4b3281ab0cb519ae288924b0ec6198e00284fa8c7319d445486630bca18e4255915f29a6560433586a90f4e288a354c66322be1f5c35487e5141d1e9e45499b68c7322a433195270c711dae27d8ee28c731ca445495510cc6179431c46758e5222a4aa886630bca1fd433a8639a9a618e233ac66300fd18f6454851129661e9a31cc6750cd61dac31e85dd0c7228e23b5c67513fa27fc2e7876a8feb1fd445486630bca2a248af810710ce52cca6987f9099a1324265866b1022283c4fd87070d1e1c8411386591d262672408c4c90c7a177452c868f105645ba335ca050cd6293a3fcca1115ee18f452e47f58cc622a4a4f47eb8c722a123f2c63d0d66286a1e1c6810f920f0a1bcc4892366039425c80f506f11f5e33185890bca131c264916922f613e427b800528451aa635489f90c7a286a31cc1110c711dce42a90a28ceb12442498a6c8cc719d436288a90cc616243b947c58b9e41fa3b9c5e50ee51ee643386588ceb19d453085e50cc61b443868afb29e2285431ec5dd0c791e9e4098a428a8b131c26480850a8919d633185890cea22a4388822f0e5217943d388130a221ee431a862321964d323dcc4c70992456a3d3c711045e1ca452188a508ba129425c824b2fba500431346758cea53e450a46758bca2bec2f286630da25504394868b1152554458984c7099a132c3838b1915962b6c42a81130c32355490d898c8cc71afc51986b70d7e1a2c33a868b0f4e162450a86630bca131c264842715f602142ee854512f223e4a9f975a8cc71adc388822f1152179426384c928d61ee4a3386628f7322a426384c9148619b48ad46638cc6456a3d3c6b70d7e1a2ca7c86748f4350a430d4773898e1324846877320f91e4639185b70356649a3bec4ab06851de625583548ee7453c27c476b823218e23afc9a112bd19d65308b130cea28ca3aac6bd29a51d4e388848923660ebc25c45e58be2179238cc4ed2b2d17962f292d88d5f076c43c985c8cd7174c31e45e58d161b0c364866b0bca28ca343c8551df917962f28b130ceb131c266870902e66704bd04449889239a2335d54d14c119a61be842f2a51199e26d899b0cb517962f88aef0bca4d5c3888a608bcb5bdc43388ad0e52179426384cd09922a14cb4935710ca1d6c0d686ff16261a2c35e86c9163228cc32f81731336263c30d464d8e561c443ac463d898e132c48c870b292d18e626484cb0e4a491c12b46318e8607fa2f2c5e5156118be38792368c5b029410e462190f21a1230fc58304cd184ea4589508bff05ac10e45e58d9228cc35e86c30bfe2c6434587230b6e268c48899270c1a2c4c37f870715de2c1c2f293568c1b1c8c2db89a3122208a426d84572c6117fe35e872513361a2c58c85b7899a13240d8865a8b571cbca6445a988fe4afa2d2c61f0db218822cfc7c926b515b608984910bb21c7456792811ec6112ca8189b486370c6c864456185a209920ced67b033a121cb8d831b077115761898bce8ab31ac4c8b45558e8255bcac94553a2963cbc16091168aa31c5412186468a97044412989072969151e4c18a7c89c31254a8644db8996133447444c189ca1b1c38981912a9206f49dc86090c0e096c073838f097f1f5c2bb44bd881e10542048c2087a3416c831852120b904de19c93e5019102de05b81368347060419c4041808260b40d140618e560b5c13040278f721e54015896722ce2324463921124b2247494e94472c1609fc99e80610a121c1c23c82f906ee0f4401344bb90be41a222dc70b13e1069e18080c8834300840d081a701ca6042218c48904950fae0a7972c87cf0f9c1f58bd902f230da1f5c17102ea32c21f3cc93184605cc6fa43dd82925e1a1e4c79d0fca07fa005c00b16090f1e0058ad2875f002cae643ab801664021d4c00b30b10e3e00595ea8703002cbca4379801666121aac00b2dad0d3e0058eb28687002cc64433f80165c1219cc00b17f10c8e0058d44863f002cccd431d80164fb218ac00b21cd0c2e00593e68613002c9d142f1801639fa175c00b32190b9e00592a685bf002c8f142db801648b216bc00b235d0b56005919685a7002c3fc42d18016421a15ac00b1d690a560058b7884fb002c5bb426d80162042135c00b16d9099e0058b2684b7002c4eb42438016236a116c00b119908ae00589bc83ff002c3af4021801600820fdc4a9094a0ac20f6c1970d8e06f633b86f92f8d04ce122824708ba03463758260816317c43ad408b8c4e1b4201ac9612cd100a64368000804b1c343684019a50e110a009c14f27b9002e005836f153e002c0128013029e02c4045401380160da41af8019154a009400985f501a1004e005836900320d7c55280250052004c005836906be006455293dd14ce046413680250ee649240de813302b200d20decfbd1f6e20d440f8a50826704cc13581ff058a0af44178fac82670094136826b1d5e3a8c7528835105e207c0fd401981620064012800b27ba053c9a2822a8117022c1154019804a002c1af801304d6006409980b1045a056412181bd1f5e0afc7ef8839104a07b20dec00b045a054c0ac80b1004a09ac0de9093104a16f450b42438162) (q (ReplayFast.packedGroup 6 0x4a0c2e59819150915262478549154e12cc56d84752cc62ae22a4c95712be46e44ca92850e82204454241338266029a226c401081e106c2138ae315b65eec519413382662bbc26384c911ae2a1438f8777089a39ec7388e75081e106c213854915c62b6c5199325094a2c3246bc13315de675451984270e3a1132099c4c911a21ddc0998a8491a322ac74648cd8d72190a053c0a7163106ae2ec8111035622fc4dd87409197105424782a6919312ac43c976290cb21e47ac4777899a132c114871f27dd182e30581d3030e4f022dbc16b33ad06ae26484cb02931c742e24133a66a22ac99d86710cfa45ea053ca610b6e1ddc0998545098e133450a8b07163e177c38d8703014e05ac0c88b130c36263c0a440a78a8a2c7c381871b0bbe131c26580a70e7626dc4bd859701ae2ae40aac4890489029e2a28b1f0e061c6c2ef84c70996032c0534149936e1cea099c7770b6e1514099947f032258cc91a82492ab2117c22e80eb01c21e840a48b070e062c7a0a4c545163e2a1438d864b15de06ac5718865118e086c0a48154918f07040e5833882ab2ae456d81550146501c86f827315412196200844c8f435cac45a82d504b904ce2db87770f4204cc0c6818110ca2a12437c8b521d5219645a93dc82672c4c2a28b1f150a2c1c09980eb01c22182099c4c90996091c12281330dd611740d691c102121744ac247a18eee16dc3fa88c70e4608a426384c910de2ae424480ef048a2c4c0b5818d10ca1e82463c7010e062c02437c7770fea1c8c43789b50e7921be3918229099a132c4a7886f098e13247388e751cf6398ca3485491cd61e7c1868e8090df131c26480eb10cb39c473a8e7b0a9213e23bbc5b70a8a1c5c3bb963d01e24754125953d2c8e117c22e8b1f10ca21ba347c24b08ba22d412e95a9038a1a3c16a48b5823e046c010486f878e2a12432c71b02d6192c26384c904522c4c3d08e711cea39ec0d5854923d6085ccad8ae28eef16dc432824f0eee51fc3fa8a1515de124c3f5c5d90fd521963bb8a852c8e2194aac47778fea1c6c4378a85162628549fb8701236a2b6c55c84790eee2b8c45a98e315dd22d6b2387010e2e131c26684c909964f14902816b01ce186c16a85d9131a4f0c90d81090b891dde38084c90996562408485d90eee1712437c7f5162621bc50a41ab899a13240d5486f8e0208a438d886f08ae22d4b3389b4916b176439d486f8e021c6c26684cb27dd1e8626384cd09961c043d0486581ce218616a93348b6f16dc519485b88aa128c38a825d2382074437a8339026e1aa222ac11f2afd113626684cb0e7a11544da844f089a253a2dbc5b70362170c5424455899a132c153845508ae4fba053c73d014e165a420cecd07b11f9638187e48f232a1457787310bc916de3fa84c9099a1c6c32d920913721d0439e87030b6e29843c88b13150a2c1c408c7f90bb228523fcc63927b91e4626484cd0e36196c4d189110f22095424c825302222bbc565835b14291fd62a28b1e8d53090c9a6468f8dea04da31cc11f0d511796241849d068516de2db85e48c1b12ac39883712e2265e22f2c545099a132458f8a850e36515c4da89990cb6170e0d6933487b70a6c1ed45b78a8a133426582290e4606c42db89a32412244412a845712a61c0458f45458fea18e430785450bca18342e18a5d108220422e1c68f0ff2170c3fa4841a9c21b42347c60d108218e42f2868b10221a3ca938a4e9023183442085452a4e2972306c60d0a8a2c62306c81110b61c8c31c87090fea131c26684c92dee219c32c899b131e1834519861b2a6e05e456d485b8d2218e2408c6390bca216c53c86911021216e31c87f90fea1a3c2e148118fea595c084863909921fe42659969035a56122e1d27b2dee202c43385c28ff3179457d85cd0fea4d5c38785cf160d18e631c8aef16261c342a2872924f65bdc456880b10ce1d643ab85cd0d162c642e1c4cd0992132c39085c32b0619622d1c7450e224f14a43822f24f623dc31345458b461fd443088110b461afc2a287f90b461adc42d45458b461adc2a2885b94fe168c35b86bf14521fd426496f7115a4a1c338866d15be06bc80c45459022216c38585a30d7e1a2c26384cd0c36265c4828a330fea15144088a8706ca2ae22a2c5451429216e2a2885b14292186cb486712ded216e39388410bda2c1a420c8ad0fe920463fa872710b62104430881114a921863fa949d1083216c42085cd0a8a1fd4504870f26ad216e42085cd0fea1c9c42d87112c59216e42085e50b9e293a420c84114c215143fa85a30d6e1a2c26384cd09961c44a4393c5019605ac42d8a0f0e0e165c4be861a90b752743fa48418a8a1fd4393885b0e22210450485f72c5921063fa87111081216e2a287f50e4e29544fd8811915e17b23f2cb0729fe28522a2c85b160e168c35b8b130fea168c34584c7099a1c1c2a289930c3605aca53881114c115163f288610fea168c35f868b098e132c4bb897f0a8a165c06580d5290e286a430c5e510b6175c2e98af290b71c3c3fa88418e4e22bc2f5875890231c242d186bf0d16131c266861b0ff305cc51947f58c722bba2d1c63915de131c2f285a30b121f9445690a720fa526c09884f9216200fc2a18ed48fcb179457d47d78b0207fa2d1c8ad0e4e179426390a720fa1d5ca4d875b0b46) (ReplayFast.packedGroup 6 0x66820bec72909564cd4b88817c934313642cb44e989d216c24cec489296125ceb23830a917322acaa8476191721d82483cf63120e303a461c4ab0e622b4245dd0472932418a420c111022633ba3fad2b12b151d4e1668ef28b471c7c461867a81ff236453885a31892109c07f8d250b46378c5e68379821e0de207fc75311b21cac6f185a3092203fc6248bcd0bd619346608477096a25644ae88fd11c25e8472b802f2e1e39223a9c8a911b1168e71f88d90b46378c5e68d25021e22b42e545a391b21ddc07f4251867e0944433890d2372290c49b8957101625ca19fc493081a06bc128890d121646e449b894512ae210207fc0ff1c7e0cfc6248bcd11b229c46928de3021e109c1bcc72504f50cfe6248bcd01fe38fc728833f1176330219fcbcd11b2312472880ff1c7e0cfc6f18379338636cc3fa810901ae381c2e98419304d0cfe2a28cc109224f7499a87531b66035cb30895d11c25eaa07fce5101fe349446c8bcd093e22b42d18cc1067e12065388de2867f0354bd5810f11ba237cbb788fd0896588207fce5111b22f34118833f093a595ccb48cc101aa22b4b7b8f5f020602f407f848121560f8c2624997890a254a181c3030fd9264e0b4802091775bb448c43798e220de2053c0a71175000e05380029163029c4584761814e1d8245cc0a7117122ce05388b2930b13b4322497f8926124467740b7816e28ba4bed46b24a247b246cc8d91cb503ee40280fb2ddd25e640296ee92ef1254c1b497589ae165a46ccbcd11b238fc4b88c4892e75b1c19b42fb89220be4b2a964283cb0bec8ec81e491971c7435888ca92e317642ac48d991b2396a4b7c377298925b642f90a292cf1394369991c92a75aa4a0848d991b22f3439888ab2aa218341b388d091df1c1466048d9979a23644778c471c7a348c1898e05092624d6b8b8aa6920b1034b4a48ef91b22f344778d251c7e23dc1a98db291ef124cb8b966091df2f346928e3f1bc61c7c249867b2372255c4da96611b66672423b84731982381c8da94ad1ca2310cc4585df0e7523ae5548f6091b30d7409788ab179a459469248d19982378c5488db2919b043c24c80832c690abea9782af00e24f0a2d1d4a7290e1c44117872924f65bdc45693572a4e23dc2d1951d0df91fd6243928b0e2258440cc80612d623adc9d640618946018405e91f6880f101c94247778e1e17acb174559884e15620b2c1650eed1fae21382a68c1b4f7439884ab046222ac1b392792f320d84b9a8349268e18323bbc07103c917fe2498c312505172e0978fa4899b0a3ca49800c89970624be343d5928224c4247829b07a9132619c8934889b13b4ac642558e260c8c27993b8814f132c26480a70fea0954226868b0d2e1ab42e588cd12ce2bdc2ff8109099a48cc50885cd0ba2047c052958d09ca2c0a2ffd3dd04a9172e12a84ab2b02113446c87f4899b1fd405384c9099617fa263c7c912a5113612a84c7014e1fd43828227099a132c3bb93ef0e7a115c22789b515de0a9c2e5844d16311dde38e87f48dd30e043c84667819664b22ffc5d92465136e084923284ab095454244c784aa2a1426387f52ca623ac2639335035a594c05387f50e0a089c58c88d10e36199a263c7f514661ac43fa871d014e1fd43828227099a132c46893ee84ab029c3fa870504aa1ddc227871f08ae49fc05387f50e0a09543bb88d115dd095612a88ef0fe9095634587f50e3e093c053870509b6115c22786b10d5a28cc57d86e904aa095c0d687eb2506285456580a5098e26dc47e85ff0479131e3fa871f014e1c14263873f144216f458384e5102e3a3a374c7f50e3e029c3828909237223f44da823f047a1cfc065816b0b9a603c4b644db8fea1a5c05382270fea1c1438f86e91632181426d89b70d161ab457d97c712d91ba605382270fea1c7c38284cb099a1ba4482816b1f8a2b6c0cb88d892db288458344638e5a1174231800b2b4622924b4c7a309ed259e3fa86b10d2e28b24a9d2270a26254603793b48b971c8426684c90996486c4cc865b035a4ed432c810910ce59fc2e5494f88ee5c9a491c4a510e6229a2a4d67d0c0a1cc49da85490d0515162489754814f15140538b1e92430304010491f91564a1a48bc48901de0932132c72f04d60992053c0a714c1245630284e52f8e15bc0ca81850a1a00841918583251123e676b836928192396239996e814f029c47288ee91e3039c07b802091df1a8c58948e5814e2394475c6971631239646c868b11d6558427688e5039a070c01086050e2a08bc39686fd01825562475c6ad15f52396ab081910e5a4c8ca64859f04391c6638a81d904d6090c38c48dba76a16ac03780c505a204b246cc6b11465235e2868242878f12ac1e348cd8d2e23323d0c2492ab2117c22e80eb01c21e82260c5e709811a3ea9e80f10e2e591c0c0868e919b1a8c5854811831e5074a908339039a024c10e47e58e5e181438a822f04be56a49b5826a8b4b1224a6141ab8e2a181446640a78a8a029c58f413388e621542d284b2814f029c53081ab02651e463968605095609acb3e826530ba152634486b926dd06ae38087030dae2c1c5898549095a1f940d587908a932bbc226854933aa58f45428abb14291526577872d0992132c519854915c621e4bab8f5910162b2c24894ad15b62a9c4ab91b92436))) (q (ReplayFast.packedGroup 6 0x153cbab8879104e20840008885212107562528879091208bcbc590c728820bf40ee81d50041153e2a7867b17d61054681454f982610546e04509a14e426c36a85670ab615a42a7851b216241f476a908d0f0e0b343d693270a1101d603a8a2fa36a622c516d9151ec5224e943831b887e41b203ac07510be2b6418d91b50e6617648518a2d212d0c6e03a8ad910be41a41b1844480eb46d4c458ad31ec627044b084b70cd21ccc8da8ad30bb201d418d883d20bd0c6e8a18a2d227501d639991b50bb25074396843b063628bc4ce952123aa000407282790dda286c344844100ea14342fc901b20960f4c41c832104de353a18dc43b236a17643a089b9117a0d4ca0e818f0e5a08bc433953511261f4457c889d2a42475413c831b0dda293c41e86c10cda0864b628a6d09a6355a57cc5d9145f1ccc5174af7822233ca569c5d915a62bb63968ae295a70d8c221905f107a41b2332cad30cca2bcc5764af5884e106c60f4af3b3aa2bbe213841b18492bb65768ad295bf2b7c99d4aed8bb2645a332c66508b62b4ccea8adb884e103c61546658cca116e255872d09125d5c43c97bf08b6076c541c7e714fd1996569866515be2b4c1a986650ffa6754255872d11325c4443a887110ce12241178a8307024aac17f96d48ccb6754255872d045e041c99d9287101e219c1c091b5150603d4a3380d10dfa19948a1836308852a0e1b18443150621445034ad3b3aa2b4c3968adb097a2b84571d75710524a1a570cc270842379a56dcad315b2217ccea8adb0bb21d044dc88bd1122219c56fc8292cf92b6e943843f22a12b669778df295a76754569840111922b64613841306c62ff256cc41508520d8c6a74ad3b3aa30cc2ec83530e8226e428c84ab0e5a5c442449335035a541c10047fd89561ff4401838100162b3e40e967c95970e04564c80f0fd92afe20a8d4e95731ac459a4ab78d462eba559c83d0ae12ab62058b2e95532d745db8ba90ba25652552c5d116690bc63428a9f0a1a0bc42184a9395265582550c6a317952946244818f283a294254fc6ed28492a562e8913c8357565c97181aa952753749864a8d8d462d8a545c6a30d622cda542c46b2cb12a0e14596df2e1929fe1be83fe94b7296c0104a798e022f2a3a9c7530aa516be2d796250b6529dec6c874094e7044c7f34a6d891255ac74144d3aaba3fac269915281eb039407a4561894e1582535c7412ade051a533c6a10e812986ad187fe94bb13c4cab4a5b8fee4e4a07ac0f504d5296637780c894ab27044b099409437073450d4a51849a09e60728278949f073434080690439292e0349830948f17e482f4a398e5e129c8e0826103a60b4251bc4731a0128ce3518d0e94631b04ba04a2fa14e426c516c6c10bf128a620994c49447536ca9a8eb89437070c0104a178a1a15ba50ac1c30302087a508c6c11421284e3fb846e942300841c79546941f1c742e8950085e303941784a098d4638ea502c48915e927fea4a932093fb0ad4b0f49fb9886395462349f99886423a4f9d6af2f4127be40599dc8267106435581750265187ec218918837b5bbc33b81bd324a187a4cbc5d90e8123ce3518daa91cf1a8c93f48d191fa2462420c92b08e6124417c98172ec109e607a802084ef09dc13c87608ee723cc00144cb8c12132a384c85502ea53f2240c9c112c2610222dc231085a0a0c1be90c71cf2538cbb982fd030e00821cbc85502ea0e5a0bec40f33d1013e0df8181009d03fe07f8bcd0ee636cc420817d29c23304468848082fb2f340be8d2510821dcc6d980ff14e2378c087845b198227bc7288a750d8a1b2472b8e490e125ce222dc17d1a4a2f344208a711bc6043c45480ff2a82549c703812f0d8a27cc72b417d908203fc3b98db3179a22a453893dd2a12042472885d308b605f466048d1a4f6202c06982f9132e2344a898d2491a354dc70396f710ce49ec4059969296e06b44738e2090831dcc5e68e5b108227e466087051b6623442ec981513e2044469249f990820d744208de301fe51fc72b8bcd093e22ac30689972a6204bc70389f390be2afa4cbc109021e4f7469248419cb638fc5e687731b6603fc42089971982562c47d91b913e65d0c69249f3932e3304ac588fd12b21c1423a85d913e20424cb793b5038e38824cbc475132e176439891c90616388438e9647091e3944381928090831dcc5e688d10ee636cc5e68841132f23dc69248419bc61dcc6d980ff0e62472499a93dd2e8e38840d681091c0e103c17d97491cd91dce1b3877282fb05f4a9347738ee638fc4208cc1132e27bca848e5093df349471f847714e2378c248974b1799265e3b98e3f115203fc11894b726764cd49ee84ab020e388443387c3035a023473680c3132e381a420c8a914e21ca407f8bcd0e22550424491b32a4e12e470392a5042e106c09788411f21277623d823e8ee70d9c1a98e5b179a38fc6f187731a4a1c7c4ee8cc113c311dcce449dd979a396c71f8de30ee634944eb91b51ca1275e33d91b9136a1c7c38191088ee71dcc72891b5198211dc72d87051bc612445e684b513a7257c4ca8f628ee7378c72d8bcd0ee6330406a89191202238454b47739cb603fc24482491cae1cc4ba39335254a381c122885f04161a8c3b949cf933a0c2a4e5c03f0449270e2798644937b17aca7449af8d8a) (q (ReplayFast.packedGroup 6 0x1a8c42a88910922219c7ac8c8c863f01d464d41778a02052206fc80b0a02172205cc3e9177601d41f49909060e14c42b48617063e1c7456984933282124c4ab8959237223f48d1825731fa469402c80b902ee05b406f431f87d214c42b480750e5e0c7c47285d517565d5cca0881709222e4a18fc6170ad21734c84895911fa63f48d2959f019605ac2e885d5177a2ccc34488050b6249c40e486bb0b566174c8e8581063d037e2e885d501be280c45888d495a717545af46178baa2d222b4c5d5174114c603a83e9321215a438f84930e7e27044b099410a622d0a2b4c07507d264242b484770c2e2b4c38e8b5f0e7e106c54786ad136e27041538b2511fa2584247980b070e3fa45b14ad38c2e01d41f4856932121c7439f89b7138223f443e89612b3e181447293dd0f5a1aec1e147adab222cba30bc07507d215a45d08b590d5a1d044e08961159a56445ce4569b2122d0c59e8b4908e6106c356871d054e123cca243e98bb22b4c03a861707d21eb438f8605195a1c1439f8569136a26dc8dc88fd1bae2b6c5708a691f8a29f40b58e3518661c4c35d8643206a1cb47ac4ae1981e379c432c72d10c92b6e3568e2c95a71eb430b8d148f5b01d43d684932ae623ac24986ad19262746b4291bb32811eb61f480750c2e317c3d68741136e270447e8961234a34040b88acd17ea3fa468447ad8d5a345a1f4c5d90e66185c183885f0f5a389c56c8741212e43042b485f91062209c41b8589216a42e485687e30f560fa44e8880c8f5b01d430b98bd32e2625c3a083530f592aa63828cac94bf1c143808ca694b71a0c33f81cd271d185e2ec86170c0a28b435d83c327b928b65288a2c81f313cc07c85b094a320f4cdb461780ea675439986d52b22185a1e1c1c90e5e0f0c987454f8cda153a516d5910a1122ee33893348c2f217c0d2843f03aa05547f790690d62185c622489399362b346f5457389da15ca43ec8fd16a22f2c421d80b174d1ed642a8b428eeb2ee45d281a116c51a265a48bbf30162e822cfc71f0e7e56544da96e3175112f625e859f0a4267422cfd0830a763b1225ed06f20ea14bc761448d84665a6a1e9c03f009208721e8d9d3007e0f4207aca5b01d20082072cb2d169a2cdc0b88ba480eb122439680f500ea181438a964915aa1aecab081911fd22a4c12680e514364c8c340859f0a1a08845288363087901d607a99d500ea46d4c79835315420f2a1e7ca2f2b290f2e38e873d136a46e45b3928317350e7e9418b90870f2ea45ce8b5b0343124cca040f580ea1cb4244822f0e6603d430287152c921bf48da94ad259612e421884bd03420394a3385872eae1dd417f81d5087e0e1c237889d145e417c2fc86b90a1a4d2a07ac07514f22a2c4498353236a03d443c848d14da0e7c2e68741136a46e45b3871f035e125ca408256873f29e45458a6d091a0d8c2219535145e412c1e5905e85e304bc8538f99211e22642de90a081eb01d4545889309120d4c3998a2d2f1646d407a872d00020bc436a851b073e0f14bab9287094a510453f8821256e209c21694350ae251a496688b710fa210c80f87b521050e7e399807501ea2a2c4498353145a0bc436a800114f246d4396848d14da0f4c1e788bb31320e7c823836305610e7e2448a5f073e091425c95330dda09e42868688917700041b18443117621f48344a6d97522e3c5238b5a916f42b48209089116e3b42523c1192ac90bc609791b50e660bc47cc85f923a217548474a2d80ea1cb425e8a2d146f20a4bab4a2f8ba22f1a516c85f03aa10fc95a9068912703d499a47e9b1022cc23bec42730f103d603a872d035a2a2c07a91b515c612365458a7915522ba45b342c1914e4284246833127d22d5a0aac43f03aa418207ac0f503b61ff41a989ed02aa0d8c2218fa115be19f433883630efa44448a18f2705824a5a3bec83d107246d42ba9251162a64dc5de415581ea0552332c71f21fd153eb3e936f276914260ea843f20bd116e3f480c50b0d01d6396848900ea1c54b24845b15aa1aecab08191261a2a4c275824d01ca286c99094c925ca143452844bda50e224c0eac50903a9116e03a871508b610c40728489259652b4b2484b9034246d4117872d0c0a1bf42c394670eea1d9417f9757070e217423784a9025e12f4345863f09f61434340867f056e227482c88931f4a42f419885090acd12f621f8733097a142483086b90bb2291a25ec5d90e8226d48dc854e88b71224396877d00e9075625e8ae080eb01d48da845b33aa0d4c332988b025e28b40ea8f62945b217cc45872d14662b642ec855b02223f5cbab8787904e4a1a332c45b33aa0d4c8da988b00ea19a433283630ab665c4664466588b619a4cea8353236a622c03a8a2d0ab728ccc7481dc88b746d4c4580753112156c22d807531122bcc03a8a2f3111116e03a9889236a622c22d855bb2e22fc222dc45b1ec627044b08adb096d0756cb887ac80eb199403a81d506a646d43c3855a8f5b27044b08cf3092228dc25a4787b1163d8c4e0896132e233cc24884b508e6103c68086691a1115a64da91b90cf634522b3cdc1081236da2add88b1ec626d48dc8d150cf6375a2a7cd1503bb19ec6078dc083ab01d4332835303aa0772284c4bd15e907562008adb03aa2bba0eed1b531161cb4399864b0bb23d8c4da91b90a12) (ReplayFast.packedGroup 6 0x507400f872d33aa03e485382f1025e18140cb8a4f245613cc07a40f983be6754396801f100a02e4a0e812f058218140cb883d149e03e407a42c183be675403a805b32120bc41e5427d832e5f320efc01f100a02e402d81df00ea6424396806b025e09f4302883d056203e41c382a5264219fc07a81ad0582062cbe6427db2122a2c1e5406b900a12149ee933500d61d74145838715bd077e2c48389060e429cc818a8b0d465ae427283b72f99007e00f80b905fe077c0cb8605065601d402d99090e5a6754334887110ea293c097837f04fa48ec7d2884f20b20e0440790bd06120cc40d68b57079e2e3a1bfc12f1f4a1ccc2fc91d10baa426a17fc01f214e0bc602d8aa0803f077c05c801f06560bc430281970e5a21c443a8899149e09f4427838105fe1fb418486ef0b0a565c2768a1a8657077c05c807500b664241788605261e1cb43349323035a28bc2cf8b6685e3016c5508648803f077c02d80b905e218140cb872d33aa293c19588751132492409787330bf228bc00f432b8cd21cb40cb8605090a4c8c33f8a5b2446512445384650656472c1dc828331650cae302843b313e11041378b7a85e3016cc4d864883bf016c0ef928706c6110c8369887155a4a5a0efc0b90ffe181403a805b090a1ff4285887910e2227443a889904fa0bc4427838105fe1fb437d846f06fe0caccf581df06110cae242832b150a0e8cc8e484f85161f64b534309a7aa0bfc3f686ef0b0a0c24ae7802085e31cccc8185f905e1142e03a80b90ffe1ff4396860500b6642499082a50cfe06b4160850b06c650d446d837d2eae203c40e8821124a213c0ff492585165a9a46dc1df08865fec41c977b16f50b060979903271e4c947cc82c120991ffe02d8a8b0c9301d402d990901721ff41e540e983922a7cab388050bce5d042d980e9283a121494680f508ce476a2cdc2ff288515b62f384850516139c3ec875d2d1e15da074c0e902590a8621282a680b70d4c05c856d00b605f438985890c0a183c1c483070e5a20f47458a610dfa166c83e92a1208a0a2c41583812db905f60be80b90e6604bc2c486050c1e0e24183872d05423a2c84d8fa502723d7c19089e70ffd0a8640280f905421ae435d86490ce219b443c93d506c603d4059953500ed19263968649015a4a6403495988c931cb4242968106420d8c4149757114e110c23299190c920ee2150c72d0c0a0ac41c382a501ea0a840c597c6870f22641c342b190b22972152c6050cfe01cc99042a18e26181407a941d03161234056922b0b425a020bec7130c0a08c439783530dfa160cce6405b86a601d446a85d90e6615b4c62812f00b61ae42fc8f9715da044c0be405b80ea235405c88db025e1764c62887110ea21e413e805b02fa20f47d2836310560ac485e833120b105f6cb88ce519d63144247817c80b7426c7cb8e7706c6424c44e88990562425482587e30f66016c198880d13be249415082a50816417c41c94332d89236e46d883d10565b7246dc5d92136000484788391106424246ac353017201d43fec72f27ba12ac3fe98391ae24b1cbc696930fee5c340628acb15bd21f635d8605261e07242d587c9283a12149ee87fd10e235c4037875d0fee236c1458ac903fd0ede1db87ffa0fa1dd695090448d5f56ac05494948adb0d4c357856d11d611dc05c84850eea28d4676996f2e763394663837d085a0a0c61c83b910a205ac8d288ff11fa26444db94fd0f5b1b8451347758ada1c144e946af86a615b423b87051ec627044b089b711fa46940b598fd019602e43fe9591146a12d425b848f080258acb9d82831a71199e4338ade8adb01d42b68353317a3d8ccb8866718a115b603a872f06a662f47b189c112c232342b684b710165d5c2078ca08ccf26d48dc867b18bd143635686a319610e1e3ff838081bf1ab465940b981be2eec06f87750d5e11cc286887d017226dc4e088fd12c2567c4728387083656cc7f48b24817302e406f807532121dd4357850d10fa1c745108b67178e106c24988050cce5bba286c87d0d5e1dd4302807501be642405c850d136a26dc4e0921b11fa25848d2959f11ca4f740b587ad02125f34c538501178e224e38e857b0ba21712286c71d0d7218145108bc72c9a201438997cd2dde2cec0c280e9314e143433a487d81be01d45a8477580ea037c357871d321221f44ac89b711ca1cf455b8a270eea1cbcca084912eae205c5cb46af974e037e05c88d50d5e037c44987051ec626dc47e8a7d1f8a05acbe68e34930f23f44db8a2691ab1abc06f88930e0a3d8c4db88fd301638ea449c07501be32b20bbc10902ee16aa357c0df1be5184638282270e3a588406a857b2f2e113c30889b081bf176405c807501be1abc344870511d611dc7b189b7138223f44b08919234a2b3467d816b19ea5f3467e979f17ce1b0454d95fa8d5f326c20d84b712ae46e4ba18c5e863f1a8c15340df863e037c344c7050b9312047b140df863e02e403a93dd02121c147b189c112c226d490d871d0e5e28b436081c9112621e4bab80df0d090fa657297cc863f01d49ee810901720fa435c86af0c0a0c7c38e85c90ffa28b4c5385010b8a15e42bd86771975185e3f187ab24ba1f522e4c98712c2239465043e980ea1cbc1f4831e8a6321e41fd43e9b17a3d8c4dc89c1117a258465f841b3282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c04c61801f16062ae4c62860d0dae1b6c580801d0bb24914405872d24f12ae658087fd1606007c55c8ac9166a302c2d18a9117de18345ed4ab9803e2c0c5808ab9003a1834358872f0ffa1c7439e89b512622f1c0898da905f22a4493c891f10165f0464f401d825e2d8408985d90e5a22ac00e927895732c04581849902fa176408c8ab92b6d2c0e2e88b0296271ac43518c0c96231ac45e84b0d8e8226dc47e8b0bab5a2d42583c0d731b52c1645590a69607007c39688ab24f220ac84d4a21a11e20f485349838e3a260c5104b0186e2007a57dc6ad0d622fb23e3c7c72e1119fe35886ad18290e1e1c3867e95f31084cf14af595ea035406b8c7095eb2df45a04af38e3a2882577c6b10d5a1a8c61b4ae98d46306255ac4751b5107be0f78ab4913b176444e42798fee09e21cbc427072d0f5620583d4929f125c4a744c980121322046c4ab01192b863828ff894431c0c510461d8e361872310c8ab0c41167e2e8859e8a9f19bc2a74a0588762812565c68d315d0676235819c8b53126c2d441dd88e607721eec7fd01fd018e03183dc950b11d478c461d8e02187252cc4932e49292620a8a48806b12442498cea803f2a1401a801f0baa391201aca851596296400f8d1d18823774249871d0bb24a0c8dc8957136a2a9c4d886a51c9a64445708a2f1c0200d46d44ae5884e046413d4ae3823256da569c4750fd52b2e5428acb003e2b2452c87fd0bb21c74c61987f15a61faa570c47719752b2e5428a590e3a31045698acb10fa4cd41b493dd260e046c38c988b0fd52b2e5658ad389223772565d8c519761c7423b87eb8d621faa564c5d916692ade2488aad8e0a11dc1534a858ba2007a284c40d0a1129ee2e885d51c49296600f85d11c69264619a85bd0665236e3828703190d00d6077967a803f296400f871f006a077c39f89b523723074b1d872d15c6372a01aca5911b6296400f81192279007e01a8cf314b200d45fa8491003e26446714a6d914e20744514a61938225844d84a5d881e12da52cca591bad23b638f989d0e7e26d48dc8c33250a384a001c8ed00052966c4e80350e3a1cfc4da91b9250634520bec49902f928de198904a91ab1c0c3808c3c81d356b4a318d84806b00d446a80e8932311d45154035803e03a401a8c1d0e061c7451089b51382486c4b089911b02372c23a96e8806b007c0748a370e061c7401a8a2108ea26d44e0921b12c226448d08d94946f1c0c38e8a21138225844d88c10806b1244381871d006a2882515c6b1084e652a4d8c4912cc100d601a89c08a1311dcbf840e99c6a28acc4e8c33003e375c38e8d9f0d621cec4da89bb243623844c88e13082a28b45dd887d01d226c42844a2d81ae5eaa074c87d087e03a2515cc33145a1ff438e8a2b194a2edcabb8d98945b38d4619836914571ac438e989d0e76284e4db88fd195a56b46cf49918e5e5d5cbdf880b1321282e5488d9a803f0da400f4a0384d609824e9c47513d526c639786050fca568408f814d0d511f9638a872f0fca03acad4487d8e5e182c43e80eb01c222d4135825e90fb1cbc305819910de09ac45a887c932304242cf4199890e0664122492589da013246dc70311ab1564620489d8ba22eda43ed1c108ce2964ad4484fa0be5e8c833459b8e5a5d5c43c859a8a93076c43c85488fff45048c747fd86ce007a3a9c49b141519264998a128c43203c0054611947e3cba2cfc71d2979002e24f800a8b370d2c1fd456d90aa34822add4352eb2154e0e786208a17621453d44418dd64ca21e7c72d2ead02b630283cb076e02b21e5c03f007619021dbc06500d253221d1c70501bd0e1e15b868085934c94a4a83fa85875e7416482c32ee90b2681d82bb209d014601f992a808f011c02882c30592433a1bfc5530ea63c041629102865740dc19582c905764412195d135057e43f2028c05121dd079e0f38eb11d8207f47644309b3d65e0a17fc70318810bc638f99e50cf509e601082790191077e3818ddc83bb11ec65640e990be2b64834406b892601aa05cc57b02325872035d5dd0cf5007e00f8bbb00d6007c05c835301d102e605c81dd06a61cbc402806b090a166c9ee84ab00160a2cbc6875c83bb01ac00f88d500b603a20bec1190cc903a609780f91f4901ae1a9806a80eb1cbc0e4856080d7007c5dd80b902fa01ac43e801f0bb20bfa035c01f177601d4c5e817d017219a400f81df00d61b0417886c1100a4f74074856d070d01ae0be80b90cd2007c03a8e270bb21d044da91b903ba01ac68a41df80ea62f40be80b90cd2007c0ef86c100d60bc62ad82f083bf007c2ec87330bf20b0405c807500d505f600f80b900ea05f4c848b310e3a1ac439e89b523720e7c5ae806b80d61ff20bec1df061220f40be4309817201d400f85d90ffa0bfe41e82c083bf007c5dd85d901721ccc00f988903be0bfc36a85e700d60b0217fc01f017201ac178c12f01f23e620efc01f311201d405c85d90e8226d44db91b911fa25ec178867b0ffa077a178cdd1190a18446e742c1825e03e47cb41df9a1e31545f58a2b1a1903e6088811319cd016e3969550803f0d4c0ef801f00ea016cc8480f883bf0b0400f868b00ea016cc8480b90e5a01ac38e873d138225840ef8a3714d90b0600f868b0c91077e5668b5081f31a2c1e580f591764cea00fc0b903be) (ReplayFast.packedGroup 6 0x3474c938e3487e71ac41f94b33b18a031c00e8e510d321cec4db8b6316da11fcc628b3711560dc4c0a98491696321c63481130bb22cca59bc8fd06e20d9c59b4b6db18a00740638e510e7626dc47e8cbb28c638025b1c01d018e3944c628d1d06ba07dc6ee4b57892e21b41744b379b52557c5e342018a32170c1004b27a376274a55acd972b5a328a42dc3f128c120560d981b11a050a5622a885b02360a54354824308be03ac19c82d729b10c4613983108e771c6cc6b40c7818e17442ac44498d321c6c1f9c73d13822584b1b41e5891203bc0f243d18e623d6443384c71122620c9ee93350fa21e1409281ad07e60fbc16b8203208e0f44ccb423b891e1124cb74187890a59aa074c491154d031e074823b018e1ac42ef8741137623840c38dd70bbe1d044dd88e11b3e20545ab4187945a367a063c1870c1a03a40c3873104762ad42558231003a031c455981524f2204c407933b10161cec23f89530c4f0d2418296912769031e074818704762ad400e8b3710161a6439882310bbe1ccc4559815101e4cec15a873b08fe10ac2d4837d2fd229441829185018e189c367473b8e061a642ef871b0e7626dc47e89b524362c9cc158c8c966f061c398927896171cc42559702956b04d41444a83888e5a4a509c5fd1ba108ee1b380e906a61c0c09a83dd0d32177c38d873b137623846eb823b12ef0d8c6af444785fa017cb4843b9836621b44bb418781d2061c381813505121a642ef871b0e7626d48dc98251a290a2600e80fe8477020cb3b418786ce0d7409a801d01fe1c0c34c85df0e361cec4dd88e1136a46e4c128cf3145a338a0a6c4472c4103a60c3801d01d208ec1dc8e3f0d320a24243873109561ccc5dd93dd2f1a52b42e8811b05b609140a686cf211d0a263818288877308ec5dd801d077238fa144c71b0d32284c39e423b830e0a2411d43bb969a56b45c442898c1a0eec1444a698692062a1ddc69906e228bc55a4365836606c46844289803a29a2074c01d01d20a241b283bb1c7d06260b5819b031208040d6856087771c0c38d86990e7a26d44cc921b17764cd40d693dd0212167c405967d10ce47749ee811b0e6212acbc68e3b02961aa21b2c36501d20a245dd83b98e060d7c5b1436581d20a2400e8e3e8513183411dc01d06e22f343818b6703ee08b61ae8b9a81d3061c381801d01d22f3438d86990e7a26dc47e8b0b166d03a60c3801d06e21c0c71f871b0d321cf44db88fd01d232b20f2d33527ba42ac1168244830f061c1b283670e0600741b480ff17521a64ca98b5d046212ac39893352f1a5a440f2969283175f74b3e417d8ba205f20c3c35306ca00741b3818b04762eec381818716c508ee3818bcd1ba603bc0c3967b1a2230bc5ad418b86ce0d9400e8e3f17761c0c34c871b0e7a26dc4c789b506fa12145b68a8305120eec1dc818b10a205ac11d90e9194d0a26141828895071c0c34c871b0e7a26dc4da842d0512062c656823b931e23f411d8e3a83171214b3582fd094a0df4118973103160f0442b885925560ad4409967c8317067c0c582d7116a4ed2144c4852cd60bf4252837d04625cc41458289056a0b5cb3e8a8327690d961a9836496930b5c99a4365803a0d945a48e3f17761a64399987715b21b3c4b64b6d8e062d8e68a81f71bad2d6e08c989096930dc4381860d003a29a459acb6703ee2e6a534c37117990d96381801d14d21c6c34c873d136e23f41b28367168e518c5cf458bab3e2d421b2c365166908ee11385fd2f3e08ec0b9858a966b1c0c38d86990e7a26dc47e8df32b3e32b2534cbcd06ca32a46f786b10ba229a2596c7c312a52c3618084a08fef2504734418781de1224bc5824508aa061c3fb966a8c372e0cad68b468b17186c227858a956b2c345c548cb836621b432e45558d3260a20fbc499333900762aa801d188105de0bb93b4803b155400e87fd11962ad45968971318607da00ec01d150215544658b2d003a2d242138353156a2cd25a4c48f0926341259ac4b312ae46e470d963b1a392cce0418a7691972c742aa8e3483ef232c5d641ef88ee1c1438f849303ee1cf415381ef27d12cc623a847718f12cbe249847512092b266058b352aee2f6a2aac555165e2b2459787fd0aaa007459988b90e3a2cc22aac5d10aa923b620698468aab23b400e8a810ab222e45a48bbb01ae1ac42aa8b5786b2357a5a4c8b915021ff46cf4b39882a11e41bb8175303d2cde59f946316fd2cceac888ec965f23b43978a65003923b64768bf5003a1c7c47688b910ca2cbc3fe8ac916631c0c39f8c3313822584570cc1108ea65bc6154ad388ea66a2476c8ed15a62c742ef85591a292b4e4768b2f16cd23b6381871f15a6177c39f89b523722c7400e88652e8623b2569cb2f003a22e43fe870310ca679c38f8ba909262b4a250c4a1257d2b4e5c08ad3175107f659e80db16a9048608e8121004107de23b81fd15c256cc47d81f72dc507f68d2847715c207f4ad94b2f86be0072596c86500392c6e58d841d25ed2c9ea3195ad1b192c7e38f964c963b007445cc72d11712c6624a829b30d92c5e3568738960706bc20a89ac96031c7439d4ac98bbe2a9255ccc1115222cea208c1af1765007e20883da803b00740ef8b0316021ff400e8d7d172a305c00f891f1b8a1ac4abc9953190e1834675401d9572)) (q (ReplayFast.packedGroup 6 0x4baca3d948d0c8e1b2c10e406d86be0dbc1b4806d0ca70a3ca03809d800e0014b00406d8c820d7c1b78369088a35e403680a5029e0864329880b10524ec4943809d21bd194e1e790df274e382413986531b4501b61b4836f06be1904033815b088a10040fd80b71af209bcaf195e100da001c06182b307be1d8c245955909fd027604e88352d8632de13982c28b7b0cc42de48359b1636f4cee8cfe8c830dbc21e42df800e579a04ecd3519a667746a0406786d2019a04ac09d012a00820fdcd1b05be38ca033c36f00ce56e440f835f106607ec32081eb088907ee0fd937f1141190630f836f00ce20cc41a881f2a2235e421e84a5250e229437986eb196e029404d814f0426086486f9221048e190460682731c1132de1b78d79105e5444137406786d256e41b7835f105e20d403342c399c204646bf40679af2544416182b300da019c0ad4cb5b06a4542658c161257932a6a97968d02b5328e8c183f4985f052c9ee4bd983d630ba16fc24f1bfe2f646ed425f843e086c05286ca82d30b5437686eb04c2097c232811f116a0b7c0b44c959436559a649c4e5283d32161b7844298fb086c05197f698e34bacc3545bd8b7a3502623c383030a5362353c6a71c5516f62de994690830c8c4204c3d814a1b1c1124c398d3652a261bc1d106450e6642a8179301648041cc4c2f8d3e27ea611c48f120916d697595110b6921062d885b309e6160c010423991fa64d411c86dd10813086a8792ec82ff106c0bf4a1f884e287a5ecc47332762f6260fc21b0ce2089260cc11b01462fac10d4c0d98fa362c6d88bd11b592c9e593928290df08c49ee84ab2676041cb438b2c84f310bc5f740ef81de22d443781c504f1302e0c6824697ff231c10d4bf988f660825fbc09300412fbe1be94708d2321b4bde8691133253b23e3c4a524da51043e388a697d7060c0c98020929f103c4a74bd9ab6612cc2488cf097a317f4348868682ff10946a54003800605fa5dec8af24f65bdc41586710eb52ea6089811117c9022e538808a91772a2445d94d2966f109425849a18e42555a383c7070af6173c4d04a038e5e280a30fc61f06ce2cda5cec72517392cde30f8c4b166e31025c7c8af1ebd2cdea8b8371115e2cda30fcc4b14e2187c6204b839fea255c468c4911705187e6198c4b0c3e2e3c1b18bbd17522f945fb8b2b01165cec5e988d112b12ea61b18ba9177b30742498b3b1806043c4548729084a4a0c48691b9126e255c257844b09c20cdc615880b15452ea659d8bf5011615145ef4ba59f7e4a0a5cec80b24892e3e1b4861e9707102c2574b29856a4c1230fcc4b14e2187a3e2c5030f89187e6258b83188230cc60e8b8f01162e742f28b290c3e2f425cecb3b17be56b48d58a2c972715ec08985d30e4224ea045c8a9020e4cec25582310e521c44326915f0be25c4499a93dd048e19c422d808a971f304424888a9171e2f7c5c9964f01fe103c9438c2a97272cec5fa8bdf307e24625c7c49117ea55342e68b3b01ae043cc094b8398962e0c6198c11183a310424888a929f2041c9ee8bdf10160424b6995ac9707312c62094f9182230745fa877317bd2a1606d97192b59243e9418119121e2a125bcc49108060ddc7b389d28ee766e4ad641bb8ee606ea5bbc69130392db615a88a696931c2cc7e4b378bca5c7259ac00123e6428c44190ac9647647cc588f02955f40dc78f82cb230d231642f90b48bcb179406b80d517a1179659180db165111260f18aae868712241a1401f881a603400f43d1a9722c62144c86d03661a6438d91a107e6255c36c88c484770a24063801d0e661fdc46c869907a2386c5e38e350bb21d044da89c11282258411d43d1803a1fdc1e884490e6208c423f849f1156605493c881326762c2c4a944498e6600743fb88d90512031c70d84490d322cd434c85e48fef0f4414480c7003a1fdc1b88e511c362cdc255873103ca4cd49ee877b2f1a5a44855922f14d329a41824b3783661a6459b8b358db22d5cc5047f78512031c00e83710fee2cd4c62873b138225844da8941047638d259ac0c70512386a3fbce17196e38c43588415091e1c7455645e5b2a634721e8c0c707a2179400e80ff051238d47008e1b06ee1fda2f2cb6d166a1cc42f28b768fef123c47287f712ad2cce5ab86d932a50f46144801d07a22db499a969127ba1cc42558289003a2ddc38a8e1f08b6062e0c58586889306cc0d88d0487a300740638e511a3a2ccc1b88e3485130a245a483d116f252b4c45801d0332112407f4b7d936236a25a4cb49018e38d20ccd33508aa4f740e88339033222d25bccb49018e2de471a8971178d2de614483d1052a2dda5a4c2890e620f4411793dd090617945bb837d085616a40618b492ed206625bbc01d0e661b3c06386b110be428c72688551c01141e3b185068513031c68e80c7166a007414483d11ca252b4c45999d092638d25b1c4a5114e4b441ff4b35818e00741448e51166e6284c4e8b339eae3802144c0c706e21c741448d1d166606c4c61854b8bb2152a599c73b136a46e468e835d304a2cd23b0c761192a05d465a476182e205cc6fe450790260ea21e8c0c719762d8cc62801d018e2ccc728873b137222f428c86990e3638d42138aad09220f446ee45058a0a141c3b04b63b18a00740638b331ca22cde39d89b52372) (q (ReplayFast.packedGroup 6 0x17bc191836f29ae4d141d184e90b6213cc60686cb1db631ba60cc36933aa12443fb84910e3a306465bc6970fc930666d999cb1ca11fde99a93dd02360b5404d81bf0e6212acbc6816933aa0da42f7832306de535c9a283a309d216c413784f30e3a61f441a4289983232dc144836927ba046c39884ab2f1a1fdc5ef894d83320b6c39884ab2f1a4cd4855928f27ba121ca5690d307c25c02144cc1903e22f7c60c8cb703e233041b4871d09221ac421398b718fe28ac3f584b305f21bfc36e86d90dbe62f44ab8289129a24c44cc8ca106ea32f4433987b0b7616e49764cbd8bde1cc499d967d16c620740e881d7108132de248887d003a17bc1b498b7003a21f45ef8c718e3a21f451587eb0baa62f4c8386b904a9306660c84770e0a124438e87eb24fe30d634b8c48983300742f7801d08ee1c14248871d0fd61f9434586a304aa3112606c6970d4632f222ac4a306fa562421781c72ef2115460c4bff8ba21ce2274c5e9023e22d419184e894ff174461a48c983a24f523f3c4ab2f7e0f3c464887903b629fc21687e68f234f7499a811b03a609ac04a93452b39095639882312d2e160c2c0860505620e043c882a51f0e067c12a4b0188ea5f52205c2f90922102c14d89d312ae257c498899513221ce20b4d1d52a4203ac0708168874717bc1b797ea85070e8c6df83a317360e8c255873116022ffc1ee8697090a323423b9639136e270447e8961234a5ceccb7816b1a86372c141842d27d52ffe255873112962c06b8a88c292973234abc8d80918725c460e43a387462e9c1d188c31382258425b8a83081e5c1c6f548c38746252c5418b010e02230c7014b01950664fccea80fe950725c4612494b895a252c1ee9309146a257c4ca8f630e0a326a4a5c71b09221a5c3f28c9a8d5f1a5c07f43a387461abc4a597470ffa03fc38d8b3b0476598c537ca7907e5252eba3894a94d335c4967494bb0fe124459d871d0fd652b453c46af8746252a2d5c6050d7607242d586af261d252ec84849116a21c744a58b8b07ba1a5c556842514770d8c5bd494b88ee1244c39927f153a2f1c34b86ad0d4605ac07f8bc12f9a2f2a1d1c94b2e8e0e8c1ee871b09221a5c3f285d9328610944c9c36318dd0e8e4a58491316e12d44af89950bb23d8ca5a8741318a62f407f827d0745252e4a5899307ba25c42ec9943084a0d8c60149938e6628ec46c871b092252b44b88c11188a17644c94a3b803a52b451d499388ea264a51dd2f33325264e38092809297124411889930ffa252a4c9d8b70e6612d44af8995132623644f7c5d92969264e118801d0e5e12ac9ee9693018a5a5cc5e8f6293031ccc42286d3214d252e255873115064cd2491ca3b191922de3eb898133750e769fb839d2a4120d6c5b98bd24fd1fbe23a8c108fcb1c1481847d78bb22c021f0c23107c229a423746cda376649a0fdc2310956041c99d93dd03f64cd233ac87710e6194e12d83a88c731264a6745bda39a252cc1d45b5aab206445ff43118e2619d2161c09b0426264a0b1d2fb0b6900c61b8803082970b147d3406d8c721f92018ce0906de35e4018814b00da39020a5c5ef06de0da499a801315be535c9a2923d18e2058a036c41706d24c1c1af80310bde0dbc1618c711b6a379413989d312b2256c49588bd2faa032ca74814b105201b449184a5079e229c72d886710ee531c1d48e5882970b0c1b48db504e6105c0a58310875316c493884f10fad01b641c835f006217bc1b78369087a0ea476b952f00d90ea6414883906be17bc1b78369029e5a342de4311806217bc1b7836918e210f486d42c3882e0da4983835f00621fbc40f883310021fec1d48dc9096225644958db5062237920a5cd2706be37942528119006217bc1b48db504e60dbc63889ef0bde40dc1b7883f114a53a4220814b0f6e3ec47d5415782ae3b8487682c521990a3e22f93ce82bb002400281e8806300c4009815c82a305449ee41fb86925f920aec031268a2b7c528835f06de0dc41b48c2f266a05746bc83f1247a1cc4255823111f23b5c148828f291a1d94003830508de122c9a685130ae2392cc9b8ef50ce25ffc8e486cc82bb00c499a8adf06de0dc40ae415782ae0afc1658ef082af445415e8f2c80630dc4018815302ae052c1b4836f06be4bec0fd8d791c12107c036883923f20b0c7e3406d9dae3ea4a1a8cb700d907ee1b7843d06d235e401892fb02a607ec41c882523860fb453741fb86de11141b4835f1af2100401892fb02a6055c09a826f286a6384329990f03f6173c7254653826a60d442f88b6879b3c6cc5d852b1e1d019e02484fa8063019c1b4836f00620f3441d8839291235e4704841f21b604ac1398da6879b00c41af836f06d20f340ac865305220a3c3b1800505665dec6bc4653a60235e21e6c35f06de0da4329803106be0dbc1b483cd029e35e441a88292762011a41ace09083e16f4b4683cf21be09cc6da45bd9f6a0b0c13990d70b7a43121e6c03106be0dbc1b48d791dae50d40ad87e71c12107c6da827321ae40dc2dc90d080db4f6481b403186de0da432084a5006220ec41c9489104a4a1c45292770dd60fb443b8797088a35e47048a6f029e084c10c83cd21be091c3228273181900c632084a506de0da403685f5107a20ac0ac9287114a49dc37986eb07de0fb42228d790062) (ReplayFast.packedGroup 6 0xaac2f380ff089a1c4c27286052d7255b41588857090b096c31843e187c2230c5cd43c9879208ec5f28b2b180a2b4c60b444d8d622ba21f0c5d917210cae07c8b908557192c5ee428397e26224cb88a8a81870a0c06182ab06e2375a155c0c305060cac1558db706ce0a0c061832b055636dcb298dbb171a35ec1f08c81088f1c14ac588fd136e1a5c3eb43e18506030c19582ab0c1a36da155c2ab1bad0f2660980c71b9d0cae195837107910cae06183c91b7e307411d847f0e6249e440988ab267612ac118832b12a60d9c3989279101e22ac30684470c4d0cae30687fd06550f2606182831bad0cae4a58b9a85a70dc442d40c58ede601a061c0c306e21132061c54f018a030c5d340c581860a0c24283e106da030c1e4848505060f84b8393dd2ca603fc38d81090e6249e440588ab018a31cc2d286970bb20b4a157c83d10720caa062c2af20b212740619711018a3d7c14d80d31b050f261e4854f86ce113606182831be50f260618ba7018612141e4844c87c336145488c908793121439882830186153c1f092791016247c1e48569aaf236321e4c6b10791153e6c295791921121606182830c1a37ca226cc0715222f521f0c3e1180e55e45ea43e18e66236438d869906910f26639893b191d0d2664d957d1b1903b62ec8568818b2dac6318a911a51030e14180c501860dc40764319898e4f84b3e40ed86d212ac22a89ed266a4f7408d82d50e625e3404d958106de03b4ba283490632357a1a4d8ab18e217d4226432fa7ba1cc425596870692469cb3e431993da12ac1188adf268a5f7476d9687219103b699a93dd02360b541b7809b095656046af8c2f02a22b7ca6b9345098e23e42b885b114f6134c71640c381da0d9c14180c533aa03fc07684850e6212acb8a80c306321a5c1b18cad17761c1438d873d136a17640898d5f162e55c404380cb01aa0cbc70689791c150cbe436832e85af140ccdd8d5510161b9416b4319890a030c39884ab2e2a675407f8a5f177662ac38d873d136a044c709886d065e25da16bc7b92cf903b606280ed055712acbdb40c384620df421781c7158a431cb1493b501865dfc155812c81db0a0c062873109565c5465e40c5850603141b4837118664f7408d93350e6212ac11880ed04760f2423f836b07c20df421585a905ae5f6c89887c7060a054418c8765185e49c490b43e1a7ba046c25587312f1a4cd485583e1078e4a3cb8543c981da153c11d84ab0e625e3499a85ef079230dc1d443c9879208ec38986b109561cc499a87332156387c1e3825510a232b460c89b9117a38fc5248e128a9f03b43a483c9a7ba046c25587312f1a2532076c3710fce27b4076801c85a7255449c40ed89561cc4bc6933503a60c8c9ee811b14061f9c43e80ed0bde2b7c43a88710ce2096c3c885b109ea51646589217190a0efa12ac6f912cd03b638985ef0e6212ac118969704aa160c2c086b90a9e0b4c004800501da067c2798841276e200442b83c907021eec40987ce85a709ac1694749995a38ecc99871d0e921a92169d3b527aa22d2062c0c505a5259e38989670c8d10de2ec81130b8d0316455873127ba12acb4980c5266a08c458585a92d222c74b4b89ed08fe5aa46b881072676131421b87c30a2619c44df90c9101e29449a282eb15de3b6c67385d9211d339ecb58b709277125449d4447820e203c23f823106fa10acc2485a9069243d41828a51276a0ea42234ce58e265a5c302885909e25b249a38646888f001c8eb42d385061cc42558231266a2c2cb4982d30ffa111a169d33504620b4cb4890c7090e32f2169c4ab0e625e3400e82d3197b2eec6568a911b3d24ee17c871d02261764976893b12721b6c4ca87d69907020c58b49bf937e4f72638c69731a92c660d683da865f250449884131dd60cbc2704955932a25548db8738962f176408998d90fad236e38094ad1c75167e38e85d5162d0a262f0957685070a0c1448dbe85070a2414184ad11b62c6442d871d266a06fc0d693dd02121cc4255978d33aa326c19c95593116381c34b8e010ba21ce44da921b1332167c405967d10ce53ec701485b8d1e216a58cc8db05060a24256823710b74cd49ee811b0e6212ac118836915be122c8d3885a91b70a2414188db0746326c578d53d078e0124a6b8ff691b70a2438e847709221c143f58c248dd313cc27886e88b4b323c58c8c6281df1694a47899d03021bbc07743a39c02031c612428985060a241d18c71197a05a422a88db190e320c247840f33aa4cd464481ad0e361a5c43685d10e7226d44e0894112c22bc265ec3a30fed31c61d187f733aa11543828c71159a372a638c95f132a64fc6f147f7847630721d1cc7108aa12ac39893dd266a27b4bc6811b037e0b541b487f70646026c1b7848f074634e2638c1f1191a31c465e8c43183226dc47e91a5183a05cc6f04cbd8bde31c423b870517ba30644db89c111fa258411f8acd0196372c1d4c675267659f4409881d0752215c94a4c718bde1f9c23b8c1d1b96123c63843a3a9ae4d141d1826e98331c14cde4bdd983a1a646f1428985120a0a530ca61296913a63588bdc85130a24cea81692e0e27b41b48c1909d26314c5b8cbb198232842e8871d0d2e103c39c8c0da4fa27aa555c5d1155513a699a93dd02360b5404d81bf0e6212acbc699d50e66)))) (q (q (ReplayFast.packedGroup 6 0x1a2c3138a8b162655e4274439187120f2400e8a390e5e129c8e0812504c2269c01180090b120cb41c488171eb221d443886710cfa096c84f90a1210220643c687b10702585c27a828d13b641cc81c921124b2511c13f851b07220ae4059478d8f1a1e3c83992632071189e3028ee48c17129c305956905a25fcc132442b85b609121e4c62708560f2241acba929011fde3828bde879300cc1e48627093e22ac1b6976b0186192c0f182ab17ea30acb3281b9237240a44da829b158264fa39bd665037246e44da94b5327e1b6439b8b568ea752d439dc5d91675130e23f8752879300cc31382ab018610ac26181f70e0a1ceca5683c919411cee0fb870107923872261c4c3085710ac24d97b28987192c0f18d090366105481284c3202d189e06182ab0066189c39d87f717ea1a5c5238705295a2f7a3fbcbf50c96310c6228701148d1cee619862780660aac061883509221cec0fb96312372255c4d8965d15821fdca5683630c4d1fde1b187f68e7720d442d94ad0b7e1cec4e089612cba215c1b18cd490b720d411d844d0e7626dc4e088fd12c2215c8da8d212f42317a42bd88d106b34540fb88db15511fbe38d87010d1a1fbc93f47f7893258c48dc89b512ae07dc5658e37136236ba079c0f312f1092e11d8c488067092c019837101fd1f5e5a895ad130e2f2a03bd57b2b5900ce01997cb049500ce019824b06e201dc12544118baa2f0203bc0c3055600743fe8733093e22ac48f872d06da49e4451812f1446202c31080770fae2a2c53c84108faf1c7cb8f890d117e1f3c36d84368f9f1c7cc74971e88231264c9493e908222cea019c24b2f9600ca1f0c09b17ed067e5b383e119c500ce12583710556030c09787fd003a1ccc24f88ab123e1cb445189c5101618841b68a2300ee2fc40cf8be1164a044c0198be8833f11343e78b551906331203bc47f0c0a1c4c42c84f105625ae490f866d138e02cc0cf80772ba6339426247cf96ce24ec68443e1aaf2317a125c3e10556030c125867f1a491e46248870308ea239c72b424b87c2092c72845a9847630fa1f0c3e1055616a433fc70302f916a61f0867f049616a43c84387a4460e1a3c8c2ab2d3e255c5be47838d461ab4721467f849662741f08e3502fa0aaa30bc5df0b450f8606182ab0496185c68e98a109220f8462f847715550f8668e801d2c66625c33f88112c7e1b041f099391a2d19fe3fe8b6707c2615a30bc0c31a29092e30b824b055619fc07f87830f221e0c47785ef093204642ff95b71b66634c4028c928f2323bc24c8e570d462b8a3c1c4990e6667649fb89fb15c61b563808e568cff185c71f463185f25432178c5e105e1189e60881ef18fd185e155824b0c2e189c33486310b521b5433f878304fa0464941913d237217544ab89b11b491e0e94191b912ae26c43bac6a31b5d1d263518b888dab08a436e87051942243c63f467fb16e4be2318d3f70c4f16a431394ad0c62291c94191b912ae26c458881ef182118c638f870515ca2f7a313c627148e17fc58946278e3e1c045728c448c2f092c1558617295a2aa4313827d15b62aa45ad462796b61ac461946178e3e4a0c8dc89b5090b289c71d424b8556030c692824b1a2a121413e96330b5216fc24898b70e3a4a042e0c5d51a2d16fe3828c5e890b1c4c3028d15295a16fc3458afb0562179cb5c84e510ae55b424245bf8922317c38e87e48497092c68a85bf312e0da438e8491106916fe3fe988d312e16922d4c36907b9092e9fb824a8b4b257c4ca899716cd092e38b84871a2a092c1b48bf1089a66f41f0c9c112c26232125c7fd07c2092c4ae80cb11c22a5c5b3454f8e0a1c0462c444d8e0234821fccab51c490f862489661096e109c5f142ab800636fa02cc37d090e063ca9088c718f9000e15580c300b2000a08acbeb04490166679837108722e6c45583672956360408885d91245000e15580c300061a2c6798dd70d2e1ab43518de31bb2378413e8ddd092619a46e5840f005a3234475964f17360da46c0402d8e5a181413e941d045e204438a967b2a921ff41bd86fd09da2482001c0c307c233cc6eb8de30556000c37f870523aa3232001c493158e1c7c11482ab03d61cf4ab293e9136a26dc0d68059036a06e48dc899911fa372c1be842f094a0fe4ba18115173611342fe8de12c6632348d298fd005a000a226c8670cb216ec2e085bf0a0623a46ec85f51d36226474a43e18556030c679871f1bae124c1f08c8d155a103c3348dca87c3124c38f941d031e0f84b1995212c7e0cac07080eb0672360450d809308ea086c20082a687c3124cab98b9a855736fc06182ab06e230746798b9b07c2372c5cd871f0e66247c46c81b10a950f8635884972ae50f260d886b116650cae3808de08557030c15587f71bae30741e4832b19e50f26cec8cf30e3e378438083f2865707bc64642ab8fee030c1e487fd060e16248da8805089a183c155898109ca5bbc83e83210ee90aae1e483dd055620f41f0812f0e823e5c4e0832b12c212dc2138c1c889b0f241ee82ab0e361ff439986cf317a1cf44da812f23723e641958cf3324e2ea459543c9879211342a794ad07c21d044e089611bae62dc25a84930ab22f922a7c3c9089a0dcc39983e10572288436a851b0bce1f7484d9091106620a484990950f06185a226c68b0cfe) (q (ReplayFast.packedGroup 6 0x1e74b9f973503f20abc44e85d10f06109477d41f98e6617e43748d690d5a186a0abc00d2d1e02040928beb076a013439884a730ca055c96b809f2d46155490b82e5077d055e07f800d2d1e02040928beb02120ed40268731094e619403c81572d460d2ca3e83bf108e485c136973d020e0b441c794d714a200e401f93bb03f2052415741f99ad21ba434a861a82af5c1c04041498bb228ba08acc6f1a6e55e45bd404d841e4cd2006c731094e08c40408285073a00342439521049267540c783b506164cd48d382252d46131cc7580430876485c91e98ad0782254c1388a51097e09bc31a400da7ba020408a843b06ba0ed4142839d094e0494093934117d60134b9e82d1001a05241dd8605020624941e1414988021cc4b5184c701fa1eec9e49257130903f607f878d0ae61ccc56086e90b561a5418a98bb09e617e2006c3ad001901369a281150712020436a807506ba0ed44388875051a62f4093812517d610ec9a0810908020a141ce804d249203f476d850d3136389c9fe877481fb1ba42d58a510d5a62ea026c023076a21d443888172e6a1004196959d020601342778381242e11b43f0883314a21fb42ba85790a0203f40fc81571db61e2c0a487350bb217920a4d037155e298c18682811226276440687ab0f66441207ed8bd01fa227425b895f132a1c747b182a881fb2decc5e814901fa12dc4f88cac8293255c90d8148851b129c11883a707360a3484246d5a68a0d741da8081050a045426380ff317a10ec9a084010daa29442ba87ef0d2a62ec76d86e88fdf16ac3c6c6971db51b5608a84a704620cf486445ab96e2355c69793fd18cd0456040828527ba04940938114873b0df40e3842f2f364ed4112812517d50a1639884a701024f74ba28285090e0924cea91c9073a3b741da428581025c1c14243f987f232cc5e089191c890aa65b487d7178d0a161da8731094e0204ba293dd0daa0a14185952d108e21ec3dd82a8850b16ac03a82852a5a63fc92146d5876a02049ee8127024a2fac0848731094e5d14345834b0daa0efc423878d06325a8c43d921704da1eecb9e86330d8e041c76b82d1317220f437480cb09a655c45b8478da7ba0d2c1da8731094e5d1436086bb10ea19b498992171dae1e8c52886348dab4d141ae878d01024f740938319281a5adc3998731094e5d1434597350fde1b1c41e88330b626314cde89c112c21b5437484d31aa2319c5668d568fdf1b2c52885708f1b5034040835d076a1cc425397450d161b0403a86bb10e221d4336828d317a09b40ff846d0fbe041c41e94430c6a66f436ac6d51dea134c212889c8dab27044b089b711fa5cec1fc46358dd2134c6b443b58e623d621d2c3b50749186e53b8b1516e517965e387d70e9101d6a0e80748aab5cf416a8021012e56aa1f9c19304420b6c86a83be87775cf435d862700e90b6e36080a104410ac61dd8bc2855b1c0456585fd26f90a8630d8bb681fb34b46958acd18c10206040838906a60f22040c08104760a84040823b01fa0bfc38e873d136e23f4a5682ac85431a5c15042ad98823044ad68bde81fb020411d80fd0506179461982a109261fbc62242a1803a3122141c23b17e902061508081186a0a0c150868b07120f2430282b1102e1cb416e887110ea0e04236944285070a8404080fd07120f2408e82ad06be0a0a156c2a118860e2445c83c885430ab438f82a101021794a5687f70e7a27044b08389079230446198bdf08fa124c59b835918050ab604080fd17e90a86040811d07120f2407e871d0e7a26d48dc8bf50bca30cc8d181ad2aca042424989c112c22b841ac82a127ea5fcc16d8a9b05590a8608e98b70542300a08ec7011889020635883f30bca0e241e48555084e18d4a5693f502d602043c6811d10ca1b523c6c71f084e5b040d7808109261fac23a8d9510ca36ca31ac555084e0fcc24981ef0e3e0e241e498b72de20a9c4828ca110ca23ba2aac3f30bca0e241e48635295a4fd471b816b0e3e654c39e89b5136e26e44cc898f0a32384c71d88651c7e06c42aa91df110256ea31ac5e507e61c7c1c483c9195a367cabe835f17750fce07e8635295a113407e85e507e6345231ac5e501fa34542df83f38e3a0fca2f2c38906ba0f2208ec71f0e0238dc6d78b2f1c39038e180811d0b06038c06443a98bd24a221c8c71332ae65642d6860704b50d3e382870317b50d06a068635077d0c8ec0289b6862b647c59198b11fe25f12132c52922ed07662ec8bb2833b048c25397cf03b2074c132832309d10596bec83be81fb0e241e4973507221c6c3258389079203f411d835f06a620f40b2878d295a040c56485e51ea105962ec8aa481fb0e241e488c3107a20e4414883310321cc407e88c907520c541a7804500865a9207ec73311860e241e4835d0e6220cc414883906b20d7c1a983910c96110c0b293dd266a04941a090ab2eda03f4bbd96ef108a1b4c3748a2082cb129c24395692e360674c8282d10ac205941a648c387120f241c8864b0e661b3c62193dd024e20a451090a1063216e4840485b8bb22ed242bc37f283202d23c6c7330d9e27e2374c7330bb24e845b8460b8c0a08c438999b30b021ba21a5c34b1a0e5ad2154c2a9237913d6039831889d30c049c9439187220e243bd83c887230e241e480ff0ffa00743058a390722) (ReplayFast.packedGroup 6 0xe2400680330c96000c040849907360df4217839d07421abcb1c93e9136e27040d688fd12c2646c4d8816b177611fc28543a18fea59c21cec7050c960264c948b8a87371264382864b07361abc9f481b917650e6e38283938d2e64a21a5cd190696333a1c7cd2519aa0d2ec9f842532290d06650873719810c0e34b8e5085030a046d942d19c7e1cdc70942c7ab5a38d2146d93f1c7d0a0639b8d9484fb123c684427193822584b3041578876121c1be951902ae5e6cb378020801b0d7c1ac800c831f59947094059885e016208ac7011b5d026634b88f280eb55f462f402d8d4631ea006c28100ea52b403a8099005a0034146818f022a1a5c07f80812af2037c138827d318909c64838ca0831f02040cb868b0d5e474c554834a801b020403a8197013200b4006818f022a09c4157c70518fd09c64838d94831f1a2c0408aa90d2e03fc8e98340801b00346714075813200b403a800d010209c40c7989706ba38dc168427181320abc34b8270822b020408a8074855f0abcc5e8099005a0b1c168c90705a10b1ec55866901010abe04c802d001a0d74519409981320a06016835d1775026604c94ad001a00b41ae82af0e3e0a02157ccdb18aa1c74abe4099805a01d40408099058e063c1ae8e131abe104c157418f831e121c1be842f2fed0b1e01680990e3e0d741404115887211fc08a4281995a55f46cf4271917203fa04cc02d00ea01e400680990102063c68a93f732f2347406585df14d50266016800d013203fc45c8d14822b0df408a97f681330034226871b0e7a26dc47e8d2118be5904671402d860652b40068303013209c401684930e3e61fc03a8081313629e4cb984b512ae46e412b81090d5e50741c797f3145d00b63458081151a1a5c35680ff005a2d7a04cc303295a0a0413880810606063c24380750d2e03fca0e99710dfe1c04c45824d11e21ab404c8e46850309c418194ad001a625a138c27106060204b9982c725f21094140427181020c0c0c78487095a01d40068271080233241be97f6860701d404083030d160e4c14686af283a0e6c0cb8605073a189c13e80af0e5a293a1ced909316e28bccb9439b89261c7cc8498b716a21d24c4d87d7071e2f1c25a895712b246e447e825731fa042406584e8872762dcba7828c86f7255c19dd1b92e850c0e181990906760b1c2128b7a867700345a98425096e257c38e999e86072aec146423d960e443c66e4075810201d421784390802003411e868b0606063c8ea93f7295a087437f81ad312e0cec168889d2b290cee38f8a5908ea1dd2181c23d0d16020403a842f08721004146871f0606065c10e81ad06762eec55483410697241cabc8c9c8683241c6c7433bb16e2962181c28d047a020403a842f08721004c5e830305a2125c16d8bba860762f438f868b316e639c52c8959035a23f410e816b234a65c45a8428d801a067a11ec23d01020a340cb86bb043a1cb440b8f592142144c84085b914410a36146808100ea10bc21c8401055d0a3604080750872100400682711a2908f60408075087210bc200800d0d5e03fc38d823d051a52b4181833b15521cf44da91b92cca3b6219dc71b316e124c52c8aad03723282181c5bf0e7a27044b0973b19b663d45ae42db8bb2044433242d18d46383a157c2af0e3e1cf44da91b9058e2eec6078e12858f1c7c1c942a983722962146c0ff0d2e1c6c14682a9055f38dc55d8a7885531c6c146873d136a27048dc89612cca5cec709428d889a1cf44e089612e763452142c04529b90a0623a8d3684e3169425b423d958203fc38e873d136a27048dc8961096e353cb328cca8307060c3088f008307060cc0190da83070b1c51f90ee822b0df4bcd815717d501d6138808100ea08940c781930306088c254800d022a016c50d8839046a0c041d289e4822b07a40388115047a20e442b4271810201d411284a906fa5e6c3348beb01fe08d418083a513ca1a5c41c90a684db63bc3ef4157846a2c3203ac00d010201d410597cb04e2055c142826d0d8e07e4cc082812fde20e49e4961e84db02040068271050a057413688392832587cc7f83be850b54849fb991306f607a20abc00d0952020403a820b04e21c74be581ad102e1a2c1be8bef051a0a1436381f92a5612f4c83873d136a46e40ab93012ef648f47ac86f30dd61bdc32383b3249d0a1639986cb050a0452146c8172fde20e4417955113fa1bd41814285a6025deca06923d244a2acc93b4281847a12f45608d511aae103c2d542718e5a307c7ac426d822a08f6980977b00e207a49a18009284107e6319834082af33348d18d5680eb205c345800d01025f2c10d823d00ea20e441d954520da409484d80ff199206e40ec40758102063c0cb97cb0e6601d4365872d00b63d6441e930b02ae0ec41d0940d0c6a5decafe924e80eb62f4345871d0e7a26dc47e81570d8205ac40b96d92c0650343b196a31eb2652437586f5107a16b403a81032d0207e211ec081031e065cc5e816b001a0df4bcd92df0e3a2fac19d873d046a12844db89c108e223f44b0823d195a12dc97c8425189907e615091a516a1055e980811480eb1b049b48570801b1dec9ee835d076a0204006804d2d1e1cc4253986500f204240928beb02ae07243f3807505b621d404f8039007e00f4a4a83c32ece0fccbd898ff242e))) (q (ReplayFast.packedGroup 6 0x122c01184ab06660c0499a43378e26190c322860909e61582180c231038e07141f896a308de4b94180826713860b52199c003019e03fc56f99090e36008c34593dd0e72049409389b504ce0cbe4cc933505a7219c38981ad038e0b5432e96a309e617ec9728646855f1c4c37e85830621036606c86bb0c0a1cbc0e486810e260f0c037812d09ca179cb6740d98d76181439781c90d02129c94683c300de049406c41bd8a8e1cfa0ddd5770e0a2e8c5cf80db2aea2d220b6c5d5175504de36381bc81b3099cbe340cf86e2008c3bd80030f424cd419784ab0462122c23783f115bd02ee36e86df2ec1008e15780cf33aa036407f813702da5c1c0119335035a06ea011c2af019e675406c80ff026e05b499a81ad27ba0424b83830b00461c6cc458bcb161e36bc7268e1d0bb2035c2bd83770d2e21b42048739136a26dc90d8941133225ec44983d90cba166422986010c061fc43f980bb0a090abe0b6829d8006380a06cc16d33aa395c067933501b2030c0b68137035a5c1c0ddd88b077639320b6c0cf026e5c1ccea816d055e03fc99a81ad27ba042430681bb05390abe0b680c3019e04dc99a81bf09561cc4bc693dd33aa22d419c818d099265e423882af1bc638fc728841b181a283a157c0cf2e0e04dc0b684ab0e625e3499a81bf06724f7445a818d32f20abc346871b0e0206b408483a71b5238d470d840b06de35ba157c71b0e024cd40d693dd02120aba0ddc0c305a61a3438d87010bb20e9c0dd42d38e361c04157c3a71bb90a7638d8701074e2f1a0ddc7010e7227046d48e351c362584157416da66a06b4cea877b01fe0ed443395bb241226e45654137a66a06fc25587312f1a6754118868f0e2e25ccb7288f109ea1bf49de951b0416081c99d967d104e20842ba85ae81b32994ccc81230dd61bd40e281bf067204dc6058020819f0b4c1a483bd019e2f2c1ce96531ba2282c65340cf877a030c1a482d303d60f0406780d90d1231ea06cc0c3197e1c1420d93fc819f4f74084864b0186093cc848b89169a28345cb841b092226c417c992d153a255c06c80cf02da24c419b8333101659f41e78867175e39b414e81ba87830ef4061834905a603fc38d83c1018612044f743c1969a2e5c357841b156d0ef61a48daf05a60d241de8bcb078203fcb299579194d0f061698349077a2f2c38d84d1302a329a1dec34905a6000c1ce81c917960ef438295791b123d8c4e0896111ca5cec6c883c11a650ef61a48cbe873b0d2416980ff179632fc2238dae86930b4c1a4839d07e60ef421cd80b11fa26dc351846c87e70e74169870107e610e4c05849791fa26dc7b1446d8f5a1a1a21cc0030ad10fce23b83f3301623fc47e893f12b2106c259845117f10fce0018ba6873b0d24b29839d19590f0643c835a873b0b4c9ee8109073a030c1e087010b910f060618003167e2d0424889b112ae24c4976880b2cfa1ed4433841b0d46281a1cec2d30e020d249ee81c916a217240018c73073a11d438e8f63250227042478961191e12dc200859a86930b4c00183c107e603fc38d868d159626dc47e834887e70fcc06182d32e0e03fc56589b9117a0e6c65043f387e66054656439b90aa0e6a1f9c3c105a6000c07f871b0d1a2b2c4db88fd07e60d26c05834887e70b4c07f8acb13822584c20800319350f061698bcd159626dc47e800310862d421dec0032ca62e7c1d6d5791b090d6e21a955485a70d6ccea8e57075a1c141ad877b00060b4c1de43ad997e0d6e3bd80c333aa0eb4c0588fd136e2b2c1e0835b15e639421e0c77b0186602c47e89592e0e67544db8acb078238fa1d6d9d519821c043bd800305a60eb21e0c8e51b8e26c46c9431f88360c7a1dec0c31c9a4cd40d6970707771c6c70e8de10ba20ddc24a8697081221b439c894907b10eb638e9335035a4f740848cbb074f1a342e8857b0e7226d490d89990b8e5d24add43a58bb22d421cec5d916850e6e204983a86b70d6c00182d2855f100c4e9425f8ef6030a03ac197187901660ae993124620412019c9b7138223f44b089b131a1003603a8b6680070164157839b07120034061825f0b7e00cc001993f138225844d881b91a290e6e1c4800d0186338c12fc389001a00cc34b825e855f58cc040425f81020164b19839b04be0e240068003155217fc157425f8712003401986970712020402c947f001a000c1cd8371093255ccc84405987120034019871b0c96030c00180591a3e113439e89c112c206e4c468d1483735f2c0404059871200340198081074a1a5c1ce83a707120034001849904be00cc38d80810e7a4fa44e081b912c20eb402c8e13136236521d6cc7f136232b21d3c371073b0e2404083a5001a00cc1ce839a874b5cccc5e439d8c961aba1cdc389001a2d6c001436b93625764580425f87120034019864b0186000c1ce8d1f2c7227044b08ce3136234541c4800d0066192c061839d1a3e58e44db88fd0e0a338cc8d816b07360204399847f0872097c1d2837d09360ef41b5988531325c241fb43a58e660e24040800d0066192c1cd80c3073a347cb1c89b711fa1c14671991b02d6097c0ae88ab339d0e8637d97da873b0e2400680330d2e0e24006800309321c14571425f8872097a1cdc389001a00cc38d864b01860e6c68f839d2afa2d9a1cec389001a030c671439b8e0a) (q (ReplayFast.packedGroup 6 0xce01983008503042424982572372255c2498477096908265138d88837b070462341bb8086042400182090e3e124c12b91b912ae650464d40478e3e177c0de404380420a041468043113a1c7402387050e7e26dc47e82a12abe0a5c53e8d98808f040c5a38c7518aa329406b867280870a3414080430042011c475871f0e0a06ec1698a2f0e7d011e3828047047a125cc7e40478e3a66d4aba98dc8087010c5a898c532e1010e0108b3d189e011c23a80428377000c5bf8ba30ba206ea146c281051a32b418fcbbb2af2367a14bc00307590a361408297063e0a3419788eb09261c7c20d9941155a2564356869711fa2f041f480fe865f23ac21c8bca851b000c146431f85020c06010819e858f000cabc8cd8853b00845b3429785020a5c5a884930bb20444ab98f970bce037a14dc4930e3e0c7a14bd8b700420a0459e85bf0087176438e800318a63d8c94089c109222584628835900850a364758ba6850300b4140803302fb0a344db817d1b3d0a365798e3482fb23f4163402d850205f4019802d06be1c1414b86c7053a375c55e828c852f1c146eb80cf1c590a060198cac82fb00840198d1481db008468a403381da0d7c019828105360a5c382817c852f36041558493052d0a6e6ee847709265bcc941428180660d7c07682810e0605f4646428198f217fc643403386be03b4010828100660084001829b0922672c66c8a5515e50a6e16e8cd680670084076835f005a33ac66e80330042337467589b112ae24c417c8035008e1c7439f899106de333c14d8d051fd20d2a140cc4f18ae31440198af281db00b400185ef06be0ccc24980ed014a1394363829d065e56342bb856f097e0e4403987d90f2e217442486072f8e05ac06c8341234a47a414040ed86660c0419e80ed06921ab42ff8da486931ab46ec40ed892603b219ec003055617fc6c643018e3e000c64d830119190cce2f780210b7e0ccc05284e50d8e0a742bb87dd071d0cce01085bf06661c742e0873e866727044b0988d19e50cbe05284e50d8e0a74912856e861706b452c40ed8e3e03b2180c11915fd045e08b81b72ac50b764c195ac853b02942f48914846b08d415742678dba1b7c5bc40478e0a1c0c62b402d805a011c71d40cf893204642ea8664808f1a8c0168e3b005a033c38f8a5f0e7a26dc47e89b5237232b4c058046819f0084001826718a900b6067802d053a06a421c8dae853b00b416e829c85cf593c72642dd88720d7c2ff8de0853b00b414e86a309261c7c3f242a989261c7c809427188060aa2016c27109261c7c63d870105ba00b439e42dd800629546394271997e1c7c513827105a7124c52a42718006325c38f8a27092609c214cc4a905ba0d34433829907ad0a5e20d964e819f033c0108297325e10e4690429780420a5a067c0210a9e033a14bc0030d4633f2133ccf70872343a0d4c0031b19033e0d48209337a26dc06788fd161108260108c5e8353000c68040fd8e3a2ffa023d283008d03b620d8aac81b312941ff40cf936e270447e896130162bf44d88cd106b233b2023c35f0555010e57e8c4c804706a411992e88043036406780030042594cb8393dd0086030c4f68d7111564cecb0696a3108e0a5c01185d911564cd4023820925fd011e455934506da011c2e88b728047033c01093dd008635c4001970711564cecb2980232d460a5cb0688470e62030c07f80d909561ccc0768a51143903b636397450bf26552021d815004312ac39880cf0046008456883bd00430364067814933aa1cc47ac93dd024e008c09282670006010c07680fd024e0c640928267044a0b4cac6857509da1f7416a8021188e10f2169c83d2e6903f6b83830b2d4600fc972864481db1ccc06780d90bf203fc0218697211d010e06c80cf00464f740218a692ab203640678149019e036401186c700861aec07f804d27ba03b4001848b073903b634598c50e361ce44db88fd0e6617e43988231267659f4410936f08b60fe493984d28087033c01186bb01fe1c6c39884ab2e8a1b1c9ee804d0d1603641188003076a0494093886701da556438a91c9266a0c2c8d380432d4606b4022858725ca0b9c2a887bb0f9617ec17a8ed70cba3584560920a81db000c24583b527ba12ac118933507e20cf423740d981b24cd40df873109565e34011823101da0abc30388ab2c1903b606c933500461c4c2558731019e08c410580ed2dca5c4437e86250c0e188c9db960d10625cfa076d81501b3008c0678731095603f407680d927b903f6aac89732e2103b607685d901f9071e567933a81fb0ef4001848b09561cc40678023038e0ed42638301276a04940938267066e1e5c42392e30f4a668c1ac8137078257c4973822508024ddc07e41c78006033c07f871b00461a2c9ee8125024e0ed41338741065e26d20b6d4d73002050a076c4ab019e008c118800309160ccc2e68adf01da0d249da98391ae20eec973867481db000c011833315be1734245871309561cc40768301276a04940938267066e4b8ccd183e5206903b60018023019e0ccc56f80ff0d164f743638125024e099c99a80ed0e36071c169816d1346258447285d510b50f06b9f922a8693033c255823100060d22199c333077b2b7c001848b019e0e761ce933487775f744998eec873b12ac118834987e25d4a199cadf0006) (ReplayFast.packedGroup 6 0x843998d0110aa22ac8cc918d0d9620aca9141b782f600b4001885f256a03b20bec36d16f505760ae821a82f70dc401640fdaa7203b645590c080ef1c7c191873c808733040218cbe808b1c7c381807680870484650402d808a367c016822f01da010c38a817d02f61c7c0dd870301fa035c2ef873f136e25ec34b80ff0c0a558426b85970af266ca0bec1bb01fa05ec2ef80d7022255c20bdc021008a345207ec0ed008a2eea021c0451412011402198f701da008400181bb17762b6406b85df0e8234546f989b70c2e24ac49e8dd706b2357c20f8273072903b60228043005a000c076817b03224d3407580fd036e31c20bdc0ed008a2822076c02d008603b40c8934d01d605ec07ec0fd152505ee00180210086011401680ed1c6a06449a68d151be60b440de88c70672024c10e85b50d8e10d47168d5f25f6176c3e98273208a05f481b40ed808a010c010800331ee06ec42f8ad9214603b43608d150e3e1cf44db893d12f6263c71685db02f638ea076c733008a000c56c885f214606ec01086cb1a2a38ec0768e3e837701140218e34836f02940c8934d0d8e30f410e88c70c8105ee6f984790c1e136442a885f0c321b942cb8595061a5414709817b035320a41e7417ba2da4bac87c40ed845237cc2fa860f10aa217c076412190aa10242de40ed8e0617442bd8a0f1d3226844da409990aa6142022c1a9024205ec3818045024203b404c41a9808a048424980ed0086000c5c389d11b0d0266001997116fd011609080ed008600b46d481a90132011438184930e3e1dd40019307202502663818003260e1c7c0dd895f132a1cfc39e85db0d1602640db8da4837706840d441b7814a064461e821d08020c2a090c0ed053903f60c8956103764d3427680e1143503b600180fd024203b45698ba702f705ec0d040ed824203f438180ed005a00840018d0116ce035c2ef841b096e25644af897b132a1d0439f98970dc625d4ab0412181fa048438184750ba265ca090c02d01fa03b401080031a0211d420d81b703be06ec690885f312e215483490a3086a1b046848d1732de49f409041df8386073419c95591a42217cc4b885520d2084485141bb83221aec3028249269a087c10e845f01c2024c16141b799aa2bf40bdc95f132a2bca090c5db14cd03f602180210006347438f80fd1c022f1c20d811104f503f60768043005a011400180210086347423a988b1c020a6c726404583221aecab0934d008a03845498a1b0c5903b623a802d0042000c076819102421c0c07e80ff1a4a1c7c2498e070836296415381ad0d1618b4c6940fd824203f4381817a80af1c6c02b40fd8242008400180fd1a022d9c2ef8ad6831f124467940fd824200840018d0106be1a5c20d870319e6274c4af899501f904860218e5101da11d4021802d0042000c38d8121006a347470082711c36063c0dacbc7339237720c7c1bd032211d49a680cb118e0ce404985b5043a100421a868b054e077c560827306d5048602180211a3a0d7c24983032ae62f1a076c043000603b438f988b031e03fc72887911c0e04841af9922831f010cc4580ed02f711d434b92f8824311d415440ed80423494001802104ae348202bc6972025010e02b8d9f00ae00b400180ed0242058c126805700862eea090c02d01da015c02180ff04122eea076c057008600844da91b901da34540908bba82c71cb411786bb261a5584b4b84f325c6160c64a41218e3e5c7c6078dd710ca384a076c04301fe26d48dc80ed00ae00b45dd871b2e3e26ec49389992436063c0b184c10d5e0a045758e2d022206ec2a585031aaa06dc0da86e50afa15fcc3d886710d621a413b81211bae0d6c6af41638086015c01680ff000626d48dc8bbb0e3603b4b8f8717045226643998e3715b2217cc55811702221764b428df315d6375c71d82530c3a115c40b85fd055a26840da817b0af215f42bf88b31162276c4b281630d9638b48ca8503101a21acc3d41638b12146c2f38359288e058c81b40ed80ae03b2126ce371ec508262ec8f630e8238dc34a84c11c59048620f82ce80af00b414b8209049a048416984c100ad0b4e19d89b4853b0084671405780ae3692104c29700420a74180820905a60c064da91b92e86338a104c37b0e3e0684001820885a7337c3808f62852f048447b824d805a1c5c001829d03220a5c3969101261a5f3435d86052ac20934971845d14b6229a14bc29d0242010c016829701fe1a5c3a084c108210a760908043052e2a8438f8a790e790a5e249800313822584ca08ba684af095c565412180860a742ec802d0042010c14e8003052e340469084c10242345a14bc7011ec6095e4e08961096e106c680412188361ab4c8b4115891a23c2021c02d2c7a010c010989508c254f40c0964701e217bc0198109024238dc68a8dd709322824adb4043805a625423084712a7a0604b2380f12c7a010c38f849305a6045414b81092de6095a169c4930e3e6254230953d0302591c07885ef006604246188256852f00cc2e6928082fb20dc81d4043804200b4b1e989508c211c4a9e81812c8e03c42f7803302421134679871d0922625c93f4033a7262fdc0ad402d805a00cc0be8042805b00cc021802d063d0a3621c8e3a8503000c6f941bb8e3e06b40e7854b01fd010e6568033806606ec38f82810085))))) (q (q (q (ReplayFast.packedGroup 6 0x4440cf42d18e3a067cb26811916810b3e1b3800a858f096c2f385b2858762946cc42c1af5e240214fc1af2f1d09de08c8b9a809f08c4244978d133a013c324410b985630745ef810b182109a633d810f093230820afd1ad13b9043603281e0821712541bb847b044e562c06982f911f62404a518931125a1b9c44a889725da0cd4187810902160434134829f276a09dc0d6815e84bf0f4412f42af9866101c70942ad88322c9c9418b8b121246d447e858a85531a5445b429d88e6105c25742839c2624ec6cf425f880a25ba125c4732fe1026eac793128067026c0ac814f00650796925902700de09720efc179338252820e0c4c72675062e6cc8ded04e635620becc75192209cc63240f383824efa05fc18b017e03cc055811f1a0205f464d83711be65bc450f84710b6d05f6055870503de07dc0ef8df281e7097c05fc35f031602fc1b8811f15e21c5c34c871b01e6375c68a849903ee06c4210963130d21b6448591b902d648244da89170cb652d46cf85b933b903ce0c580bf023e2bc407885ef0e3611cc7ab8cf3036e124414d8d211456650436c89571332093468484a50cea175468b96ef07521bd453640bf831602fc81f8c5f1eae32b421081b7197e05f4455849f031606c434c811f0bde1c6c24c81f70c721b6448582e90a32482443382030cb6133c45180790a02140c37a990709ca15c440d8676817f0dc41af818b207e06dc65f81dd195a047c2558231071217bc6468491053628acca086dd0dbe17544ac990701e6122c63f976106ea0e8423783a9017e5bd20dbc71b0d4a1c0442a937b309d062e1b8818b052e0204612418b852e30cc14b818b06be30720c5c18b032b11cc14b8bf502320a020c5c11f15e21dec0ee8297183a30cc14b87f70535061640f94e8823f0dc4047c297008e30cc14b808f01020e8a047c473052e011c06f808f0926015c00e824a811f0dc414b8283011e0a5c00e811f0315023e0478047052e2fd2047c297008e0da41b7835f011e0794239815100262b7c9a28185003a011c38e8195098e1244940927f036e1a2c34a857514fd07966168c0918262f5c5fe82f904e607920cac047182e2f4c16e8c0483170a5c00e804718920a5c023871d032a310499a81ad27ba042414b83a71889047e38a9335052a4f7439884ab2d22047c70f86a928ce062a0dbc5d1036d023e04780c317cd0a6e24880568393072410e42818e3e124c140429786d2002a079d8bd01e66312144c4930e3e326c08c84730503106cc49427b88e653ba138d8c5195a32ec54a8c5e846b08d418842578e3a10da126c69f119508ee3898840845b1c8461c408ba9f2022a0f2c47d150903be07781e484231c9492241b7803a16a20d5c4950c61065646a861e830b011c1a7417b9586115207ec76d0a0d037e17f861e818f0aac6de40ab83d60202047c389079101de2c480c6808f07ac11d4045826a0b02013c523004d00b638a81aa80430ae447c400d8e36152a005c00b001a00b4010947f008a01dc0bd808f000631fc6718b8b008e3632047c00b008a36a203bc7050e0631e2022c08f008a1c14006800b000601dc05589b711fa3634067c6c709ca3f144ee816b0196037cb41879d078102ae3828f6280ef01dc0058da4811f05ec0058b8a80ef05ec0228705001a0084005807701fe338c38f8fe90d5a1cf44da91b91716303c6ca4077808a02ac4da8999243646e40bd800d005a51fc010800b19c61a5438d8b8b2ce2044428188ab12963554b0f86e50f710116005802d001a51fc63f400b801655e4016800d01fa002c0bd8077019e1b1c001804501fe181424f88ab1172247c39689c5070e18841b687d9099a023c5bd40458d2e01145e3407781fa002c23e870500060034067802d02f651fc09b880101be05ac03b8185032a1b1c34b80ff0c0a5ae4972885d14624b7439682ae81bf1b1cb4197c70c0e2172005c17b001a033c36380fd005a51fc0058103318a32ec5a8861701ae3234455805b0d5e3e02005c17b001a033c363802d28fe04dc2f388010ff622ac00583a5143a03fa067c17b01be033cabc8bc0819f03f438f80df05121c140bd802d019e08b206fc02d001a51fc659817b01fa00b4006947f16a2037c2f08741136a46e433d817d86ba323207ec02d02f60084006947f033d03b635d822480874bacad7951125f60d1a006c00d1b5e003401680030e02010c0bd86a310be03f442a80ec81fb00b41ae800316fe64a41554043801a00b4010800319b2215442f837116aa22ac1ae812f14e6335a006c02d004205ec0db800d11560d740979164801b00340108d20801b00b407e800d0d821a8c582400d82f600b4010800301fe003402184830d1a217c380817d04222b2cc9489b523725994455835d1dce372a108c85511560d740978a7319e505f6680992903bd010e016800d02f603fc00180210906217c5b38ba7256a04840be8bb3057209cc20f843330ce4362006c17b000600b4010821101fe1c6c346957d10be1c0464d800d008664a42198855191a0d6463788ab083e4542108c003174e10e45a841bb96b20b1c62940fd8e0200b40108003036e06ec42f86a301fa64a41ae8dd881fb03f467c41bb836e00b438080030d42178442f81bb05e2077c42a84de841320f484b41df86ba0aaa0ddc00310be06dc2f086a1005a) (q (ReplayFast.packedGroup 6 0x1b42a48bbb0ffa17641418113101655c453b967d0196021443a88711c5a096cb77404f8e5a00740f580430e3e013c6eb88652a860aba027c029003a011c0218499009e38dc571404f89321cb411780432d2e160cab99283177646e42f789b50e82175471697cd0d72139412183b7142d003600e84210d62011c0148717045e07ac02187331c7e1c6c0db8e3b001a1cc43fc8bbb009e17646eb94b5076a26d44dc88671332146445e81891122214412a86fd0bf61824303824d0cba196470981ad0a0621dc2b08e2d01ee0b1a027c043008e1fe45dd8e3f0e361ac42ec8113296a26d44dd921b133223840478e2d09ca179c0b6400d8086007471f8d15036202fc0218d15001a2eea014c02906be007406780430052013c0ee80571ef2037c65f8c8d09ae12440994057803a010c027805700d6029c0ee95910199033e021801d008e00a4027805700d6029c118872d03ba5a5c06785830c160d7c06fc0471ef232342488a2b0b9a2014a0f40cf814e08c400e8029009e015c035872d0086077402387130c0a1524b4b8581019a0ed4091819d07024ed400480050ce2569c2f7823a819b3de463f8c8d19421c7424882670fd5029e00e804f00ae01ac02181dd0712033438f81ef1846029c4328ca0819b3de462f40a783de0a24646406b9ef2330202bc0bf0051013e00e80431ef232b2014c01d03d6010c1c486b1009e03fc01493352b2205543388ade8053010c02783dd003a00a40ee81b9033e124c47583a51455013e00e8029207e0e942ac4029803a010c5dd8cad0bb22a3a00ec01d0052013c1a98c1c809f0074014804318661244ca0895912be23f44ca804f023e02fc8da8c490fee2f7c08582691f89013e248994112be26543a983dc8053015c2558731071200a48e4804f15bd00a614b87fd01fe00a40358705074a2b5a035c2970ffa03fc035802880af00a414b87fd01fe0d4c02b406b88366454c9f4057883611cc38d80570e0601ac0538ad5036a6282053c7011bc229e4ce4844c80d71c14c8485bf00d6323202bc47300ae0a6c2498cf28053010c14b87fd01fe0e245dd8697005a64fc4da89b7133223f40148dd7014e273c1da8cad10ce17641468a7d1c6a033c7168503045a61ec0d686e509b64ed2053c043052e1ff407f802d327e26dc4c789b524362eec68a80a7019a38d4114871b02220b6c006857b1126115c32a88e8819b5b4456a816b224638ea053c043052e1ff468a802901fe00b4c9f89b711fa2eec1c481dd195a08fc1468a7d019a38d40678e2d327e26dc47e8fc5008626d44cc921b0d2e2bac38d8111022e140ccdd8d55014e1b942be89df0cb221ac4064029808600b414b87fd01fe1a5c5dd83893252345439884ab01be472402780291c25037e0218697052e2eecc948d15327e26dc47e89b51332486c38d8389195a0a3453e8e35019e38b4047c11305ad00b6c4e8e3715aa2aa200ec08f005a0074578811e803b00b4021800b1866106c04784b712ae257c90d899501c6007406f993f1891038e59d8731045e1ceca5a87411ec603fc34586ad0db604740bb8c3b2d2e160c38c402d8086002c619841b08e6023c5fa82290e3e124c0d0828114b2255c4ac895f021206b48dc899503ee2cec08f8195183a038c01686dd017e3124396886518560ddc46982f7102e0a62016ca27188a010c619841b08e60e2402b82a70b3e31243458c3b0e5a181434194c911ae00b20cac00b17ea010c61981a112ae46e40fb8195167507de02197431865023e0058bdf011e010c0fb83b510ce002c3fb81dd1866304420d93fd167602fc0918c49276a5efc0d69845185507de021808f06be002c6198b3b11d62fd2047c00b17be010c12b808f03ed095e12b80bf00161fdc0218c331822042c60e8c49092226c44af8a9d132a09a62cf816b2f9a30ea12bc04303ef002c3fb8c33167630448d88c1c83732d9c58f8b5082172f7c21c8c4480870d9c1ae82cf02160dc445581b906c2010c1558c2503ee4a1ca91880b174e36346f586b1127507de61280ff174e2b9c6804043915606e4085836106e20b3c0219287093e1cb445188672a46202c0fb825704d20aa60898af684d3042c1b888ab03720d842e542578e3a2d9c2038bb283ef2cec60e8c1104d22fd2021c12f090603fc154804700865ab457b82570bce17647ec4043825e2d9c5cd81b104521a6402381f709321b7436c8a792c620ba45c58119121221b421098692ec22ecc7e3838b3092010c7d942a9825e20d460e8b3b0e763f6412b85e701be168c5fa42578e661b4c4228fdc837717342f388450e81042e0dc8371115606ec1679735020e202c085825701fe0f749438bdf0d6232345a88c7f1276328212bc8ab059e5cd4061810710162f7c02382a9100a1a640db8c8d16a232fc1d28741022626d490d8257337615e433b8cb2855322acb9a80c3059e2f7c0238107101e202c99d8699036e32345a88cbf074a31fc089893b194229dcab882b5010a032c40096ef1965042eb9a80c3020e202c15480ff07ba4a1c0858f790185042e061810b16750aa681f8c1d05a240fc38d847b0e0a10e4c9f8b3b188a26d408982a9243666c461d8257188213942bc88050bce5f0a168d03f157106ee1ae837105a20aac455812f06ce3e9408c81ba85a30dc4455812f059e3e941b3883505a2) (ReplayFast.packedGroup 6 0x1c84a7d875f096102ae00180a72a820c4c0539541017a003405580cd82ae09e205ec353001902ae1c480ab017902c636480b0814f003453880a70187000c70440a7801a0d74001800d014e39041da9707266a219c71181ad1cd9029e02180031a4e390424989d0801b0034053802d2a8236fa016c0a700da030c0539541001a34043919671121a2384a8495411c0200b45168d8c805b550468091b3019600b2061c0a72a8200345d340bf80060c4a05ec003295a2f2205dc0031c8102ae055800306262d945228bb08157000c6f48a4519fd029e006809580063824040c0030ab9011e22e96b0801b00340368003008e3792013c2bd004d011e023800d00db4cd49ee807f011a082c05e91ec808f0034023800308e612b41c49707266a388cc0d81ad10da26a44a2895b13d5011e00680032e0e4cd49ee8e411c4606b40e2831d092a0ddc204886d07b239644a089e90735010e0018bce805b1264087871126b21734500400d801a33cc016871129be372c45480fd26b2549c2f895e9025e007456e8dd8805b000c6f2800d801a00b4023871108e60e24325841b009e542445493592a4e34742f886c50c7a345c690897d10be140c42a8042809f1244aee9670808f00b41c487110c96542445493592a4e2f1c2f886c50c7a2f045e5897d256a217c281804389b24562016c003001a12442398bcf1a4e59c48dc89572e990036016800328fe120ca8b88ab1cb23b9c006402d800604bc3258e411a2a2eec388811126b222a42f88e2d0c7a140c7ea400d8006388c0908d26801711741304003801a002c001806d0016000c1a9802d001a0aac023800b0086000c0408297236a12441ee871b0d2e1f9462f800b0006020414b83dd09221352023c00b0086000c0408297236a00341558b670016020414b990900060f7455e993e8087002c0018081052e0f7400682ab005a1244027804309aa011cca1840f1a11010e016800b0006010c040829707ba1c6c00682ab09221a5c02787e506fa044c0a48271328628142128ac12aca3352027c00d0556002c040829716ce19fc5e3402d801a0aac00580030086020414b83dd0156013a005c00d005a030c1af800b014e00345418ba68017002c006802d00db0d4c061402d801a34040168297017e01b4053871f001a010c6128e0706a621949848c231bd501b600682ab1a02029c0168297001a30942138b2700af0da46c6402d801a34040538057005a0034021871f092601b407f83dd10ca4c240ea989302222e9a036c00d06a6124c6c68c250d9a598202bc00d00860aac05380572612025451a8957237219ec6804057801a0aac053802d174e015c036402d805a0d4c00540a7801a010c6f94057801a029a016c00d0556002c1ee802d09221c6c05d8057196e314a05dc00d0556002c04a80a7a36a34044eb8e00812b00345d3402d801600340218b9f005a1f3c67b406d984a34040f78c9a80af2e9c4758c9a809f30cc0168bbb07263452023c5d9336900a65b3811319e500760888276801b0074023802900ae2bc41c4801d008e00a43588421009e015c006806d076a2194433855903b20ddc24788e512ae256c4a088bd07b222440d68851276a049c09280950bb24ad204ac6050c161542036c06d012a1c742ec8a6e812b11cc3588a2b0e82114424889b71bc2023e49e839680db1ff42a4855903b20ddc24788e512b211cc38e85d90fd62e2c05d8b9a80af013c0068473003a00a4023805700da219403b9941145625644af898f132a023c04a86e10e3e1c2469040958d4a34846118e1c811f1734078872d1eb221d4438865280ef124c13e406d80d665044ab91b908e601b438e87eb06564a0c226406d80d665044ab91b908e628ac2e680470e5a08bcb4b858300da17546ec92831a2d01b6be686b909ca132c04a8a17048501ae249818e80af013c396800d003a1084358804703d601dc1c4804300ae0cb4432843f02aa205c7ac906710ea21c4336825b20ba206483287b103fe585c3f1878122b9015e2ac80470bb22e6c1568b66809f003400e8029008e013c57880ff036e015c4b88bca80af013c00e804700522bc402b83b510ce03fc398800d084201aca5a85d9082201b457e835916f501b635881eb008e2bc407f871b0e621ccc1da886700d61cf436c81bb296a255c4ad89990a3222f4126818911220764428887310ee095412d96f480d71c6c35880470e2e08bc0f58733136a26e44cc8519117a0624448885104aa1bf42fd86090cba06b419b85610da6179c4294057809e003400e802901fe06dc23980571bc22f2c24885d91455015e02b89711735015e398847308421ac402384910536650451586dd0dbe255c4ac85cd0bb224c44a08411077203ec0ec8b8b05f25d841ba805716c6071c0e881d711e25bba02bc8670cea281c065838d06d5013e006801d009e0d7c07f8f5712e22d9a027c00d003a00a40358057009d01ae6f18f5719e5015e248994112ae46e494180bf1a49013e02380ff1eae46d45b38ce319e61764530400d803a10843588029045e011c021800d0e5a013c68a8057076a219454088671c262eec3fe85d91b3e1d044db89b9127a146445e8b39112238ec42886052d2e06242c1860b33c1015e00e804300521ac4006804f1a2a375c02b8e3b02ea108438e8485040226e202bc0470086))) (q (ReplayFast.packedGroup 6 0xc72742498006396a121c00318b909060018d1a847f000c67f423b8006344a114c0031c6508260018e2a8403000c6c541f7800637fa0f7c0031be107760018c4a83b3000c6da41d7800633820eac0031b4d07460018d9c839b000c6d641c7800630020e2c0031ae906ee0018d4a8373000c6a041b7800634d20dac00319a506a60018d52833f000c6ae419d800635e20cac003195506460018cb8831f000c64c418980062d3a0bfc00318d905de0018d6c82e7000c6b3416d8006376a0b1c0031915055e0018dd482ab11f450c4149881a06bc249810f04a1047e65680d51c690376002801101ba10c208bc5750ae21b0ca3440258e521d6c0128758822b22a494341018e22475403f40158006390408b80151c7e1afc61986b71c761a2c45d94f9115229c468a8cad250e375c24c81731c261c9458140158006047c71a81011a2a0054720864b022e0454a7b86d0823f000c720811d8e1e53c2080c1151c5a140c0018101186606c439181171c8222a4538811d1bae268c4888638823b000c3458e410cc2219c43693051c25045e00194d31c810456001811529e2390208ac0031c821c443868cad1c76045c68a811d1c7e04045388c331bae05cc24c8114823b000c3aa8e40822f000c7208117117638fa08bc0031c821c4465682270e1e38d42bd870d1c761bfc37585fd0e42005461993dd09564cd445488a5151205cc08481ad1016219ca7d899b133e23f44c788e9117e2ddc22785c70b1e090208ac0031c821c3471d86ff0e4606c4349964b2c0e22044d6410b8e5647dcad083548203000c72085f70e5253c4a699509135e1bfc3648e351c7617f40018e2d1c8229c46eb87230452192c31e857b0232173c2818e910c250056001864b0b1239042fb872b296e26bc71d94d311524cec0e086c92d4638b427b801481db03b463080d718d103b606980d51a610266388961080af000c04c8e5b0132015c18380ed1c0e29c420d8d25164e378a04cc003013200c2078c0031985026602b8307013203b624588a903f5026602b80ed01321ca42fb8a712a1226bc035841b17a20b9a04cc0ed0e5217dc45494d329e226bc058868b0dfe486462f8cbf1966026439185fd131a25044cc91cd19424c14433994c81db326c6808a712a1236fc3b98e0081c7193c32b800080af015c1b48db280af000c018805701c617dc39494d3135e1b24a8485f70c7a2f4472687c51c8d038e2fb872929a653c44d786c92432217c65f8cb30c7a215428185cf22e5011e00680ff2b0e011cac0407f80fe01f2068c3cf1e7e154a055c56d1a01025e04b87ff2282451c443919a812f214443f9141232222348a4407d801a03fc03e80970156045498695610f2e15949b0827501c5025e00680ff012e02ac0688114815720e403e409780fa003407f86c1012e0644112821d039e1f7421e4097800660d442f90c1001a03fc360807d10421f741e7843d044a06440a4407d80fa02ac10c820d012e003407f80ed05de10f2076c3cf10f2204c08540ab812e003407f80ab01a3064498695590d76558406882848157000c0768097001a03fc055930d2ab255840b1828481a3591c10e93bd01ce286a055c0970246000cc1a885f1da242b42a08208812f003407f809701561c5430282492ac213ac23140ab800660d442f90c1012f01f4068800d01fe08bc39680ab012e4c34aac9561098213b431480c1020102ae360820d042602a421e886510f2156c54f828f0971025e001807d001a03fcc1a86c1012e010c42f843d057203c439680ab1eb219f43b4857481e3003407f86c101a207ac28d90211da2428c85680f125d641043c491671106233c00089cd11321f543d590b881e320f42bb4097801a03fc03e80d1086a21941b9407d801a03fc04b811d00fa038e38a81910c0a556435d83cb1526285410f81cd11e101f6001811d012e01f400680ff10be60d408b919d303603c407181cf013e047c0aa888f2331055610a866d22fe149c290918d22da04849d7411f8006045c078809f30364f1c1fd411d812e02a403e811c812f01f400680ff012e1aec08ac00301db60d4c294097800601f400680ff044608940e781913036045a03ec00d01fe1cb4076815500fa1c5430286bb023d01f6001800d01fe1cb4076815510be60d403e80973036048c8a3913f228214aca4a9132812f073c43c923e80fb003407f872d01da0554068821500fa00fc27c81490e2e4ef42d08097022901f6001820f306a217c0ab816d3036048c41e807c82db54a41e78531070a207440787a90efd055e172940682ab003407f822f0d8202840548a151422052498695592ac203043144149800603c442f983520d103b600680ff0292064407641498006003407f885f306a06a4c0d90688267000c3538e388247000c72541218b4e51aa08bc003022d047e1e5816315250476068800d01fe016c1b9411790be32d2085c5150d0903ee001985481e3000c0bf8df1083e3572071c0031c56106c6fc40df9ae621546a640d186ce033e067807f801a03fc35f807e819f0d4c02180ab8176003407f99d5015602f2066c0031c12388c1bd824a817b000c69340ab80062bb4c0d8379014f000c6f2400d814e0d7400640a7800602ac053800d094e475406881ad017a033424382492a8202ec7118db51cb221b4247840f08ea) (q (ReplayFast.packedGroup 6 0x13e2058c8af0161062628d827082df05bc0f78477031d05be239847b032905a6097811b1f21055eba181b482370444089828080ab04d402a40cd826a040c02a8f4a803f046c09a801f03ba03340ab809504a204d405d838900fe03c4472895906c607641738359014d055e1b680cd803e077408d80cd2f96046c00f81dd018609441bb80cd033a104c09a836703b211e413981570492003443680f101a605a4053981504b202f20b4ca292faa24b44a34157893e22ac396805b2a46228c053880b10ce097a066c19d04a2104c05d815703b202fc0618169019a02f20b4c19d06a60944053866706b5055e183819d04a2104c09a8081018601fc21e827301e2034cc2d411b803e07741288043023602ec2078189033a055c0b480f1034605bc0ec41a388ee123c1a880a70962255c8dc9283017a4f740d1933482df03c405d8251081e123cb308957128205bc124886d059a1dec99a8b19014d05be05d80f133aa02f40b781b386be029a0b4c48f02d258fc9fb95212c6602f40ec827901960934b30895712b226644bd97bd049220443608707024506261b7804282df11dcc9d88d082af00c4021411b86e2010a077c11302ad01561b0818903a9007e1348239017a007c02a408f871609e202ac2510176020406184732dd2170c05d89571282123c3339836803f09a405d8239017a015404780ef01e211dc12882490366123c99d973510ce007c05340ef8062121c39884ab27ba30bcbc6811b0855023e11c80bd011e21f4018408f847202f413480bb01e211dc02a8a81014e0944247933b266a219c0d6801f803e0dbc0ce4055847202f43338239017a0154134933503a606b49ee811b09561cc4bc682510176123c077887d0672030c3548377306e0934047894281df015411c80bd04d24f7408d933504d606b412880bb081a123c078800114821424338824d12ae25644a088fd306e030c3138369051a076406d8b4880ab09a411c80bd026a094405d840d091e09241a681b310da1a7c07780f12dd223b4431895712b61ebc4cc8519117a35dc1018a4902de01541628785045a5152077c251049221b40d98731081a03bc53281d9014e1c844e9895712822664a7291dd018652b41264269915608e405e825106ce076413480c3302a041c99d93dd266a029c4058867021206b424a9837128e24dc976426986e2020211cc29904720dc41288043017e030c24f8725080e219c451872d10da092211cc2990472094400a840d071e0054128840d069d095e1b481d8847308e414c825703d60a2405f826908320c6a14cc24f11560d2c11c825705120a6405f893504d108e605d8081018611cc11c434b84a222ac00a840d06960d3e0538369164e07621a5c38d04731c9461141a1a372255c0d04227844e11cc0698238869302fc53e81ee84cb0d241a58265069e3c42062c0c526250e3e02d82490ee20e3623a835103b10e2e041965d12ba2384b3a438786b202fc1c280bb03ba0d4c0ec80c308320674222808304e63b04a039032870b02fc061813501760e1405e82e933e90e161c2835303b10e1609a80bb05d212dc09a82e9017e01fc07880bb27fa1b6c18380c312b223f4c05824d123209e44ab921b076a21949ee887710e603fc084825b1aaa04dc091427784ee02ec1c2813500fe03c21c2c70b27f909de09a82e883130e1413b80db03110e1606b80d303210dd61838375170a034c657437986f21daa161c3610586034c65243799dc601248df437586c22e121b5d3890ead0d8606a80d718fd09d630a827486b725bcad2827a86ab05fc06a8176869b11dc23a80f101de076219bc491066d0afe8a291350b223db215ec8070699052e0a58ead1f760af47d6414b82963a9415f8ea282970b2c0a5434f8696149c792434d89ce4bc21a5c34904ca14f42928f1284cb150429f826486930f34c5d85430a5a45c21a3c557274d0d06376941680bf0c5c02f433d884e2afa02fc44300be111219ac4a516d9006e19a84d31fd6006a19dd125226e163c7b743378926331a19ac4d3066a14d428e8f12866b3c24294915686670a640ab849904750cbe37793ca8657015c56c43238dde4eca18fca9f2a750c763b196da862755040f882ac8133121c945809927ba0ebc99a41a3835a04241ea418d87561cac38881a3031a22d4ad443118d922ac2187c35d014d0a16241986728fe217c14d904084fb63e4ada93008373058c14281b904fa020c05f80c702e210747f78ec12ff66022185caf501a6321a181c499021e3084b384301822606e217fc6cf17b20bc614d896c85bb0b740ee42e9810202ec20d80c285cf11dc11380d30472030a16ec42701750b6e84890830b763e6a153c1e3054e407c15f9014859b02f44a7825082e742c48368ed520fa0b3429d817285af626498941a9838a05fc0da81a9129e067a169c425036d0b462b2803f09f90aae29a82aa84eb14dc4b189a504e90b3e84e865121050b1e43396f6855f1ca42f6400380065b9a018c00300610ab6001861e8557000c4c542a780062fca14dc00330690a6600196be852f000c90a428d80064872144c00317610a160018b988507000c6bf4281800633c213ec003183509e60018e5284ef000c5e2427580061ad2138c0030bc509a60018de884cf000c70c425780063842128c0031c4509360018e588497) (ReplayFast.packedGroup 6 0x3620f6c4a5079e0df438984e52dea11043a183a1066a2164b2f83b104a9070e1b882dd06be0da4221829d014e06dc0cf85ff036906261b48031295a0dc41af8833107217bc0f681890d76070c00d940d03f210bc0d4826f2a5e0c6c16d41c38d7600c40f6835f06e252b41b49435204e492c28880050ec60a4cc63842f04de06a20c4c1970bde0bc40e98221204e4d9439681c2805717bc09a909b1daa00ac1c6831f069e41f485887b7211900ae2c484e5031241f44c4802b24220e62194c7bf21190bc6217801e859f0df4a0692c327d507160e2877103690aae07e8aa324ee53a4439825a853b417c1af836f06d204d4760829d281a416c1559065105e0ca4654977a853b63e4a4c9300847f11d43b842138f8608aa106c6bf00ad068659688a481c70bc4841909d067a41d2062c213018a083410c829d274e0b3ca60875b01fe17ac0718729047e1c348d482f103424f244118aa32d450bc61788351072a41ba178d081069241ca167c8a901890a7610980c5041a086411f86ed153e52548aa423f8e52553a11dc111029b09ac7ca414181aa04442e9814111ba237c8dc88fd029a5a12109c0c504322ac2068c70d3349031610693350802007c2178433018a029403f816f008603440f7856b047d034600f843301a202ea0d0c2cf203d04ce1c280a681a30314052820d003e10bc21980d1017a0294021849306f60a72068c0430376067c99a81b50342055a062c01f018a564409981b5074a010c10c91ef072204440688f968267007c2178433074a010c06295910432084c18d91ef02665cec4ab91b92e8602f2099c23b02223e647cd83a30265031600f83a501fe10bc10c821306ea0bc40ce84a506364274062882510721914afb88a085e30dd417843a3818a0e8a1d2c01f085e00c21d1c6450c0a4d8c9e6439dae86090a1cdc51b0fa90e6628d84dc809f14e402743978a76013a1cac537009d021e043804e8727177402743918bae013a1c7c5cf009d0e3629a804e871714cc02743778d3a013a1bac69b009d0dae297804e86b714b402743518a56013a1a7c529009d0d36293804e8697148c02743498a42013a19ec51f009d0ce628e804e865b150c027431f8a82013a18dc7d3009d077e38581de83871aec0e1431592320d22112c1350449066e35f831e8217066c08540dd8912037208fc11f05a10aae01582aa831b07ac58d41818302063202bc4ad00ad00b6196802c861704d403f42d1802a2eea166c79905a107ee43781fa826f130409b42a59152290a014c01d005108d6765909102763e6a0e1c605054a4c840e1823485331e6cb6c40e381c64072148c72706d50216042804e844b0c2c1b08d7c82733f0c09c8ea71e71079e11281e705590a363e687c100350a262c8911e84d7140c02742658d3e2be212cc0bf01850946538801e847308e421484250826309a11cc33d17f504e609d81391d3d08263be87e883a715d4132804e834b0cec7b4858d1ed5006e2b8801b009d052618a804e8247136402741018cc21b8432f408b8d66013e045804f1c59022e091825103a606940a48cb30412518c3858e453016391c21081711a2e048c0458499020261a47244209841237ea0e9c1d31875082611c81a503a605246598c3b1c8e2a1c10442398472130c45681228473048ca7b88ad1c2a345c0e9949b089203fa0d2c123115a048c0d2927b0e521c344158758834b096411c81a511fe146424f8dfb1c8e11fc26186ab098a385420081491966345c72381af31d909660918251b2d22ef493d88ad03a620ac01242398246074c156877703a62fb447d91b9047106960d288ff0a32048c0e98149196630ec724869f15f206b40d899691a2d069609188ad071209440e98149034a048c1358ffe84a3526c09142398246074c53892831829074e0e9820986ce36920e9c1d306ba0db41b8812311560524659823904a235941048bd12ca2358a128c1d306e20c1c09188ab029232cc1cc825101a609645df85eb2a4909460e9841f04e622ac091837104720e241b683070292616c21996f72a125a8c08182911e8d08260a48cb316e234f46668d6501a61264087872317a228046b185cd2a49074e1ae836d06e2048c45581d304720824a9b8d4684730c1c0a487270d7e59141284209824654dc0a48cb308fa2e846dc8cf91bee034cb38849905f2043c484890d12562384be441d391561274a988dfa8293052402782092a12074a036d4f900d9074e091804f029238941448dcd03a62ed42e9857b0e52589c454806d114a2e7468541d3a9f2048a0a4d5170245040639481d2809f048ca848123051a0a64659804f00da345a027c2cd095a048c1468299196604041568427051208e407f88a91bb2649c486893702461ca4249810f0292013c70a844b2ebe2a8a11cc2ad0512048c45482391bb10b361468bc085330a345e082891c8a15146ec428d86d2048c1468da529f232cca848e452c9e10941b78d68851b0a2409184910926370c67485f711525644a5b8024851329c40914271aa120ab2045ca711bb101b6036808a84d705aca5383e683fb08f40fe8b6084d3492c00780111479097e12f8423083a07ba12fc19f083206ea12cc37518ed094608183751ebd08e694381491c2908b645d8024819f5344aa080ce842315ec10841d38d6e294a0d1c4fb32fa)))) (q (q (ReplayFast.packedGroup 6 0xd6c1968fd2812f626404b40018002677c44388852139065e1c2801e821f003407f40c18182043a0c4d091072e41c20c2d6a309ed060e78a83391e4105ee594880f154505e67ca836b1f3505ce05f830a82e310ec062415581c601244e5410f8b3a161a076c7630a29039648e89c90735036e00284fc81b3426c83e838b06720ca485840b1b262056a04ecec120c207d480b4031812a0dc4018804306ce0d741b6951724f65bdc5bd8825105603643bb8a75016204bc014930b013903665c58b5102062f1c1c780db06363dea058c3710062010c2f5870f115e0d9c1b680b32be21d643ad832f137a1b1490988012551027600d940d1f524dfc0a5409586e200c40218729012a0dc40188043115e00bc05885f106ce0d745268b9b179a010c3ac8711055a02745b3849d2cae65a4b498d7125225a4426192b501ca217c7fd409d80861c8cc3881b11212242c47e920905620b1c8ee409586e200c402188af0be2479203acebd02763e32018c0312a1200ca038c0870722617a02ac12f1d41014e0438085038d00ce1b8809506ce00c40ec847906da0674139830f06e20d74019838900a65f544978903125246e400f807101e264d436b971f017a5624be8805480e30db40ce836703b209cc1c4828480a7032c069920701e100ce0ec819d061e077404180330c1a02f40878081018609cc23c97df027e2304bea403383ba03c40698052806300cc018836706e222ac1b0971c80ab3d1ca429489280e3d247aa82c51d3900ce1b8951701020c3c241860d00620d9c1ae836d30ce174c0898033025e12643928f8d1f2e617c500883b01ae3e6c16581b6806b1c4403840338c1a02f2018c37106ba0154306812f0062044c01a82ad06ce0db403a80830066075404e8240806700cca43409d806a0ab41b683670062015430680750106044c1b8872525066774466890d1216202c2dc88e1126e482409f81ab0196521c133849f1156247c45080ff10ce06c434f810080eb34c403a8cce80ab0db402a8d6e80eb05dca8a99dc80ab0dc41b68367006200d408982ad01060154457807506ba04bc04e823d0e4a23342e68391055a3a8452697fb01fe0434404409d80ea0dc41ae812f06ce040c8c0803080eb01d41b38da880eb0db41b8803506ba0d9c01882ad00aa595c9c2810301063a740698cba80ab075402a819100a711f412c817104e60b040aa403586ce00d40ea80bf03ee0db40bb827300620d741b8811300a618342419867025e3e32029c03102260d9c01a81d5017e07dc23c836d02ee09cc17c837100aa5f5449491b9126213841339707123e0904b3880fe806b00c41b3835d06da0dc44578035020601d4076811330460db4634836706e2040c05888af06ba014cb2b99692ca606fc24e81e51ad635c407f953132f609ac6a481791e8901d61b880b106ba0db404380752cae594c24e81e51ae203fc1f5826b1d8901d61b38371006222bc01a810301620d74097807503fa044c1c8809d1e7501d645780b100ea1afc3ad809d905649ea03ac371006203fc087839104d649ec31e882b1f9d00d6388802d006900c61ae830f0062545c6434071801a00d6a5f80fe80674c0c7504031846e0d9c1ae822506e2040c5c7830e80330d7c00c8279005612b400f803106d200cc0cc8034806700ac05382570bfe02f2015c13506e20b4200cc3710062006401980bd005606ca019c17b003d00ae1b481d90bfe005200cc03106e207c400a81dd06d2076400c80f113e65e8421188fd033a25641ab89b1014d00661b7824d00620da4a56837106be0064019802b006b005405381d9339603c2019c5ef0e26004c617934529ae4cd456f96ef0b624e1c28984f30c16074c43086d280570d7c1b8836902ee08a4598816d084a27ac4ab894113320dc41148177084a0d7c0b68031002605449a2933515be06b4433923d07b6099c0ed817b07de092c15680210d3e0404280801a80330d7c1b88031295a0da400c802b05ba02ecc5b8003006605b4aef8240806702ec16e8003316e00cc14195df03ad00ae1b48371006252b400c819d06be00ac01a80710066074414182d303ae62dcaef40718cd20cca01ac229166205b41208035084a577a015c0190056007a019c01530e603c2015c02b0062065c1b4819d06fa10bc2528033077e503432286c700ea5fbc10d80712a56006a03ac369281a00c4217835f28160a4c04e8071907a20ec0b94033806210bc0cb835f06d201d442c84a506fa00cc167970b000e001406c87c7056a21dc40787df0a2e01c455140d98dee11bc92583050eda1f7c159837f00e320f400d403390b212941be83b3006603641fb9441286a01c4ada8183107a074c319801a81b3226c43b87df030500ce3e3995d056a21dc40787df15463b5c41e93d30cc6006a015c031032e0d7c1b4814f02a60314052801f06fa06f4bfb83e108c2032437a858531be1f1c42c82b4803300c41b485ef0056054ca798019032e031473c8033037a007a00cc1530bde0da4a79814f06be0dc401894ad05ba036400c8829079e110c053968d2f69006600c906c81b3437c16e80d920da110c25282ab0cea061445140d9905220cc41c96ef0b6253a493884f309e216047c18335054e06a2015c5ef06be00c41b4802b105220cc41c818903860df41e781ed0da6074ca1a90272966) (q (ReplayFast.packedGroup 6 0x81cbdc4049855a005400c8313009200642fb80190eb6054421782230396079c0c981cf23960da402b958d00ba13fa024c2ad002a10bc1be801906260dbc1b486c90d8a1afcc7885f706be01bc039801b0092145c3e4807680e71b14364842f06fa01cc3de8077819a0c72039c42f06fa09b43ef845d2fde082c1fa406f86d227dc146801b056649d4058405786d201ca024c06f0161009e10588c723d9005605282ad004e022400c86bf0d8a1b240248371002a10041b48057316e124c21d8077095e255c8dc8493016a5994728964f1b6502d66ca964f1c3501de6608c6f197e328418d86908093006435f86c90d1602d421d802b00260da403b8d2519aa338c684886d009102d600c8371041a0052052c019004e0dc418986408113534c00c4073a4965334058405d8ec6489c9b480b080b33b5483e834b2119009e1b782ad0286009c00c94d3014a05640a9814f00320da410a86c523da46a402c82ed21be01cc02b805c80e75fbc1df98990fbd017641780190d8a1a2c1af837106d2026c195817d00ba062c09b838f0ace04647eb405d80260dc41b4805c80b300640ac80a50d8a46a4049805880bb348466d8d0d19ee344409185fd03bd016606183fd26aa0a92013c013055a00640a180730d921b1402e83690bee009c00d80590e8e1d348a7924b299a1444007815b0ede1db4082822f04d1017627c925102b9016600c85f706d24ea428895b9107d009e00c82ad00e61b240a187bf055a0d7ca4c883906d2016410d8299016a0da400c82ad00b2086c14c8839104a01cc36486c5026220bc1af94990bee04d4013805d05ae646452b405d8136037c0ab4027a06e02240b6805d0712009a0b6c78f0f2a4582044d037327a00dc782405d80ba09fc489891b123a233c0448ebb1dd23c3c4d98ef8804f217c06f8e99205e3c848b98e972216009c8b1405980320d7c2fb814300260da49af815b29f201620abc15722b20d3c7854157871a060a039c14300320ab4009822303ce05840f480730bee53040a8c83903a5050e15685f30031045e813801a80930c6cb3084250f25004e0a1815100324cd4009877b06e20da4a84836f115253e49a288bb15be534ca6b883f0382045c00d87c3101e012411581fb09160efc1f786368287004c0a880190e561e9c0a189af33aa4724a84934515be061400d414380320544454822c826f0cec14481a482671d942788586809301241e340e98342228a069c1891d8d033622e926c818f41f484d8131235242c418f8ed4818705b406190750672420a061c38b069a41ba04ac787079d024600180878032010a001c13500060ba405d80f101f602541c880cd04f1000e061801905d203c405d847701d2021c4ac84af2e0e000a043c0f101760064021808105d203a404380c30122031c1c888fd3016034c0e68297026d034e0618043017603c41138132818f080406389d305ce2562048c0f10176010c04082e90122080406380d30226238c4e9409185d202ec25b80bb0086255c4ac895d23722384ba181d9008602ec07880d3044e050c9ed8280810f03a406180192e0e030c02182e901e202ec23b8003025e046c2578e651f22255c21a80c523723a840ab808701223e5cb40832506420c5c1ef986300e903a600c83870085030e00c8043070e0b74078819102de02ec05381dd01864cd4ac881ad0492099428c895b01d105be05d8191000605bc0c780a683230064040418fabbe02f2051c42f06fa086c63e80a308ba328a0bbc4f512a20c620b6d07f20e20d248484169869645d20afc2ad2a12077209ec0d3140103ee02d85f881df238405381b303b1025602d809504f2010c06a85d31ea20d8c0814095812a010c07d8081027a09e40af80ef033d057e04a813d04f20ba402d80f1019b010c0af80d51ed6033408199eb064a0c9c19083530eba4f7209ec0430ba609e2066c043019a0d4c0b440fb812a010c02d82ad0102097c222905f019a0d4c0b48043055a020412f844509561cc49ee9711270a3d2c09e8ec0811f02ec047819c80b702540b681b70be217d404085e70122010c18582ad04be02ec1a9883d01f6016cb9a80ff0ee202f20b6c1b70be217d404085e70122010c18582ad04be294408d812f088a3e420b1caa70185057e0408043080205bc4ea40ef832a057c06a835301dd02462fa85f10086179c0488163045203540ca41638be2179c13c85f10bce17d402181b701220d54040816f01aa063c20b8a5104861bc41ce415f83a209dc11440918be217d404081b70086179c2e68177012203bc0ca8191031e058cbd596cb04f503be040804302da08a40f780ef0e16057a0b6c081008605b4470814302ff04249ee811a82db24044ae831503ee09ec0b640918bea17c40488197008505de040816f008617340bb81bb033e05fcb10870b11f6057c8dc810927ba055a048c5f10bea02040db80430bce0ab412f81bd019a0d4c0dc8f4b2eca67ac190809104fa0c047c841b983720ab4021835501063b049c281131f2106f60db85f10bea020422240e581ca0a8a0dbc09506c617d42f880430bce0ba405d835903b2029c4e9895d11c206ce516827883576134bd641a99e5e0e547864199833206a4027835b065a3f249298fcc83533f2c1cb834b1fb6494c7e84199a89e278c3b1924903323f6c1b58fd08333) (ReplayFast.packedGroup 6 0x2e005801e805b04340d890168057081c0d5402380a64a1c01581cf0e4e1afc3a7801300c600b416495fb2992455401d86690df2008c018807e80c7004c943802b0e9e1afc0e78223085e10cc41b807f1fd2018c35f821d0e4e45540a486f907a6008a031c6bf039e0874111842f0866004c03f8fe930ea4e3c1e7404f865a013c8b5406183523c9a01ac6bf0d760032016c435018900ae0e788790336014a010c02b14e2007c009802b14e203ec41e805b14e200341ae8091295a004c43280210e26587caa880fd0cf221cc379825b103227f4278863f0f2e038a015c013005622a42f5802d006a0ab41278013005604bc02d80630222019c031805b0e4a00ac01695170b9a04540368061010a37040458415053e303a036c111010a1c94249963480c7004c5cd8013005617ac5e3811900c600ac39488a90026173410880b91016219c551833f1765018e015802d2a2e0b42021c3091e6d00b61278013005604bc02d802d008618f411d80fe808700ac08a802d0bd61c9402197432372255c031806d13c2297464f406d990e2b346e24063805a010cba1890d0e4a242447e891911c2016c6468a2d00e2264c63f40438062375c018802b0bd638d4941890d117e24244bd81110e4a00c401585eb00b617342bd85c50af632b408f870b02820d2c2cb402d80620b44031802b0e5222a4016880b113e2a8c00985eb178e010c433824f16a200a45d98477170628ea031c0131735010e018802b0bd6004c03180431735018e1cf92b10541010e00998b7008631fc5a2840f164d010e0098773174a2e02016c24f002600ac09785eb1152016c03181150c7a03fc0368043005901b62e6801304222e6a031c5cd002600ac2f580630062004c5cd802b0b9a004c2f58211176e2e545d6928308ee3efa033c63d029a03fa031cb4b04222d02021c119172900b61358fd4805700b402183670055010e0168013236a03ea016c0130086044402d85cd003e02540ec80a704921c9424c806103ba00b409e80f080c30214c2f4057aa1201b2005c03100ae02441ac800a80af4f7405d800d01220a54174970702be010ca5680a70922058c4ae88e10212015c03082fb101659f40318307014e12440b180ef12b9018e084800d052a010c00597070a9219d40bb9839019623c409f968f010a1f7496a4061801a024439884a30686076202bc5cd00b60214b9740498d9209c2006c013001a00c405d400d803e014c256809101fe0034040804880a72bb400f404985fe057a01bc30b0057024400f400b801600ac01b81f1010100de0058af1006d011e02180b300a63b0201bc00b236a1834015803705d211141b9933514a20ed440b8513109d00de306868f00f900ae005860d002600ac9fb807e8057002c38b802b097226ac94580e70ef100ae00580130e561174131978d005603dc478806104a260e2015c00b0bd6121c00593bd08ba1cac1308161006e00ac326400b8c1a012402b80cf0e561c44023818123da12e407580e105aa002a02bc0490c1a05cc04340498092064404c804980da007c156860d04be015c09a804900ce018c760805300b6417c09d808e80c7018cabf978680cf18342224057802601b4021404980da0124244824508621c54c25801301ba5e2402180fb2d020d4c09640498c1a004c02182ad04be0dcc25380fb0092049409386a90536111425d4049a382097437582471f425a0201bd26b0c56042a015c8330b61009ecf5982f03c1008608786d28033022c41a4015806e138a009c01929ee009c0158013004201241af897f002a015c62d96991a41015e0158013004201241af897f06d2005402b8077164e019a03bcddf14823222033cdab148231fa010c0190042534a02ec0670c761d8c099800f2491008600c85f70032047400a802108520172037cec307163b2a010c019002a07ac010837106de0454221402180321adc35e801500de04c48d498f128a213e427b879f28d600143b187a300420afc0498ef903e60dac03b4093863e3a7c2c88efe804300541b7835f056600846b58d4902ea2154807406f80321af4037905f20b60e2c19c906326a24172037c0190d7a3b04037905e80ef19bc895406f871a416a035c38d20e90176024801503d60dc400c836f0472015c08a8d5a80af109c00a4049803253e400a802b00ae108c00c836900920d7c009806b19c6317cb2795091a39015e024836f00263352024c015009200aa025c427047d012621396fb324d009ea7c8018802b00644548019055e022400c85f700320ab436286c906de0054009805d004e13e4a35815b06be0b7a013c2ad002a0dbc024804b00321afc01381cb00ba1b2408b80190d7e1b143648371013627d4195806e8097006445482ad002a0dbc02b805d00321b24025807380e601dc19c834f1e1901de78b838d22b501ce791816920e101be0ab91731e420d2c8b1404b80321b14364801309f251ac0ad82df068a012a02bc01900ae1c4436486bf13ee01bc10b84b929660a3a037c0190d921afc4fb94b307f5015e00c86c90d7e015c02ec0c50126083c1af805d094a328a02ec01902a6053c235838307c2032437794f080930dbc00a82ad06d20124049805d041e08541af80a280bb024c0ac8153029e00641b48341064601741f08beb01e50176217837d0192069c23384612fee))) (q (ReplayFast.packedGroup 6 0x6e02d8075062e0c94190803900fa004c41f8813101e00b4017823115be12ac9978061109a217cc3781ff27e2597ccf5400f807201f402d8075006220fc409880f001600b4000800f009a08c40018adf02ee006c1b1805e8037004c1b9810305de0bac00d884b13cd0136007805b009a0d8c02380518026024c081404d8026002c09780310002110c1b9803507c600a4732400f80b601d4009803900fa03fc018883f101600b4017800b0002003c222844306e60e2406e803507da0fbc18380bb05165c3443382ad05ee4cd40978029009a158c86f8f93016e0192026c12f0052052c6b7804d066e3354b2595131a7d01365b78d3b199612645c94047806e0252007c09300b601d41778039005a00bc0058047006a10b41f7933510be003a023c2ef06c6004c03e8031008d012e000804a808f03fc005805b0002011c025d3352d220232023c2ad025e5a041688b8b00962d9a01cc05b01a1007e0818137178e36a416182fb04490026143816501cd000606f80090002029c009800101fe0dd400f403580ea026a00fc26b00ea45ea008c11319d500060438035016a000406f801112d200d409880752352494400f808909f2002c094802901c9007e01a81c8802301d40484001800201d406f8011006a00e2000c011006a037c000850101c5004641d80e0801f004c0979681256a2f1c00f90970b223d6a004c04d00ee01fc01a80090132015c92587bf0022018c3b6800f00f6020c02380712921002603a805109ae01dc03f8093018e01dc004882b08d10146026807700de014c03b8059009b00d4009810f00ee01fc10c8215006201cc029808300e201440458021009a02c44528aa31a42119422e8edd310a02ac075812320f1022e415807380ea00d403b807f0126014406c406f80ea01ca031c077006a015c3df80d300c601ba03dce7d1cde0d241cb8e73068e397a035c01305e602ca032d7f524063d4a031c0d3063e01aa030c02d01d1017627399c4801301c40238083006a01fc27b84f90ece1d940038009147900ce01b803333d50016335808700ba030c00380052492143c3b184f70c5202fa02ec05d24a1015e01a807f0132492c3b180da8023492c2888011315101462b191a8809f004c99b403f80f6020c957403d9f2a0d247cd403b810e01ec930403980c2013c8c9839722d100ae2138bb8802b021c03d80ac8003021c01a80b5002a0004054809f006a13ec27c80ed00ad008e7c98f99072a3e6a00ac015000202a40119495006a00e40b8802b10be2cd201cc035005602a404b402b815200d40438605019e081c4ff4023802a0004054803501c50056070883726a24232000c035002a00040684015806a021c03280691e0e1bb403a8062800300fc01580c5006a07ac02880a10076028c10f8001002a4014801900926a20e5480540158c9600543e8808b0cfa008c89088832251008e13a9060802b005433e911d004644b200ad06326a220dc0664001806a0314028803b043e005433e935100010056062803b014600f401f802b006a41bc00a90e32002008e30a80211a41005601d8ff3006a022401f802b014200e401d8023014a0b848378795011e41248408f4f05761854a168c6b16ea246c06a896b0029029606280a1006a0552045d11d225a44bc13a900480a300d4044805b015d00ae0438035011201ec0458605076e0f2c067802b015d00fe0438035011200fc04583b7281d00fe01f8035011203bc062905c807f0b3401a808901de420c44782cd006a0224077803f22ee014480882071e0e02e42af91c701e101460438035011203bc1669177007e03140b59723014a0144078c88b22f103be01f80690a9a02ba075ccfb1a423434682900718ad039e14387db05e903967ee8fe711123f82070c03501a301d403640978a2a525404b40579532181410380d08007015c00140498092000a06fc311000503760bd800281a3034400140cfa7be000a066c2910005032615280028187068c00140bf86f2000a05eca4d000502ee15e800281730d040014025804a000a05aca53000502c65218002814f18f400140a58c5e000a046c08d000500be017800281472894001409db2fe000a04dd30500050266af48002812b4d640014093aa12000a048d49b0005023e8f6800281174c4400140878e4e000a041c7450005020635b800280ff1b14001407d8d7a000a03dc70d000501de364800280eb22a400140718bd6000a036c75b0005019e3ac800280c71d5c00140538ea2000a023c74b000500de388800280671c3c001402d8e52000a00fd2b51189003680681370ec1002e5388003810e00cc01b800305de000c09a800b05d200340298f90801b002c00183590235000e0058135001a0ba400f815f00061c5401b80bf088a011c05e81352ff6018c01680fe80c704d430286b907965f4c0888f90806f04d400f800b017e057c174800d006e11140238ec100b6020c82f81bb033e06d409d8473092656cc0e289570d7246e4ca7809c806f00dc09a800b00a70d640974037806e04d400f80bf02be0ba403d808500b61f7411a8359014e014c031813b20be425416c8a3680c70ae47c88f971f3e10fc16c82e300ea1eac1e28f8f0f120392029c82902fe3e9201bc13505d23b0475082d906b23afc05383311d9e20a476a401f817e00da001c003003d) (q (ReplayFast.packedGroup 5 0x403882ad00b6004c0138f3733d60484af999210eca030401f803b03322f341bb8eaa804f01c402d80010026010a00fc013025e000403882ad00b6021479b83091d41006e009812f000201c402d801b1e6e3e547c9830906963a8200dc013025e01c400f8013025e016c00b801b007a3e4a00fcbc700b63e4c2c9803d105a3e7200dc00100b601aa00bc05b000201c4156808500260152007c02103f9003672e807100b60014924924b24aa3aa43b68ead01820e5404e8eaa8013109c07c4003812600241b18003001a207c064400d800656e403a802d2b8e00e403e887b103e2a8a004c013001600c40018075005a00041b9880301ba08e422c40038026000c03a802d0fb20374004810715be203c1c0804a801301d401680030fb203743ee8001001200c411c400980ea00b400187d901ba000400681e30fba00240188443202d003603a805b0179002603a805b017a03fc0018075005a1f6406e800106ca057a001c0750016016c0008013007201f407f800f0036000c0978009003e04e42b185b1026e0ab400681b12a1633aa006c0010036016c01c8009001e01d441f80130016000c097801f0272158c2d882ad2762155c03c807d01fe1a2c407802d005e009c0f1810d25b60f1406e8035002e08ccbfd81670f02219c2c382b906c60b9437e90df006e0032013d02d205616ec7c4401f8126002402d80750026006c007812b178d0026001801b00ea004c01c807d01fe00c4016802f0002002410480dd006a017443382ad0056007c2138b5c803f06c439191dd13462444c9382d0801300e402480030036016c03a8013007201f407f868b006220fc405802d005e002c00480dd006a219c02e801f004e06c4391842701f249bc12985fd121a30a47174027884e00c466d83630852332a00fc42701f23454937830314250026009800b025e03fc01880750002078c21380f9102a3e2a001d335012600241b1803900fa00c40098001055a0234003969105fa000c0c3818c8007016c03a8013007201f4007801b0012000c016802f00024a4400082ad0006002c0258b0b1e96417c7f79065030e16443b0400995be002c15b805b00ea20fc01c807d0006006c00780310026203c405802d005e00041b993dd021260e40248093009607ec24580dd0012084c05b8bc7003e3d7c21382c2803f007c7a5400d9e86080c09b88f51b522664080802704fe0e240068761061a3d02013c913123624744b5933d2fea43ea00dc01b00a2016c023401b80b6011c02d807506420d8c007803900fa00c4009802d005e002c000801b0092019c049803300825d94013827d03e62c846b785d3252d) (ReplayFast.packedGroup 4 0x2c00080310021000600480030002057c016800b000e003405a80050726386a002c00500ea426a006c00b0722002c04280051d8e109c027905e8017004c0038bb300132bb400440078062002400280d1000e004c03e8005001601d407a82a9025e003a003c00102be00240098015081e001404a800b00ea00dc03680f516ce2d440d78477001a001a00ac01105a100260008005001100460028001001601d4001806d004a03d41c88044801f0e447cb400d80260072004c00300ea0092003d5b309265be2002ca51001600c40108d150042016c0008071055a001c04280050026173400680110226002400c84b7006e25744ad88e10a32051c10280cb01ae05ac9f18cd6801b01c4003805b00020ab404285cd028a23844ae9636800f004c0108b66800b004c0148013025e000403882ad00b6003c00680851cca3a840028a4b274e01a49a880070046143c04e400d801e004c097807100b6000473280051f26005479b99eb0612495400683971f35005602d8e6500e200147c98013178e164c7ce88311f49003e007801b002604bc000807100b63e5400a826b179900567ca80151d4205e41ad813101023e6200ad1a901020052007c01f000201c402d8013002e02cc1b1800e803f006c009812f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40141 : (runProg 6 (evenMask 217) (s40141,get4 s40141 0) p40141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h62 h64 h80 h88 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2772 120),Z7206,(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z4008,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,Z4947,Z1413,Z1413⟩,⟨(R u45 Z2095 45),(R (R Z5623 u62 62) u126 126),(R u45 Z2095 45),(R u45 Z2095 45)⟩⟩,⟨⟨Z152,(R u60 Z3056 60),(R (R Z7454 u16 16) u80 80),Z152⟩,⟨Z908,Z4228,Z908,Z908⟩,⟨(R u93 Z1528 93),Z5102,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2237,(R (R Z6331 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z296,Z3455,Z7582,Z296⟩,⟨(R u93 Z1082 93),Z4595,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z5245 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u45 Z2330 45),(R Z6838 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z486,Z3680,Z7797,Z486⟩,⟨(R u93 Z1287 93),Z4801,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1905 109),(R (R Z5429 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2522,(R Z7021 u64 64),Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z2871 120),(R (R Z7304 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z615,Z4068,Z615,Z615⟩,⟨(R u60 Z1429 60),Z4980,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2162,(R (R Z5696 u62 62) u126 126),Z2162,Z2162⟩⟩,⟨⟨Z182,(R u127 (R Z3259 u125 125) 127),(R (R Z7470 u16 16) u80 80),Z182⟩,⟨Z959,(R (R Z4307 u62 62) u126 126),Z959,Z959⟩,⟨(R u93 Z1590 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2253,(R (R Z6733 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z332,Z3503,Z7690,Z332⟩,⟨(R u88 Z1133 88),(R (R Z4704 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1821,(R (R Z5296 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6860,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z506,Z3722,Z506,Z506⟩,⟨Z1341,Z4828,Z1341,Z1341⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨(R u113 Z2555 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2893,(R (R Z7408 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z696,Z4134,Z696,Z696⟩,⟨(R Z1463 u124 124),(R (R Z5027 u62 62) u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2184,(R (R Z5745 u62 62) u126 126),Z2184,Z2184⟩⟩,⟨⟨(R u65 Z227 65),Z3337,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z997,Z4378,Z997,Z997⟩,⟨(R u88 Z1647 88),(R (R Z5181 u62 62) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2277,(R (R Z6782 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R Z375 u16 16),Z3572,Z7716,(R Z375 u16 16)⟩,⟨(R u88 Z1180 88),Z4754,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1837,Z5335,Z1837,Z1837⟩,⟨(R (R Z2460 u16 16) u64 64),Z6906,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z541,Z3764,Z541,Z541⟩,⟨Z1358,(R (R Z4866 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u39 Z1996 39),Z5521,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2605 113),(R Z7106 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2996 u124 124),(R (R Z7437 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z773 u80 80),(R (R Z4183 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),Z5073,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2214,(R (R Z6042 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z275,Z3395,Z7529,Z275⟩,⟨Z1025,(R (R Z4506 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1736,Z5217,Z1736,Z1736⟩,⟨(R u45 Z2302 45),Z6803,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,Z7743,(R u65 Z434 65)⟩,⟨(R u88 Z1238 88),Z4775,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1858,Z5373,Z1858,Z1858⟩,⟨(R u49 Z2505 49),Z6949,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z560,Z3830,Z560,Z560⟩,⟨Z1389,Z4921,Z1389,Z1389⟩,⟨Z2048,(R (R Z5570 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2681,(R Z7162 u64 64),Z2681,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2785 u126 126),Z7241,(R u65 Z21 65)⟩,⟨Z594,Z4015,Z594,Z594⟩,⟨(R u60 Z1417 60),Z4955,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2116 109),(R (R Z5645 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z162,(R u60 Z3066 60),(R (R Z7458 u16 16) u80 80),Z162⟩,⟨Z926,Z4254,Z926,Z926⟩,⟨(R u93 Z1534 93),Z5109,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2241,(R (R Z6343 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z300,Z3462,Z7608,Z300⟩,⟨Z1102,(R (R Z4616 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1789,(R (R Z5256 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u45 Z2336 45),Z6842,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z492,Z3690,(R Z7811 u64 64),Z492⟩,⟨Z1307,Z4806,Z1307,Z1307⟩,⟨Z1924,Z5436,Z1924,Z1924⟩,⟨(R u49 Z2526 49),Z7057,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 (R u88 Z2875 88) 120),(R Z7331 u64 64),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4095,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1433 60),Z4997,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2170,Z5711,Z2170,Z2170⟩⟩,⟨⟨Z187,(R u127 (R u120 Z3298 120) 127),(R (R Z7474 u16 16) u80 80),Z187⟩,⟨Z969,Z4318,Z969,Z969⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5142,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2257,Z6738,Z2257,Z2257⟩⟩,⟨⟨Z347,Z3527,Z7695,Z347⟩,⟨Z1140,Z4736,Z1140,Z1140⟩,⟨Z1825,Z5314,Z1825,Z1825⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6869,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z510,Z3735,Z510,Z510⟩,⟨Z1345,Z4838,Z1345,Z1345⟩,⟨Z1968,(R (R Z5479 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2574,Z7084,Z2574,Z2574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2928 113),(R (R Z7414 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z720 u80 80),Z4146,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5045 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2188,(R (R Z5777 u62 62) u126 126),Z2188,Z2188⟩⟩,⟨⟨Z244,Z3352,Z7495,Z244⟩,⟨Z1004,(R (R Z4414 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5196,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2286,(R (R Z6786 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z380,Z3578,Z7721,Z380⟩,⟨Z1190,Z4758,Z1190,Z1190⟩,⟨Z1846,Z5343,Z1846,Z1846⟩,⟨Z2469,(R (R Z6933 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z545,Z3793,Z545,Z545⟩,⟨Z1365,Z4884,Z1365,Z1365⟩,⟨(R u39 Z2002 39),Z5527,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2615 113),Z7128,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u60 Z3002 60),(R (R Z7441 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4196,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z5079,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2220,(R (R Z6294 u16 16) u80 80),Z2220,Z2220⟩⟩,⟨⟨Z283,Z3408,Z7552,Z283⟩,⟨Z1029,Z4520,Z1029,Z1029⟩,⟨Z1751,Z5225,Z1751,Z1751⟩,⟨(R u45 Z2312 45),Z6810,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z455,Z3635,(R Z7753 u64 64),Z455⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4784,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1862,(R (R Z5380 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2509 113),Z6982,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z564,Z3858,Z564,Z564⟩,⟨Z1393,Z4925,Z1393,Z1393⟩,⟨Z2069,Z5593,Z2069,Z2069⟩,⟨(R u113 Z2719 113),Z7180,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2817 120),Z7258,(R u65 Z25 65)⟩,⟨Z601,Z4027,Z601,Z601⟩,⟨Z1421,(R (R Z4964 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2145,Z5658,Z2145,Z2145⟩⟩,⟨⟨Z167,(R (R u60 Z3075 60) u64 64),(R (R Z7462 u16 16) u80 80),Z167⟩,⟨Z931,Z4270,Z931,Z931⟩,⟨(R u29 Z1555 29),Z5116,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2245 60),Z6571,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u39 Z309 39),Z3467,(R Z7617 u64 64),(R u39 Z309 39)⟩,⟨(R Z1117 u24 24),(R (R Z4666 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1812 u103 103),Z5262,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2359 109),Z6849,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z498,Z3710,Z7821,Z498⟩,⟨Z1322,Z4815,Z1322,Z1322⟩,⟨Z1940,Z5447,Z1940,Z1940⟩,⟨(R u49 Z2530 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z2880 120),(R (R Z7398 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4114 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1444,Z5006,Z1444,Z1444⟩,⟨Z2175,Z5719,Z2175,Z2175⟩⟩,⟨⟨Z191,Z3317,(R (R (R Z7478 u16 16) u64 64) u80 80),Z191⟩,⟨Z984,Z4332,Z984,Z984⟩,⟨(R (R Z1628 u24 24) u64 64),Z5150,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u60 Z2261 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z351 u103 103),Z3536,Z7701,(R Z351 u103 103)⟩,⟨Z1167,Z4740,Z1167,Z1167⟩,⟨Z1829,Z5318,Z1829,Z1829⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6874,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z519,Z3741,Z519,Z519⟩,⟨Z1350,Z4844,Z1350,Z1350⟩,⟨Z1973,Z5494,Z1973,Z1973⟩,⟨(R u49 Z2587 49),Z7091,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2946,(R (R Z7418 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z745 u16 16),Z4152,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),Z5059,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2198,(R (R Z5805 u62 62) u126 126),Z2198,Z2198⟩⟩,⟨⟨Z259,Z3359,Z7513,Z259⟩,⟨(R u88 Z1016 88),Z4426,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5201,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2292 u124 124),(R (R Z6790 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u88 Z389 88),Z3594,(R Z7731 u64 64),(R u88 Z389 88)⟩,⟨(R u88 Z1230 88),(R (R Z4766 u62 62) u126 126),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1850,Z5353,Z1850,Z1850⟩,⟨Z2478,(R (R Z6938 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z550,Z3810,Z550,Z550⟩,⟨Z1377,Z4906,Z1377,Z1377⟩,⟨(R u39 Z2032 39),Z5535,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2628,Z7138,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3037 127),(R (R Z7445 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4202,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,Z5088,Z1500,Z1500⟩,⟨Z2225,(R (R Z6311 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z288,Z3424,Z7557,Z288⟩,⟨(R u88 Z1033 88),(R (R Z4548 u62 62) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1755,Z5230,Z1755,Z1755⟩,⟨(R u109 Z2317 109),Z6815,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z471,Z3647,Z7770,Z471⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4789,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1867,Z5398,Z1867,Z1867⟩,⟨(R u113 Z2513 113),(R Z6991 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,⟨Z1402,Z4930,Z1402,Z1402⟩,⟨(R u120 Z2073 120),Z5603,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2744,(R (R Z7192 u16 16) u80 80),Z2744,Z2744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z2828 127),(R (R Z7298 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z611,Z4050,Z611,Z611⟩,⟨Z1425,Z4972,Z1425,Z1425⟩,⟨Z2157,Z5675,Z2157,Z2157⟩⟩,⟨⟨Z176,(R u127 Z3242 127),(R (R Z7466 u16 16) u80 80),Z176⟩,⟨Z936,Z4280,Z936,Z936⟩,⟨(R u29 Z1567 29),Z5122,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2249,Z6619,Z2249,Z2249⟩⟩,⟨⟨(R u39 Z320 39),Z3493,(R Z7626 u64 64),(R u39 Z320 39)⟩,⟨(R u88 Z1125 88),(R (R Z4687 u62 62) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1817 u103 103),Z5279,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2382,Z6856,Z2382,Z2382⟩⟩,⟨⟨Z502,Z3716,(R Z7831 u64 64),Z502⟩,⟨Z1333,Z4821,Z1333,Z1333⟩,⟨Z1948,Z5455,Z1948,Z1948⟩,⟨(R u113 Z2551 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 (R u88 Z2884 88) 120),(R (R Z7404 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z692 u16 16),Z4123,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1451,Z5015,Z1451,Z1451⟩,⟨Z2179,Z5733,Z2179,Z2179⟩⟩,⟨⟨(R u1 Z195 1),Z3325,(R (R Z7483 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z989,(R (R Z4363 u62 62) u126 126),Z989,Z989⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5160,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2270,Z6770,Z2270,Z2270⟩⟩,⟨⟨Z357,Z3542,Z7709,Z357⟩,⟨(R Z1173 u24 24),Z4745,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1833,Z5328,Z1833,Z1833⟩,⟨(R Z2456 u64 64),Z6890,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z531,Z3760,Z531,Z531⟩,⟨Z1354,Z4852,Z1354,Z1354⟩,⟨(R u39 Z1983 39),Z5511,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2591 49),Z7099,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2992,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z750,Z4163,Z750,Z750⟩,⟨(R u29 Z1477 29),Z5066,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2210,(R (R Z5845 u62 62) u126 126),Z2210,Z2210⟩⟩,⟨⟨Z264,Z3375,Z7519,Z264⟩,⟨(R u88 Z1020 88),(R (R Z4462 u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1723,Z5209,Z1723,Z1723⟩,⟨(R u45 Z2298 45),Z6795,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u88 Z398 88),Z3615,Z7738,(R u88 Z398 88)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4771,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1854,Z5364,Z1854,Z1854⟩,⟨(R Z2485 u80 80),(R (R Z6942 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z556,Z3818,Z556,Z556⟩,⟨Z1383,Z4911,Z1383,Z1383⟩,⟨(R u39 Z2039 39),(R (R Z5549 u62 62) u126 126),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2666 120),(R Z7151 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3044 127),(R (R Z7450 u16 16) u80 80),Z141⟩,⟨Z901,Z4215,Z901,Z901⟩,⟨(R u29 Z1505 29),Z5093,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2232,(R (R Z6322 u16 16) u80 80),Z2232,Z2232⟩⟩,⟨⟨Z292,Z3439,(R Z7565 u64 64),Z292⟩,⟨(R u29 Z1044 29),(R (R Z4582 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5237,Z1760,Z1760⟩,⟨(R u109 Z2322 109),Z6831,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z478,Z3660,Z7779,Z478⟩,⟨(R u29 Z1261 29),Z4794,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1871,(R (R Z5410 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u113 Z2517 113),Z7009,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z579,Z3975,Z579,Z579⟩,⟨Z1409,Z4939,Z1409,Z1409⟩,⟨(R Z2078 u103 103),Z5612,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7197 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z2773 120),Z7238,(R u1 Z18 1)⟩,⟨(R Z590 u16 16),Z4009,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,(R (R Z4950 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u45 Z2096 45),(R (R Z5636 u62 62) u126 126),(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨Z158,(R u60 Z3060 60),(R (R Z7455 u16 16) u80 80),Z158⟩,⟨Z920,(R (R Z4246 u62 62) u126 126),Z920,Z920⟩,⟨(R u93 Z1529 93),Z5103,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2238,(R (R Z6338 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z297,Z3456,(R Z7587 u64 64),Z297⟩,⟨(R u93 Z1083 93),Z4599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),Z5247,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2331 45),Z6839,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z488,Z3684,Z7798,Z488⟩,⟨(R u93 Z1292 93),Z4802,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1906 109),Z5431,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2523 49),(R Z7030 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z2872 120),(R (R Z7305 u16 16) u80 80),Z35⟩,⟨(R Z616 u80 80),Z4070,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1430,Z4981,Z1430,Z1430⟩,⟨Z2164,(R (R Z5700 u62 62) u126 126),Z2164,Z2164⟩⟩,⟨⟨Z184,(R u127 (R Z3260 u125 125) 127),(R (R Z7471 u16 16) u80 80),Z184⟩,⟨Z960,(R (R Z4308 u62 62) u126 126),Z960,Z960⟩,⟨(R u93 Z1591 93),Z5138,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u60 Z2254 60),Z6734,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z334,Z3505,Z7691,Z334⟩,⟨(R u88 Z1134 88),Z4733,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1822,Z5298,Z1822,Z1822⟩,⟨(R u45 Z2395 45),(R Z6862 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z507,Z3724,Z507,Z507⟩,⟨Z1342,Z4829,Z1342,Z1342⟩,⟨Z1961,Z5468,Z1961,Z1961⟩,⟨(R u113 Z2556 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2895 49),(R (R Z7409 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z714,Z4136,Z714,Z714⟩,⟨(R Z1464 u124 124),Z5036,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2185,Z5754,Z2185,Z2185⟩⟩,⟨⟨(R u65 Z232 65),Z3339,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z998,Z4380,Z998,Z998⟩,⟨(R u88 Z1650 88),(R (R Z5185 u62 62) u126 126),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2279,(R (R Z6783 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3574,(R Z7717 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1181 88),Z4755,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1838,(R (R Z5338 u62 62) u126 126),Z1838,Z1838⟩,⟨(R (R Z2461 u16 16) u64 64),Z6907,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z542,Z3765,Z542,Z542⟩,⟨Z1359,Z4869,Z1359,Z1359⟩,⟨(R u39 Z1998 39),Z5522,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2612 113),Z7120,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2997 u126 126),(R (R Z7438 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z774 u80 80),(R (R Z4184 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z5075,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2217,(R (R Z6043 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z277,Z3397,Z7532,Z277⟩,⟨(R u88 Z1026 88),(R (R Z4507 u62 62) u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1737,(R (R Z5220 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u45 Z2303 45),(R Z6805 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3620,Z7745,(R u65 Z441 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4777,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1859,Z5375,Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z6961,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z561,Z3841,Z561,Z561⟩,⟨Z1390,Z4922,Z1390,Z1390⟩,⟨(R Z2056 u56 56),(R (R Z5575 u62 62) u126 126),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u49 Z2682 49),(R Z7166 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2787,Z7242,(R u65 Z22 65)⟩,⟨Z595,Z4016,Z595,Z595⟩,⟨Z1418,Z4957,Z1418,Z1418⟩,⟨(R u109 Z2122 109),Z5653,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z164,(R u60 Z3067 60),(R (R Z7459 u16 16) u80 80),Z164⟩,⟨Z927,Z4256,Z927,Z927⟩,⟨(R Z1552 u126 126),Z5110,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2242,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z303,Z3463,Z7609,Z303⟩,⟨Z1113,Z4651,Z1113,Z1113⟩,⟨Z1799,Z5258,Z1799,Z1799⟩,⟨(R u45 Z2338 45),Z6845,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z495,Z3691,(R Z7814 u64 64),Z495⟩,⟨Z1315,(R (R Z4811 u62 62) u126 126),Z1315,Z1315⟩,⟨Z1931,Z5438,Z1931,Z1931⟩,⟨(R u49 Z2527 49),(R Z7067 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 (R u88 Z2876 88) 120),Z7344,(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4096,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,(R (R Z5000 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2171,Z5712,Z2171,Z2171⟩⟩,⟨⟨Z188,(R u127 (R u120 Z3299 120) 127),(R (R Z7475 u16 16) u80 80),Z188⟩,⟨Z970,Z4322,Z970,Z970⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5143,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u60 Z2258 60),Z6741,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z348 u103 103),Z3528,Z7697,(R Z348 u103 103)⟩,⟨Z1146,Z4737,Z1146,Z1146⟩,⟨Z1826,Z5315,Z1826,Z1826⟩,⟨(R u109 Z2412 109),Z6870,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z511,Z3737,Z511,Z511⟩,⟨Z1347,Z4839,Z1347,Z1347⟩,⟨Z1969,Z5488,Z1969,Z1969⟩,⟨(R u49 Z2576 49),Z7086,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2933 113),(R (R Z7415 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z721 u80 80),Z4148,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5049 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,(R (R Z5781 u62 62) u126 126),Z2189,Z2189⟩⟩,⟨⟨Z247,Z3353,Z7496,Z247⟩,⟨Z1005,(R (R Z4415 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5197,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2289 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u88 Z382 88),Z3579,(R Z7722 u64 64),(R u88 Z382 88)⟩,⟨Z1193,Z4759,Z1193,Z1193⟩,⟨Z1847,Z5347,Z1847,Z1847⟩,⟨Z2472,(R (R Z6935 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z546,Z3794,Z546,Z546⟩,⟨Z1368,(R (R Z4887 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u39 Z2003 39),(R (R Z5530 u62 62) u126 126),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2616 113),Z7130,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z3007 60),(R (R Z7442 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4198,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5081,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2222,(R (R Z6295 u16 16) u80 80),Z2222,Z2222⟩⟩,⟨⟨Z284,Z3413,Z7553,Z284⟩,⟨Z1030,(R (R Z4545 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1752,Z5226,Z1752,Z1752⟩,⟨(R u109 Z2313 109),Z6811,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z459,Z3639,(R Z7758 u64 64),Z459⟩,⟨(R u88 Z1244 88),Z4786,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1863,Z5383,Z1863,Z1863⟩,⟨(R u113 Z2510 113),Z6984,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨Z1394,Z4926,Z1394,Z1394⟩,⟨(R u120 Z2070 120),(R (R Z5596 u62 62) u126 126),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2720 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u120 Z2818 120) 127),(R (R Z7293 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z605,(R (R Z4042 u62 62) u126 126),Z605,Z605⟩,⟨(R u60 Z1422 60),Z4968,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2150,(R (R Z5661 u62 62) u126 126),Z2150,Z2150⟩⟩,⟨⟨Z172,(R (R u60 Z3077 60) u64 64),(R (R Z7463 u16 16) u80 80),Z172⟩,⟨Z932,Z4274,Z932,Z932⟩,⟨(R u29 Z1556 29),Z5117,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2246,Z6575,Z2246,Z2246⟩⟩,⟨⟨(R u39 Z310 39),Z3488,Z7618,(R u39 Z310 39)⟩,⟨(R Z1119 u24 24),(R (R Z4667 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1813 u103 103),Z5263,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2360 109),Z6850,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z499,Z3712,(R Z7822 u64 64),Z499⟩,⟨Z1327,Z4816,Z1327,Z1327⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨(R u49 Z2531 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 (R u88 Z2881 88) 120),(R (R Z7400 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4115 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,(R (R Z5010 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2176,Z5720,Z2176,Z2176⟩⟩,⟨⟨Z192,Z3319,(R (R Z7479 u16 16) u80 80),Z192⟩,⟨Z985,Z4334,Z985,Z985⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5155 u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u60 Z2262 60),Z6756,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R Z352 u103 103),Z3538,Z7702,(R Z352 u103 103)⟩,⟨(R Z1169 u24 24),Z4741,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1830,Z5320,Z1830,Z1830⟩,⟨Z2435,(R Z6877 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,⟨Z1351,(R (R Z4847 u62 62) u126 126),Z1351,Z1351⟩,⟨Z1974,(R (R Z5497 u62 62) u126 126),Z1974,Z1974⟩,⟨(R u49 Z2588 49),(R Z7094 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2956,(R (R Z7419 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z746 u16 16),Z4154,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),Z5060,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2199,(R (R Z5809 u62 62) u126 126),Z2199,Z2199⟩⟩,⟨⟨Z261,Z3361,Z7515,Z261⟩,⟨Z1017,Z4434,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5203,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2293 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u88 Z391 88),Z3595,Z7733,(R u88 Z391 88)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4768,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1851,Z5358,Z1851,Z1851⟩,⟨Z2482,(R (R Z6939 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z551,Z3813,Z551,Z551⟩,⟨Z1380,Z4907,Z1380,Z1380⟩,⟨(R u39 Z2034 39),Z5536,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u60 Z2648 60),Z7139,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3038 127),(R (R Z7446 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z894,Z4206,Z894,Z894⟩,⟨(R u29 Z1501 29),Z5089,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2229,(R (R Z6314 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z289,Z3427,(R Z7560 u64 64),Z289⟩,⟨(R u88 Z1034 88),Z4555,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1756,(R (R Z5233 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u109 Z2318 109),(R Z6817 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z472,Z3649,Z7773,Z472⟩,⟨(R u88 Z1248 88),Z4790,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1868,(R (R Z5401 u62 62) u126 126),Z1868,Z1868⟩,⟨(R u113 Z2514 113),Z6994,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z573,Z3868,Z573,Z573⟩,⟨Z1406,Z4932,Z1406,Z1406⟩,⟨Z2074,(R (R Z5606 u62 62) u126 126),Z2074,Z2074⟩,⟨Z2753,(R (R Z7193 u16 16) u80 80),Z2753,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u120 Z2867 120),(R (R Z7299 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z612 u80 80),Z4051,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1426 60),Z4974,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2158,(R (R Z5678 u62 62) u126 126),Z2158,Z2158⟩⟩,⟨⟨Z178,(R u127 Z3243 127),(R (R (R Z7467 u16 16) u64 64) u80 80),Z178⟩,⟨Z941,Z4290,Z941,Z941⟩,⟨(R u93 Z1580 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u60 Z2250 60),(R Z6627 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z328,Z3495,(R Z7629 u64 64),Z328⟩,⟨Z1127,(R (R Z4688 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨(R u45 Z2383 45),Z6857,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z503,Z3718,Z7840,Z503⟩,⟨Z1335,(R (R Z4824 u62 62) u126 126),Z1335,Z1335⟩,⟨Z1951,Z5457,Z1951,Z1951⟩,⟨(R u113 Z2552 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 (R u88 Z2885 88) 120),(R (R Z7405 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z693 u16 16),Z4124,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1453,(R (R Z5019 u62 62) u126 126),Z1453,Z1453⟩,⟨Z2180,(R (R Z5736 u62 62) u126 126),Z2180,Z2180⟩⟩,⟨⟨Z218,Z3327,(R (R Z7484 u16 16) u80 80),Z218⟩,⟨Z991,(R (R Z4364 u62 62) u126 126),Z991,Z991⟩,⟨(R u88 Z1637 88),(R (R Z5163 u62 62) u126 126),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2272,Z6771,Z2272,Z2272⟩⟩,⟨⟨Z360,Z3543,(R Z7711 u64 64),Z360⟩,⟨(R u88 Z1175 88),(R (R Z4749 u62 62) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1834,Z5329,Z1834,Z1834⟩,⟨(R Z2457 u16 16),Z6893,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z534,Z3761,Z534,Z534⟩,⟨Z1355,(R (R Z4857 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u39 Z1984 39),Z5515,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2602 113),Z7101,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2993 u124 124) u126 126),(R (R Z7434 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z768,Z4166,Z768,Z768⟩,⟨(R u29 Z1483 29),Z5067,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2211,(R (R Z5855 u62 62) u126 126),Z2211,Z2211⟩⟩,⟨⟨Z267,Z3378,(R Z7521 u64 64),Z267⟩,⟨(R u88 Z1021 88),(R (R Z4463 u62 62) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1733,Z5211,Z1733,Z1733⟩,⟨(R u45 Z2299 45),Z6799,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z401 u80 80),Z3616,(R Z7740 u64 64),(R Z401 u80 80)⟩,⟨(R u88 Z1235 88),Z4772,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1855,Z5367,Z1855,Z1855⟩,⟨(R Z2486 u80 80),(R (R Z6943 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z557,Z3820,Z557,Z557⟩,⟨Z1384,Z4912,Z1384,Z1384⟩,⟨Z2041,Z5554,Z2041,Z2041⟩,⟨(R u120 Z2667 120),Z7152,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨Z146,(R Z3049 u124 124),(R (R Z7451 u16 16) u80 80),Z146⟩,⟨Z904,Z4216,Z904,Z904⟩,⟨(R u29 Z1506 29),Z5095,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2234,(R (R Z6323 u16 16) u80 80),Z2234,Z2234⟩⟩,⟨⟨Z293,Z3451,Z7578,Z293⟩,⟨(R u93 Z1070 93),(R (R Z4583 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,Z5238,Z1761,Z1761⟩,⟨(R u109 Z2326 109),Z6832,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z479,Z3672,(R Z7781 u64 64),Z479⟩,⟨(R u29 Z1266 29),(R (R Z4797 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5418,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2518 113),Z7010,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z580,Z3979,Z580,Z580⟩,⟨Z1410,Z4940,Z1410,Z1410⟩,⟨Z2083,(R (R Z5615 u62 62) u126 126),Z2083,Z2083⟩,⟨(R u120 Z2763 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2776 120),Z7239,(R u65 Z19 65)⟩,⟨(R Z591 u16 16),Z4011,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1415,Z4952,Z1415,Z1415⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z159,(R u60 Z3061 60),(R (R Z7456 u16 16) u80 80),Z159⟩,⟨Z923,(R (R Z4247 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1531 93),Z5104,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2239,(R (R Z6341 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z298,Z3458,Z7606,Z298⟩,⟨Z1091,(R (R Z4614 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u39 Z1782 39),Z5249,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 Z2333 45),Z6840,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z489,Z3686,(R Z7802 u64 64),Z489⟩,⟨(R u93 Z1293 93),Z4803,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z1917 109),Z5432,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2524 49),(R Z7033 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 (R u88 Z2873 88) 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),Z4086,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1431 60),(R (R Z4989 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2165,Z5708,Z2165,Z2165⟩⟩,⟨⟨Z185,(R u127 (R Z3261 u125 125) 127),(R (R Z7472 u16 16) u80 80),Z185⟩,⟨Z962,Z4314,Z962,Z962⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5139,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2255,Z6735,Z2255,Z2255⟩⟩,⟨⟨Z340,Z3506,Z7692,Z340⟩,⟨(R u88 Z1135 88),Z4734,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1823,(R (R Z5301 u62 62) u126 126),Z1823,Z1823⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6863,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z508,Z3726,Z508,Z508⟩,⟨Z1343,Z4831,Z1343,Z1343⟩,⟨Z1962,(R (R Z5471 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2557 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2916,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R Z718 u80 80),Z4138,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5040 u62 62) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2186,(R (R Z5759 u62 62) u126 126),Z2186,Z2186⟩⟩,⟨⟨(R u65 Z233 65),Z3341,Z7490,(R u65 Z233 65)⟩,⟨Z999,Z4400,Z999,Z999⟩,⟨(R Z1655 u80 80),Z5193,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2281,(R (R Z6784 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3575,Z7718,(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1184 88),Z4756,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1840,Z5341,Z1840,Z1840⟩,⟨Z2466,Z6908,Z2466,Z2466⟩⟩,⟨⟨Z543,Z3767,Z543,Z543⟩,⟨Z1360,Z4871,Z1360,Z1360⟩,⟨(R u39 Z1999 39),Z5523,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2613 113),Z7122,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2998 u124 124) u126 126),(R (R Z7439 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z776,Z4192,Z776,Z776⟩,⟨(R u93 Z1489 93),Z5077,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2218,(R (R Z6110 u16 16) u80 80),Z2218,Z2218⟩⟩,⟨⟨Z281,Z3399,Z7533,Z281⟩,⟨(R u88 Z1027 88),(R (R Z4508 u62 62) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1749,Z5223,Z1749,Z1749⟩,⟨(R u45 Z2306 45),Z6807,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3632,Z7748,(R u65 Z446 65)⟩,⟨(R u88 Z1241 88),Z4779,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1860,Z5376,Z1860,Z1860⟩,⟨(R u113 Z2507 113),Z6962,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z562,Z3854,Z562,Z562⟩,⟨Z1391,Z4923,Z1391,Z1391⟩,⟨Z2067,(R (R Z5579 u62 62) u126 126),Z2067,Z2067⟩,⟨(R u113 Z2713 113),(R Z7169 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2809 u56 56) u63 63),Z7243,(R u65 Z23 65)⟩,⟨Z599,Z4021,Z599,Z599⟩,⟨Z1419,Z4959,Z1419,Z1419⟩,⟨Z2133,Z5654,Z2133,Z2133⟩⟩,⟨⟨Z165,(R u60 Z3068 60),(R (R (R Z7460 u16 16) u64 64) u80 80),Z165⟩,⟨Z929,Z4258,Z929,Z929⟩,⟨Z1553,(R (R Z5113 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2243,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2243,Z2243⟩⟩,⟨⟨Z306,Z3464,(R Z7611 u64 64),Z306⟩,⟨Z1114,Z4652,Z1114,Z1114⟩,⟨Z1800,Z5259,Z1800,Z1800⟩,⟨(R u109 Z2356 109),(R Z6847 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z496,Z3707,(R Z7816 u64 64),Z496⟩,⟨Z1316,Z4813,Z1316,Z1316⟩,⟨Z1936,(R (R Z5441 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u49 Z2528 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z2878 120),Z7345,(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4099,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1441,Z5003,Z1441,Z1441⟩,⟨Z2173,(R (R Z5715 u62 62) u126 126),Z2173,Z2173⟩⟩,⟨⟨Z189,(R u127 Z3300 127),(R (R Z7476 u16 16) u80 80),Z189⟩,⟨Z979,Z4326,Z979,Z979⟩,⟨Z1606,(R (R Z5146 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u60 Z2259 60),Z6742,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z349 u103 103),Z3531,Z7698,(R Z349 u103 103)⟩,⟨Z1148,Z4738,Z1148,Z1148⟩,⟨Z1827,Z5316,Z1827,Z1827⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6871,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z512,Z3738,Z512,Z512⟩,⟨Z1348,Z4840,Z1348,Z1348⟩,⟨Z1971,Z5489,Z1971,Z1971⟩,⟨(R u49 Z2578 49),Z7089,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨Z87,(R u113 Z2934 113),(R (R Z7416 u16 16) u80 80),Z87⟩,⟨Z722,Z4150,Z722,Z722⟩,⟨(R u29 Z1471 29),Z5057,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2191,(R (R Z5800 u62 62) u126 126),Z2191,Z2191⟩⟩,⟨⟨Z249,Z3355,Z7498,Z249⟩,⟨Z1009,(R (R Z4416 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5198,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2290,(R (R Z6788 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨Z383,Z3589,(R Z7726 u64 64),Z383⟩,⟨Z1200,Z4761,Z1200,Z1200⟩,⟨Z1848,(R (R Z5350 u62 62) u126 126),Z1848,Z1848⟩,⟨Z2473,(R (R Z6936 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z547,Z3799,Z547,Z547⟩,⟨Z1369,(R (R Z4892 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2030,Z5532,Z2030,Z2030⟩,⟨(R u113 Z2617 113),Z7131,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z3009 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4199,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z5083,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2223,(R (R Z6306 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z286,Z3417,Z7554,Z286⟩,⟨Z1031,(R (R Z4546 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1753,Z5228,Z1753,Z1753⟩,⟨(R u109 Z2314 109),Z6812,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z465,Z3642,(R Z7767 u64 64),Z465⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4787,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1865,Z5385,Z1865,Z1865⟩,⟨(R u113 Z2511 113),Z6986,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z567,Z3861,Z567,Z567⟩,⟨Z1395,Z4927,Z1395,Z1395⟩,⟨Z2071,Z5599,Z2071,Z2071⟩,⟨(R Z2731 u125 125),(R (R Z7189 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2820 120),(R (R Z7294 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z606,(R (R Z4043 u62 62) u126 126),Z606,Z606⟩,⟨(R u60 Z1423 60),Z4969,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2151,(R (R Z5670 u62 62) u126 126),Z2151,Z2151⟩⟩,⟨⟨Z174,(R u45 (R u29 Z3124 29) 45),(R (R Z7464 u16 16) u80 80),Z174⟩,⟨Z933,Z4275,Z933,Z933⟩,⟨(R u29 Z1564 29),Z5118,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2247,Z6615,Z2247,Z2247⟩⟩,⟨⟨(R u39 Z315 39),Z3489,Z7620,(R u39 Z315 39)⟩,⟨(R u88 Z1122 88),(R (R Z4668 u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1814 u103 103),(R (R Z5266 u62 62) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2362 109),Z6853,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z500,Z3713,Z7827,Z500⟩,⟨Z1329,Z4817,Z1329,Z1329⟩,⟨Z1945,(R (R Z5452 u62 62) u126 126),Z1945,Z1945⟩,⟨(R u49 Z2532 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 (R u88 Z2882 88) 120),(R (R Z7402 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4116 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1447,Z5012,Z1447,Z1447⟩,⟨Z2177,(R (R Z5723 u62 62) u126 126),Z2177,Z2177⟩⟩,⟨⟨Z193,Z3320,(R (R Z7480 u16 16) u80 80),Z193⟩,⟨Z986,Z4336,Z986,Z986⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5158,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2264,(R (R Z6764 u16 16) u80 80),Z2264,Z2264⟩⟩,⟨⟨Z353,Z3539,Z7706,Z353⟩,⟨(R Z1170 u24 24),Z4742,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1831,Z5322,Z1831,Z1831⟩,⟨Z2440,(R Z6880 u64 64),Z2440,Z2440⟩⟩,⟨⟨Z525,Z3758,Z525,Z525⟩,⟨Z1352,Z4849,Z1352,Z1352⟩,⟨Z1975,(R (R Z5501 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u49 Z2589 49),Z7096,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u60 Z2962 60),(R (R Z7420 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z747 u16 16),Z4155,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1475 29),Z5062,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2204,Z5838,Z2204,Z2204⟩⟩,⟨⟨Z262,Z3372,Z7516,Z262⟩,⟨Z1018,Z4442,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5206 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2294 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z392,Z3613,Z7734,Z392⟩,⟨(R u88 Z1232 88),Z4769,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1852,(R (R Z5361 u62 62) u126 126),Z1852,Z1852⟩,⟨(R Z2483 u80 80),(R (R Z6940 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z554,Z3814,Z554,Z554⟩,⟨Z1381,Z4908,Z1381,Z1381⟩,⟨(R u39 Z2035 39),Z5537,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2651 u56 56),(R Z7144 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3042 127),(R (R Z7447 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z895,Z4210,Z895,Z895⟩,⟨(R u29 Z1502 29),Z5091,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2230,(R (R Z6315 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z290,Z3432,Z7562,Z290⟩,⟨Z1039,Z4556,Z1039,Z1039⟩,⟨Z1757,Z5235,Z1757,Z1757⟩,⟨(R u109 Z2319 109),Z6829,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z475,Z3651,(R Z7775 u64 64),Z475⟩,⟨Z1254,Z4792,Z1254,Z1254⟩,⟨Z1869,Z5403,Z1869,Z1869⟩,⟨(R u113 Z2515 113),Z6995,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,⟨Z1407,(R (R Z4935 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u120 Z2075 120),Z5610,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7195 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2868 120),(R (R Z7300 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z613 u80 80),Z4056,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1427,(R (R Z4977 u62 62) u126 126),Z1427,Z1427⟩,⟨Z2159,(R (R Z5691 u62 62) u126 126),Z2159,Z2159⟩⟩,⟨⟨Z180,(R u127 Z3244 127),(R (R Z7468 u16 16) u80 80),Z180⟩,⟨Z953,Z4294,Z953,Z953⟩,⟨(R u93 Z1582 93),Z5127,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2251,(R (R Z6716 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z329,Z3498,Z7688,Z329⟩,⟨Z1131,(R (R Z4702 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1819,(R (R Z5283 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6858,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z504,Z3719,(R Z7841 u64 64),Z504⟩,⟨Z1336,Z4826,Z1336,Z1336⟩,⟨Z1954,Z5459,Z1954,Z1954⟩,⟨(R u113 Z2553 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 (R u88 Z2886 88) 120),(R (R Z7406 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z694 u16 16),Z4126,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1461 u124 124),Z5022,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2182,Z5738,Z2182,Z2182⟩⟩,⟨⟨(R u65 Z221 65),Z3333,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z992,Z4370,Z992,Z992⟩,⟨(R u88 Z1641 88),Z5172,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2273,(R (R Z6779 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z366,Z3564,Z7712,Z366⟩,⟨(R u88 Z1177 88),Z4751,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1835,Z5330,Z1835,Z1835⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6900 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z536,Z3762,Z536,Z536⟩,⟨Z1356,Z4859,Z1356,Z1356⟩,⟨(R u39 Z1987 39),Z5516,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2603 113),Z7102,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2994 u124 124) u126 126),(R (R Z7435 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z771 u80 80),Z4167,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),Z5068,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2212,Z5958,Z2212,Z2212⟩⟩,⟨⟨Z269,Z3392,Z7522,Z269⟩,⟨(R u88 Z1022 88),(R (R Z4464 u62 62) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1734,Z5213,Z1734,Z1734⟩,⟨(R u45 Z2300 45),Z6800,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3617,Z7741,(R u1 Z408 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4773,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1856,Z5368,Z1856,Z1856⟩,⟨(R Z2487 u80 80),(R (R Z6944 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z558,Z3823,Z558,Z558⟩,⟨Z1385,Z4914,Z1385,Z1385⟩,⟨Z2043,(R (R Z5557 u62 62) u126 126),Z2043,Z2043⟩,⟨(R u120 Z2673 120),(R Z7157 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨Z147,(R u60 Z3054 60),(R (R (R Z7452 u16 16) u64 64) u80 80),Z147⟩,⟨Z906,Z4218,Z906,Z906⟩,⟨(R u29 Z1508 29),Z5097,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2235,(R (R Z6326 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z294,Z3452,Z7580,Z294⟩,⟨(R u93 Z1076 93),(R (R Z4584 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5240,Z1762,Z1762⟩,⟨(R (R u109 Z2328 109) u125 125),Z6833,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z480,Z3674,(R Z7793 u64 64),Z480⟩,⟨(R u93 Z1281 93),Z4799,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5422,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2519 113),(R Z7015 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z581,Z3983,Z581,Z581⟩,⟨Z1411,Z4941,Z1411,Z1411⟩,⟨(R u45 Z2084 45),Z5618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2764 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z2779,Z7240,(R u65 Z20 65)⟩,⟨Z593,Z4012,Z593,Z593⟩,⟨Z1416,Z4953,Z1416,Z1416⟩,⟨(R u109 Z2115 109),(R (R Z5641 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z160,(R u60 Z3062 60),(R (R Z7457 u16 16) u80 80),Z160⟩,⟨Z924,(R (R Z4248 u62 62) u126 126),Z924,Z924⟩,⟨(R u93 Z1532 93),Z5106,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2240,(R (R Z6342 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z299,Z3460,Z7607,Z299⟩,⟨Z1095,(R (R Z4615 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u39 Z1783 39),Z5253,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u45 Z2334 45),Z6841,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z491,Z3688,Z7804,Z491⟩,⟨Z1304,Z4804,Z1304,Z1304⟩,⟨(R Z1920 u103 103),Z5434,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z2874 120),Z7323,(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4094,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1432 60),Z4991,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2166,Z5710,Z2166,Z2166⟩⟩,⟨⟨Z186,(R u127 (R Z3263 u125 125) 127),(R (R (R Z7473 u16 16) u64 64) u80 80),Z186⟩,⟨Z967,Z4316,Z967,Z967⟩,⟨(R u93 Z1593 93),Z5141,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u60 Z2256 60),Z6737,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z343,Z3512,Z7694,Z343⟩,⟨(R u88 Z1137 88),Z4735,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1824,(R (R Z5305 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u109 Z2409 109),(R Z6868 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z509,Z3733,Z509,Z509⟩,⟨Z1344,(R (R Z4836 u62 62) u126 126),Z1344,Z1344⟩,⟨Z1963,Z5476,Z1963,Z1963⟩,⟨(R u113 Z2558 113),Z7082,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2921 113),(R (R Z7412 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z719 u80 80),Z4142,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5042,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2187,(R (R Z5772 u62 62) u126 126),Z2187,Z2187⟩⟩,⟨⟨(R u65 Z239 65),Z3351,Z7494,(R u65 Z239 65)⟩,⟨Z1003,(R (R Z4413 u62 62) u126 126),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5194,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2283,(R (R Z6785 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3577,Z7720,(R (R Z379 u16 16) u24 24)⟩,⟨Z1187,Z4757,Z1187,Z1187⟩,⟨Z1845,Z5342,Z1845,Z1845⟩,⟨Z2467,(R (R Z6932 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z544,Z3773,Z544,Z544⟩,⟨Z1362,(R (R Z4874 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u39 Z2001 39),Z5526,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2614 113),(R Z7127 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2999,(R (R Z7440 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4194,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z5078,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2219,(R (R Z6234 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨Z282,Z3401,Z7546,Z282⟩,⟨(R u88 Z1028 88),Z4518,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1750,Z5224,Z1750,Z1750⟩,⟨(R u45 Z2307 45),Z6809,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3633,Z7749,(R u65 Z447 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4782 u62 62) u126 126),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1861,Z5377,Z1861,Z1861⟩,⟨(R u113 Z2508 113),Z6963,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z563,Z3856,Z563,Z563⟩,⟨Z1392,Z4924,Z1392,Z1392⟩,⟨(R u120 Z2068 120),Z5587,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2714 113),(R Z7171 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u120 Z2815 120) 127),Z7245,(R u65 Z24 65)⟩,⟨Z600,Z4023,Z600,Z600⟩,⟨(R u60 Z1420 60),Z4961,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2136,Z5656,Z2136,Z2136⟩⟩,⟨⟨Z166,(R u60 Z3072 60),(R (R Z7461 u16 16) u80 80),Z166⟩,⟨Z930,Z4260,Z930,Z930⟩,⟨(R u29 Z1554 29),Z5115,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2244,Z6555,Z2244,Z2244⟩⟩,⟨⟨Z308,Z3465,Z7612,Z308⟩,⟨(R Z1116 u24 24),(R (R Z4665 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1811,Z5261,Z1811,Z1811⟩,⟨(R u109 Z2357 109),Z6848,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z497,Z3708,Z7820,Z497⟩,⟨Z1321,Z4814,Z1321,Z1321⟩,⟨Z1937,Z5443,Z1937,Z1937⟩,⟨(R u49 Z2529 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 (R u88 Z2879 88) 120),Z7374,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4104,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5005,Z1442,Z1442⟩,⟨Z2174,Z5718,Z2174,Z2174⟩⟩,⟨⟨Z190,(R u120 Z3310 120),(R (R Z7477 u16 16) u80 80),Z190⟩,⟨Z983,Z4328,Z983,Z983⟩,⟨(R (R Z1627 u16 16) u24 24),Z5148,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2260,Z6743,Z2260,Z2260⟩⟩,⟨⟨(R Z350 u103 103),Z3533,Z7699,(R Z350 u103 103)⟩,⟨Z1161,Z4739,Z1161,Z1161⟩,⟨Z1828,Z5317,Z1828,Z1828⟩,⟨(R u109 Z2421 109),(R Z6873 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z518,Z3739,Z518,Z518⟩,⟨Z1349,Z4842,Z1349,Z1349⟩,⟨Z1972,(R (R Z5492 u62 62) u126 126),Z1972,Z1972⟩,⟨(R u49 Z2579 49),Z7090,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨Z88,(R Z2942 u125 125),(R (R Z7417 u16 16) u80 80),Z88⟩,⟨Z724,Z4151,Z724,Z724⟩,⟨(R u29 Z1472 29),Z5058,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2197,Z5802,Z2197,Z2197⟩⟩,⟨⟨Z255,Z3357,(R Z7500 u64 64),Z255⟩,⟨(R Z1015 u24 24),Z4422,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5199,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2291 u124 124),(R (R Z6789 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u88 Z385 88),Z3591,Z7730,(R u88 Z385 88)⟩,⟨(R u88 Z1228 88),Z4763,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1849,Z5352,Z1849,Z1849⟩,⟨Z2475,(R (R Z6937 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z548,Z3800,Z548,Z548⟩,⟨Z1370,(R (R Z4896 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u39 Z2031 39),Z5533,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2626,Z7137,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3025 u63 63),(R (R Z7444 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4200,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5086 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2224,(R (R Z6310 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z287,Z3422,(R Z7556 u64 64),Z287⟩,⟨(R u88 Z1032 88),(R (R Z4547 u62 62) u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1754,Z5229,Z1754,Z1754⟩,⟨(R u109 Z2315 109),Z6813,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z470,Z3644,Z7769,Z470⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4788,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1866,(R (R Z5388 u62 62) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2512 113),Z6987,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z568,Z3864,Z568,Z568⟩,⟨Z1396,Z4928,Z1396,Z1396⟩,⟨(R u120 Z2072 120),Z5602,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2734,(R (R Z7191 u16 16) u80 80),Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R u120 Z2822 120) 127),(R (R Z7296 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z607,(R (R Z4044 u62 62) u126 126),Z607,Z607⟩,⟨Z1424,Z4970,Z1424,Z1424⟩,⟨Z2152,Z5674,Z2152,Z2152⟩⟩,⟨⟨Z175,(R u45 (R u29 Z3125 29) 45),(R (R Z7465 u16 16) u80 80),Z175⟩,⟨Z934,Z4278,Z934,Z934⟩,⟨(R u29 Z1565 29),Z5120,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2248 60),Z6617,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u39 Z318 39),Z3491,(R Z7622 u64 64),(R u39 Z318 39)⟩,⟨(R u88 Z1124 88),(R (R Z4686 u62 62) u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1815,(R (R Z5275 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u109 Z2364 109),(R Z6855 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z501,Z3715,Z7830,Z501⟩,⟨Z1330,Z4819,Z1330,Z1330⟩,⟨Z1946,Z5454,Z1946,Z1946⟩,⟨(R u113 Z2550 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z2883 120),(R (R Z7403 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z671,Z4122,Z671,Z671⟩,⟨Z1450,Z5014,Z1450,Z1450⟩,⟨Z2178,Z5732,Z2178,Z2178⟩⟩,⟨⟨Z194,Z3323,(R (R Z7481 u16 16) u80 80),Z194⟩,⟨Z988,(R (R Z4362 u62 62) u126 126),Z988,Z988⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5159,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2269,Z6766,Z2269,Z2269⟩⟩,⟨⟨Z354,Z3540,Z7707,Z354⟩,⟨(R Z1172 u24 24),Z4744,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1832,(R (R Z5325 u62 62) u126 126),Z1832,Z1832⟩,⟨Z2446,(R (R Z6886 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z530,Z3759,Z530,Z530⟩,⟨Z1353,Z4850,Z1353,Z1353⟩,⟨Z1976,Z5510,Z1976,Z1976⟩,⟨(R u49 Z2590 49),Z7098,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2982,(R (R Z7421 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z748 u16 16),Z4162,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1476 29),Z5064,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2209,(R (R Z5841 u62 62) u126 126),Z2209,Z2209⟩⟩,⟨⟨Z263,Z3373,Z7518,Z263⟩,⟨Z1019,Z4446,Z1019,Z1019⟩,⟨Z1712,Z5208,Z1712,Z1712⟩,⟨(R u45 Z2297 45),Z6793,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u88 Z395 88),Z3614,Z7735,(R u88 Z395 88)⟩,⟨(R u88 Z1233 88),Z4770,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1853,Z5363,Z1853,Z1853⟩,⟨(R Z2484 u80 80),(R (R Z6941 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z555,Z3816,Z555,Z555⟩,⟨Z1382,Z4910,Z1382,Z1382⟩,⟨(R u39 Z2037 39),(R (R Z5540 u62 62) u126 126),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2660 120),Z7149,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3043 127),(R (R Z7448 u16 16) u80 80),Z139⟩,⟨Z900,Z4212,Z900,Z900⟩,⟨(R u29 Z1503 29),Z5092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2231,(R (R Z6318 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z291,Z3434,(R Z7563 u64 64),Z291⟩,⟨Z1042,Z4567,Z1042,Z1042⟩,⟨Z1759,Z5236,Z1759,Z1759⟩,⟨(R u109 Z2321 109),Z6830,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z476,Z3656,Z7776,Z476⟩,⟨(R u29 Z1255 29),Z4793,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1870,(R (R Z5406 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2516 113),Z7003,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z575,Z3881,Z575,Z575⟩,⟨Z1408,Z4938,Z1408,Z1408⟩,⟨(R u120 Z2076 120),Z5611,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2757 u56 56),(R (R Z7196 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 (R u88 Z2870 88) 120),(R (R Z7301 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z614 u80 80),Z4062,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1428 60),Z4979,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2160,Z5693,Z2160,Z2160⟩⟩,⟨⟨Z181,(R u127 (R Z3258 u125 125) 127),(R (R Z7469 u16 16) u80 80),Z181⟩,⟨Z954,(R (R Z4306 u62 62) u126 126),Z954,Z954⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5129,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u60 Z2252 60),Z6720,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z331,Z3500,Z7689,Z331⟩,⟨(R u88 Z1132 88),(R (R Z4703 u62 62) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1820,Z5292,Z1820,Z1820⟩,⟨(R u45 Z2386 45),Z6859,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z505,Z3721,(R Z7845 u64 64),Z505⟩,⟨Z1337,Z4827,Z1337,Z1337⟩,⟨Z1956,(R (R Z5462 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2554 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z2887 120),(R (R Z7407 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z695 u16 16),Z4128,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1462 u124 124),Z5023,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2183,(R (R Z5741 u62 62) u126 126),Z2183,Z2183⟩⟩,⟨⟨(R u65 Z226 65),Z3335,(R (R Z7486 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z993,Z4376,Z993,Z993⟩,⟨(R u88 Z1643 88),(R (R Z5176 u62 62) u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2275,(R (R Z6780 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3566,Z7715,(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1179 88),Z4753,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1836,Z5333,Z1836,Z1836⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6902 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z539,Z3763,Z539,Z539⟩,⟨Z1357,Z4861,Z1357,Z1357⟩,⟨(R u39 Z1990 39),(R (R Z5519 u62 62) u126 126),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2604 113),Z7103,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2995 u124 124) u126 126),(R (R Z7436 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z772 u80 80),(R (R Z4182 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2213,(R (R Z5970 u16 16) u80 80),Z2213,Z2213⟩⟩,⟨⟨Z270,Z3393,Z7525,Z270⟩,⟨Z1023,Z4487,Z1023,Z1023⟩,⟨Z1735,Z5215,Z1735,Z1735⟩,⟨(R u45 Z2301 45),Z6801,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z429,Z3618,Z7742,Z429⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4774,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1857,(R (R Z5371 u62 62) u126 126),Z1857,Z1857⟩,⟨(R u49 Z2500 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z559,Z3825,Z559,Z559⟩,⟨Z1388,(R (R Z4919 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2045,Z5566,Z2045,Z2045⟩,⟨(R Z2678 u124 124),Z7158,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨Z148,(R u60 Z3055 60),(R (R Z7453 u16 16) u80 80),Z148⟩,⟨Z907,Z4227,Z907,Z907⟩,⟨(R u93 Z1527 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2236,(R (R Z6330 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨Z295,Z3454,Z7581,Z295⟩,⟨(R u93 Z1077 93),Z4594,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5242,Z1763,Z1763⟩,⟨Z2329,Z6834,Z2329,Z2329⟩⟩,⟨⟨Z483,Z3675,(R Z7795 u64 64),Z483⟩,⟨(R u93 Z1286 93),Z4800,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5426,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2521 113),Z7017,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z585,Z3995,Z585,Z585⟩,⟨Z1412,Z4942,Z1412,Z1412⟩,⟨(R u45 Z2089 45),Z5620,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2770,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40141 ok40141)
