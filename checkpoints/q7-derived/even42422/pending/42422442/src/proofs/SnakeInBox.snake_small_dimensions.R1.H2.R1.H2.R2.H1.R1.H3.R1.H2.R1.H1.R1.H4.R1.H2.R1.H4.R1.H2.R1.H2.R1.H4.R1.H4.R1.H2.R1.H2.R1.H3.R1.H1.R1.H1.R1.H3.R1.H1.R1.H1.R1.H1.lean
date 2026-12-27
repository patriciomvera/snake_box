import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 85221278613512) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 107762072190996) (lf 110514274869385) (lf 110514274869385)) (lf 15503777959)) (node (node (lf 110512261111941) (lf 95668115193886) (lf 110512261111941) (lf 110512261111941)) (node (lf 12282388627) (lf 1044925283906158628) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 108864805060676) (lf 62127843385361) (lf 62127843385361)) (lf 1144046262788374702)) (node (node (lf 1225023080250851340) (lf 117661166649416) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953542185) (lf 1130538759688732742) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 1098986069003206724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7852597337)) (node (node (lf 14966579351) (lf 8855301941074556616748) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 1071931485487497224) (lf 17114325151) (lf 17114325151)) (lf 17114587351) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 1130504670935449612) (lf 11745468587) (lf 11745468587)) (node (lf 876619) (lf 127553416003606) (lf 876619) (lf 876619)) (lf 8855486620552901755048)) (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 16845832248) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 15972810832) (lf 64327403610133) (lf 64327403610133)) (lf 132507124990184)) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751533025017898) (lf 1130533264412213352) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123159866687700) (lf 1098997064119550032) (lf 123159866687700) (lf 123159866687700)) (lf 14093884496544365527102)) (node (node (lf 10773348927599102173188) (lf 9371846805035894243374) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953868503918762827780) (lf 9395896332) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1594336947366314084) (lf 3522863))) (node (node (node (lf 1006706695) (lf 95667175669776) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 1130512367651176462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629901) (lf 107763145932836) (lf 130306960629901) (lf 130306960629901)) (lf 13429734148749317144652)) (node (node (lf 112711552835717) (lf 100067235512366) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508531) (lf 16846323828) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206549) (lf 7305793459875714990136) (lf 134705007206549) (lf 134705007206549)) (lf 134706416615636)) (node (node (lf 30238650327047) (lf 6420241649148895789096) (lf 30238650327047) (lf 30238650327047)) (node (lf 9224227824150015983770) (lf 6125057697579801018376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1827019) (lf 3219847)) (node (node (lf 30239724216359) (lf 9371846809433940754486) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 91268994875406) (lf 127008023060679) (lf 127008023060679)) (lf 7852564517) (lf 3178821))) (node (node (node (lf 11208417415) (lf 94567664025616) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 1130511268676403222) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879407022094) (lf 11140726822) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 7584211051)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968418967) (lf 138001863278660) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 8560262128882793775160) (lf 119311441748167) (lf 119311441748167)) (lf 140204310323415)) (node (node (lf 963870386419851398) (lf 109962437656616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523358271) (lf 7231952413996934955016) (lf 8523358271) (lf 8523358271)) (lf 14832804045) (lf 3408145)) (node (node (lf 1035927981128999046) (lf 8855392030659290234956) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535120453641) (lf 8560172033800502018062) (lf 44535120453641) (lf 44535120453641)) (lf 7047274567) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 1044920334828765192) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 129752305074196) (lf 128107668906181) (lf 128107668906181)) (lf 7584161865)) (node (node (lf 7379454313395251101828) (lf 109961766567966) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1482805) (lf 1130504672680280102) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 130855037943876) (lf 5839167571) (lf 5839167571)) (lf 62129856946281)) (node (node (lf 9731956877) (lf 139651399532616) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719541) (lf 127553751547984) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 9003056050843736145988) (lf 5973401685) (lf 5973401685)) (lf 1693418338862825560)) (node (node (lf 12953313425) (lf 9371846803936382615596) (lf 12953313425) (lf 12953313425)) (node (lf 1441187619047702584) (lf 9002983960264349253640) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 53332555800657) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 137998105182220) (lf 15772016811) (lf 15772016811)) (node (lf 128656552321162) (lf 828744800177422358) (lf 128656552321162) (lf 128656552321162)) (lf 7449976939)) (node (node (lf 3020038157) (lf 131952670539816) (lf 3020038157) (lf 3020038157)) (node (lf 134702591025301) (lf 16845946950) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 129756868477016) (lf 119311307530389) (lf 119311307530389)) (lf 16443662547)) (node (node (lf 5704687637) (lf 1966192) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 1099009161364930670) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 1108013059601662032) (lf 778333) (lf 778333)) (lf 17114718399)) (node (node (lf 99517145063557) (lf 7527091336166825705524) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 7969822179145682452492) (lf 125907840344261) (lf 125907840344261)) (lf 1925351) (lf 3424567))) (node (node (node (lf 1543626759) (lf 109960827043856) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 1130485979774369812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 127554355527716) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 130307900154029)) (node (node (lf 918828891447050372) (lf 116559910174766) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633159703) (lf 101165472284728) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 9002893914660080746552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1103514964915290292)) (node (node (lf 10256777044238822162438) (lf 8855220874082240544808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532541) (lf 91268592222216) (lf 532541) (lf 532541)) (lf 2056403) (lf 3350935)) (node (node (lf 100617059377319) (lf 9371909859828724056118) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200129735) (lf 9530114062) (lf 126458200129735) (lf 126458200129735)) (lf 15638241477) (lf 3293509))) (node (node (node (lf 1122313) (lf 7379517363785671557136) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 1130522263792844822) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448785) (lf 134151559610406) (lf 5436448785) (lf 5436448785)) (lf 8523751535)) (node (node (lf 96217938911367) (lf 131953610063926) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 1130534361507938372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 8781695115361749106744) (lf 119311441649815) (lf 119311441649815)) (lf 1144050111280365782)) (node (node (lf 1269899) (lf 116559507521576) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 8560117987306438590472) (lf 4228243487) (lf 4228243487)) (lf 794719) (lf 3195157)) (node (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 9076689875064563744782) (lf 48933703852101) (lf 48933703852101)) (lf 7986798663) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 698136016963354636) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874296258756) (lf 882786896194338836) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132506789404841)) (node (node (lf 1006739467) (lf 123155906297886) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 137999850012710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 127556637229126) (lf 14295916691) (lf 14295916691)) (lf 13577312605488510992464)) (node (node (lf 1204243) (lf 1671244) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 135250333057104) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 1107994367903793222) (lf 6510288981) (lf 6510288981)) (lf 1693417238545760312)) (node (node (lf 12886196368) (lf 139649520484396) (lf 12886196368) (lf 12886196368)) (node (lf 12953575609) (lf 78074720927756) (lf 12953575609) (lf 12953575609)) (lf 1585320401457348688) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1107970729880502284) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 891795194960723990) (lf 59928820162573) (lf 59928820162573)) (lf 16040943819)) (node (node (lf 5167751181) (lf 100067101294636) (lf 5167751181) (lf 5167751181)) (node (lf 134702322458773) (lf 16846094424) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237829) (lf 129757942218856) (lf 121510599237829) (lf 121510599237829)) (lf 16309182643)) (node (node (lf 98966046916740) (lf 92369580261406) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 1130538762775740532) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 9076843038133824847960) (lf 1007711) (lf 1007711)) (lf 17114603713)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964864197) (lf 972854491232206860) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1876069) (lf 3350935))) (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 1130533258775068692) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 135250937036836) (lf 5436399631) (lf 5436399631)) (lf 130307497500845)) (node (node (lf 3154255887) (lf 100067638165556) (lf 3154255887) (lf 3154255887)) (node (lf 93696104703966975552176150) (lf 1071957876786708536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 8781541992974418231352) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 100615985488007) (lf 7822230227550390878248) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 107761266884616) (lf 12953559221) (lf 12953559221)) (lf 9224371956932425629850) (lf 3547567)) (node (node (lf 127005875314855) (lf 109964048269376) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200121478) (lf 7305739393590442262542) (lf 126458200121478) (lf 126458200121478)) (lf 15906676901) (lf 3260743))) (node (node (node (lf 9740205152082650513412) (lf 8855337954478412857360) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 1130534358420930582) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096337) (lf 108863999754296) (lf 7584096337) (lf 7584096337)) (lf 132507192090799)) (node (node (lf 783713206245908618) (lf 112163071557696) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 138001997496390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 9076897063737167347768) (lf 135804116164759) (lf 135804116164759)) (lf 1144050110474928310)) (node (node (lf 156136825651212) (lf 7527082324569524437036) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953575599) (lf 7969876220142187741192) (lf 12953575599) (lf 12953575599)) (lf 8523604055) (lf 3391773)) (node (node (lf 57727112241161) (lf 139652339056726) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 8560262105793049591822) (lf 48933166948361) (lf 48933166948361)) (lf 16577798375) (lf 3391835)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962452104) (lf 738675560435449868) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296258696) (lf 101165136543766) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 128108474212521)) (node (node (lf 11476787339) (lf 95668786282536) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 1130534359494672422) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 135253218738246) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507192107241)) (node (node (lf 14161191059) (lf 1736788) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 1071975468972752984) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 8781695123058330501190) (lf 123709622509781) (lf 123709622509781)) (lf 2056427)) (node (node (lf 15033958544) (lf 100067235512366) (lf 15033958544) (lf 15033958544)) (node (lf 1581245) (lf 90169349013516) (lf 1581245) (lf 1581245)) (lf 1843421) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 10403037198) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 91270471270436) (lf 130305886871693) (lf 130305886871693)) (lf 1941613)) (node (node (lf 112711552835723) (lf 117659287601196) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 16846258284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 130857722298476) (lf 119311307415701) (lf 119311307415701)) (lf 7852564533)) (node (node (lf 116560313360516) (lf 109961766567966) (lf 116560313360516) (lf 116560313360516)) (node (lf 2056371) (lf 6789041405042750504968) (lf 2056371) (lf 2056371)) (lf 1810635) (lf 17047486656)) (node (node (lf 1026915284316102788) (lf 7896107283534492270646) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1026937276964839556) (lf 7305586271203111387150) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7047258149) (lf 3473729))) (node (node (node (lf 13355786375) (lf 7379454313390888255504) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 1130494776001740822) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449665551) (lf 9076870031144286797860) (lf 7449665551) (lf 7449665551)) (lf 1080994218401956012)) (node (node (lf 3154370575) (lf 123157382692916) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 1130538758749208632) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 1062950674377605176) (lf 65426781003799) (lf 65426781003799)) (lf 69826975031351)) (node (node (lf 819742003734659206) (lf 9371765736944066543656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 127552476479496) (lf 1564735) (lf 1564735)) (lf 761941) (lf 3293449)) (node (node (lf 127005338427527) (lf 8855355999663247949896) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 8781478919489890746382) (lf 57729259987013) (lf 57729259987013)) (lf 9003074085041038983332) (lf 3457359))) (node (node (node (lf 110510650499207) (lf 123154966773776) (lf 110510650499207) (lf 110510650499207)) (node (lf 3691421747) (lf 11007123492) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 129754720993336) (lf 62128917192781) (lf 62128917192781)) (lf 140203773452463)) (node (node (lf 9346855575561) (lf 1572928) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 1130531063107223622) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 9076689904751377694788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986913337)) (node (node (lf 1288081174635470862) (lf 7379517379178834346028) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292319) (lf 8560181037701221892104) (lf 12819292319) (lf 12819292319)) (lf 8523603999) (lf 3522845)) (node (node (lf 57728185999369) (lf 16845438984) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 9003056021156922195982) (lf 57729796874249) (lf 57729796874249)) (lf 16040911047) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 137997836746760) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 9932767252) (lf 128107668906183) (lf 128107668906183)) (lf 9076870068535266164902)) (node (node (lf 110512261177481) (lf 98966650126366) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308953267) (lf 1130538757407031332) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 13153992772) (lf 62128917192721) (lf 62128917192721)) (lf 1144046262788341934)) (node (node (lf 1225023080250851336) (lf 123158724870216) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362543157) (lf 118757658394704) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1107993268392165444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852597305)) (node (node (lf 12819095695) (lf 105564659515436) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 1098953083654373384) (lf 1581121) (lf 1581121)) (lf 14967038111) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 882790748511567884) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 130851950936086) (lf 15772262603) (lf 15772262603)) (lf 1049465172316979368)) (node (node (lf 3020005387) (lf 112161460944936) (lf 3020005387) (lf 3020005387)) (node (lf 134702859493557) (lf 13154607172) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 16375513168) (lf 64327135043605) (lf 64327135043605)) (lf 7986913395)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 1130534363923857512) (lf 1564861) (lf 1564861)) (node (lf 119311374647496) (lf 1108004263508508752) (lf 119311374647496) (lf 119311374647496)) (lf 115457101795695841518534718)) (node (node (lf 99517413531813) (lf 8855355985369596788782) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512800755716) (lf 118756651761676) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1892581) (lf 3391797))) (node (node (node (lf 1543577607) (lf 98965710602256) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 137998239399950) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 108862657576996) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13429720636300764741676)) (node (node (lf 774698310208405636) (lf 105564793733166) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 16510050422) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 882806687403638840) (lf 134704470204565) (lf 134704470204565)) (lf 134706416615604)) (node (node (lf 47830836371463) (lf 7084324435803647606824) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 90169080578056) (lf 1548349) (lf 1548349)) (lf 2056415) (lf 3260675)) (node (node (lf 10847144907794660253702) (lf 116560447045686) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118210990497927) (lf 101164599672846) (lf 118210990497927) (lf 118210990497927)) (lf 6778560549) (lf 3195205))) (node (node (node (lf 13355901063) (lf 7527082309176361648144) (lf 13355901063) (lf 13355901063)) (node (lf 105015105872015) (lf 891797948437413910) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879004368910) (lf 118758396592166) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 62129856929839)) (node (node (lf 96216999387271) (lf 109963377180726) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015642742935) (lf 972885282054144068) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 9002983986652628320312) (lf 119311441748119) (lf 119311441748119)) (lf 140204310323383)) (node (node (lf 7896026205551422750854) (lf 9371846801737359360040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 7305739390291907379208) (lf 4228309039) (lf 4228309039)) (lf 123160135106764) (lf 3457297)) (node (node (lf 1035927981531652230) (lf 116561923440716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 891790796914212878) (lf 57730333745223) (lf 57730333745223)) (lf 7047274535) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 1130531058946473992) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 130851816718356) (lf 119310502109321) (lf 119310502109321)) (lf 7584161833)) (node (node (lf 900812293645844612) (lf 112160789856286) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638464533) (lf 891803996086911014) (lf 31339638464533) (lf 31339638464533)) (node (lf 12470512451469814947858) (lf 134153572876356) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 62129856946257)) (node (node (lf 9731956873) (lf 116561923440716) (lf 9731956873) (lf 9731956873)) (node (lf 101717107974313) (lf 138004279394384) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288983) (lf 972886377069412422) (lf 6510288983) (lf 6510288983)) (lf 1693418338862825528)) (node (node (lf 15100797073) (lf 112161729380396) (lf 15100797073) (lf 15100797073)) (node (lf 175926223028284) (lf 9076770936559321677832) (lf 175926223028284) (lf 175926223028284)) (lf 12986944728738600517712) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 972862741059141644) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 7969822184643240591382) (lf 1679437) (lf 1679437)) (lf 16040960235)) (node (node (lf 5167521805) (lf 1376296) (lf 5167521805) (lf 5167521805)) (node (lf 103915996881045) (lf 1269840) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 130856380121176) (lf 134704470319301) (lf 134704470319301)) (lf 16443662515)) (node (node (lf 10182981059645083369476) (lf 2080894) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 1108016360619688046) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 1108016358136594512) (lf 761939) (lf 761939)) (lf 9408965512754617893054)) (node (node (lf 125906229469349) (lf 7896026217641687826484) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 8560117989505461846028) (lf 112713432342661) (lf 112713432342661)) (lf 1990887) (lf 3506487))) (node (node (node (lf 2617368583) (lf 112159850332176) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 10403086356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 129753378816036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057823949)) (node (node (lf 918828891648401540) (lf 117659421818926) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93694038668630720082395158) (lf 138001057972280) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 9076680890955053170744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134705476960436)) (node (node (lf 100615985488019) (lf 95668786282536) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 6789149491433807593480) (lf 4094074925) (lf 4094074925)) (lf 1728667) (lf 3449251)) (node (node (lf 96218610196615) (lf 9371954895824997842998) (lf 96218610196615) (lf 96218610196615)) (node (lf 117661167575174) (lf 118756785979406) (lf 117661167575174) (lf 117661167575174)) (lf 15638241445) (lf 3342661))) (node (node (node (lf 9740061023700435124228) (lf 100065222246416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 855780147877691534) (lf 1044920335768289302) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223433) (lf 8560118003799113007142) (lf 6510223433) (lf 6510223433)) (lf 69826572574767)) (node (node (lf 6420178585566483398790) (lf 1490998) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925158) (lf 1130537660042870852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 9003056044246666379320) (lf 135804250415255) (lf 135804250415255)) (lf 1144050111280365750)) (node (node (lf 156134677839884) (lf 117659019165736) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341871) (lf 9076626821371245559816) (lf 8523341871) (lf 8523341871)) (lf 8523620447) (lf 3277077)) (node (node (lf 57727112241189) (lf 139652204838996) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 972855590743834638) (lf 57729796874309) (lf 57729796874309)) (lf 7986798631) (lf 3211609)))) (node (node (node (node (lf 80273610948740) (lf 3342701) (lf 80273610948740) (lf 80273610948740)) (node (lf 1044928033423917192) (lf 698139315498287116) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 972888033719779464) (lf 9076897043945958047764) (lf 972888033719779464) (lf 972888033719779464)) (lf 128108608430249)) (node (node (lf 9597722763) (lf 1294366) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 1044926383417786406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 129755660517446) (lf 16309215443) (lf 16309215443)) (lf 1657386792662171728)) (node (node (lf 1543675923) (lf 139651667968076) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897448) (lf 138005219033168) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973385289) (lf 8560262136579375169606) (lf 5973385289) (lf 5973385289)) (lf 1040507)) (node (node (lf 15033680016) (lf 6715425586424339398702) (lf 15033680016) (lf 15033680016)) (node (lf 1581247) (lf 6789041407241773760524) (lf 1581247) (lf 1581247)) (lf 1585320401457315920) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 1130538755796418572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 972859988790345750) (lf 59928551661581) (lf 59928551661581)) (lf 16040943787)) (node (node (lf 81000834017446539126980612) (lf 105564659515436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 15570526312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007239381) (lf 130857453863016) (lf 134705007239381) (lf 134705007239381)) (lf 9224480056519836713138)) (node (node (lf 116558232961156) (lf 94568603549726) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056383) (lf 76974940848136) (lf 2056383) (lf 2056383)) (node (lf 12765696389844770111562) (lf 9076897081329353392216) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 16175079617)) (node (node (lf 125906229436549) (lf 123157382692916) (lf 125906229436549) (lf 125906229436549)) (node (lf 954875284611965060) (lf 8560262104693537964044) (lf 954875284611965060) (lf 954875284611965060)) (lf 7315726437) (lf 3375425))) (node (node (node (lf 9597689991) (lf 1179664) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 1130534358286712852) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449747471) (lf 8560118002699601379364) (lf 7449747471) (lf 7449747471)) (lf 1080994218402152652)) (node (node (lf 2080497675) (lf 105565196386356) (lf 2080497675) (lf 2080497675)) (node (lf 93696104730989123407757334) (lf 1130534360702631992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 9076689898154307928120) (lf 65426915254343) (lf 65426915254343)) (lf 7986798679)) (node (node (lf 118208171532423) (lf 98967321215016) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 108860778528776) (lf 12953559213) (lf 12953559213)) (lf 6510321749) (lf 3178761)) (node (node (lf 127004935774343) (lf 116561118134336) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 828740402130911246) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 3293511))) (node (node (node (lf 9740205152083120300038) (lf 109960827043856) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664227982) (lf 1130538756467507222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223377) (lf 12348686392) (lf 6510223377) (lf 6510223377)) (lf 132507192058031)) (node (node (lf 783713206245908614) (lf 116561118134336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653868811560468630) (lf 972886381565771846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 891820483728162884) (lf 135804653068487) (lf 135804653068487)) (lf 9372058511608756486326)) (node (node (lf 1302559) (lf 7822230229749414133804) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8560172030501967134728) (lf 12953575583) (lf 12953575583)) (lf 6376054815) (lf 3440925)) (node (node (lf 31338833158153) (lf 738675560167014408) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 8781623034677966864398) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 747682759690207244) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 108861718052886) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132506789159081)) (node (node (lf 13624270987) (lf 98967321215016) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 1107976778201088038) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 14496235600) (lf 1744981) (lf 1744981)) (lf 16175194349)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 1130534362850115672) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 9076843028238220197958) (lf 119311441764553) (lf 119311441764553)) (lf 2089087)) (node (node (lf 1351717) (lf 9371765740242601426990) (lf 1351717) (lf 1351717)) (node (lf 1581241) (lf 101164465455116) (lf 1581241) (lf 1581241)) (lf 1843417) (lf 3359023))) (node (node (node (lf 13221798021) (lf 86871082516496) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 16845488142) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 6789149506826970382372) (lf 130306960629957) (lf 130306960629957)) (lf 62129722712141)) (node (node (lf 95117487743109) (lf 131952938975276) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 15973179502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 135255768875116) (lf 134704738771093) (lf 134704738771093)) (lf 7852433461)) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 639585919246123016) (lf 1400987) (lf 1400987)) (lf 2056413) (lf 139654084690112)) (node (node (lf 1026919682362613892) (lf 8265042165009354391606) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 7969669057857863204878) (lf 1630279) (lf 1630279)) (lf 7315693637) (lf 3506497))) (node (node (node (lf 10134610055) (lf 7527028265980833103888) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 10403102742) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879407054918) (lf 101166210285606) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1067481769849749676)) (node (node (lf 81604190059559036492267526) (lf 131953475846196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669463) (lf 891820488761327684) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1071957873766563896) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421719)) (node (node (lf 963857191810515078) (lf 7527172394363048755240) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 129751499767816) (lf 4362592311) (lf 4362592311)) (lf 761933) (lf 3326217)) (node (node (lf 819750800968704134) (lf 112163608428616) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 40136939708425) (lf 9002839848374808018958) (lf 40136939708425) (lf 40136939708425)) (lf 1892455) (lf 3539279))) (node (node (node (lf 110512261111943) (lf 139647641436176) (lf 110512261111943) (lf 110512261111943)) (node (lf 12282405043) (lf 16845668388) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 130854232637496) (lf 53331750395921) (lf 53331750395921)) (lf 1144046262788374758)) (node (node (lf 44531361898509) (lf 139650862661696) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558569) (lf 1071965573368102982) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 972885277557784644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986815065)) (node (node (lf 10551960982613777367054) (lf 8855256905078282829868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 9076689871766028861448) (lf 17114325175) (lf 17114325175)) (lf 15101321431) (lf 3359007)) (node (node (lf 101716168335525) (lf 828747552714588168) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 675621313334919188) (lf 57730333745161) (lf 57730333745161)) (lf 16040911015) (lf 3473761))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3342691) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104447402121) (lf 972862740790706184) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 118757188632596) (lf 119310502125705) (lf 119310502125705)) (lf 1908841)) (node (node (lf 756683911430455428) (lf 100066161770526) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16308920467) (lf 11141341222) (lf 16308920467) (lf 16308920467)) (node (lf 101553901350691461164236816) (lf 118760409858116) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1144045712696983726)) (node (node (lf 1225023080250834952) (lf 131954818023496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3825639465) (lf 118755510911056) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 8560262135479863541828) (lf 1777753) (lf 1777753)) (lf 7852466233)) (node (node (lf 14966579343) (lf 7527172396562072010796) (lf 14966579343) (lf 14966579343)) (node (lf 1441187619047702584) (lf 1107960283043332104) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 17114587295) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 891797947766325260) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 135249997512726) (lf 13758980235) (lf 13758980235)) (lf 1080992019110232232)) (node (node (lf 5167489035) (lf 116559507521576) (lf 5167489035) (lf 5167489035)) (node (lf 101716973625493) (lf 16845930564) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 16509747280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986896979)) (node (node (lf 3556941843) (lf 131956428636256) (lf 3556941843) (lf 3556941843)) (node (lf 1548467) (lf 1108013062084804712) (lf 1548467) (lf 1548467)) (node (lf 123159866687688) (lf 1071984262045827152) (lf 123159866687688) (lf 123159866687688)) (lf 17114783983)) (node (node (lf 95119098552453) (lf 8855401021365870575662) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910847266820) (lf 130851279847436) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1925349) (lf 3424565))) (node (node (node (lf 2617319431) (lf 100065222246416) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 972862741193359374) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 11006509092) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507057873101)) (node (node (lf 918813498284261508) (lf 109962840309806) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424767508519) (lf 16846340214) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 7969876246530466807864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416484532)) (node (node (lf 47832447049751) (lf 94569274638376) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 6789140484234552836104) (lf 4362575925) (lf 4362575925)) (lf 1826971) (lf 3293443)) (node (node (lf 10847144912192706764806) (lf 8265105215404137693238) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127007083520135) (lf 107761669537806) (lf 127007083520135) (lf 127007083520135)) (lf 15906709733) (lf 3227973))) (node (node (node (lf 13356032135) (lf 7822230214356251344912) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 85222218137622) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 127554489745446) (lf 6510223437) (lf 6510223437)) (lf 7584211047)) (node (node (lf 96217938927759) (lf 117659958689846) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322663) (lf 1130522266879852612) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 9076770962947600744504) (lf 122610110881943) (lf 122610110881943)) (lf 140204310192311)) (node (node (lf 1302683) (lf 7822338313941447966760) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 828737103596027912) (lf 4228309023) (lf 4228309023)) (lf 1826911) (lf 3490065)) (node (node (lf 1384489) (lf 131955086458956) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 7969885230639977381902) (lf 48933166964745) (lf 48933166964745)) (lf 7449927751) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 1098963530357309448) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 135249863294996) (lf 128106595131529) (lf 128106595131529)) (lf 108807456308923179341512744)) (node (node (lf 900812294115631238) (lf 116558836432926) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64325255864357) (lf 1130512369261789222) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 13288210502) (lf 14430150867) (lf 14430150867)) (lf 62129856913489)) (node (node (lf 9731940489) (lf 117661435084876) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719529) (lf 130852286480464) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401673) (lf 1044943972181082182) (lf 5973401673) (lf 5973401673)) (lf 1693418338862694456)) (node (node (lf 15101075615) (lf 9371909854331165917228) (lf 15101075615) (lf 15101075615)) (node (lf 175926223028280) (lf 9003056017858387312648) (lf 175926223028280) (lf 175926223028280)) (lf 12986944728738600517712) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 1044920335097200652) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928820162629) (lf 9076626829067826954262) (lf 59928820162629) (lf 59928820162629)) (lf 15906726091)) (node (node (lf 3020005381) (lf 139649252048936) (lf 3020005381) (lf 3020005381)) (node (lf 134702859460773) (lf 2056272) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 134154915053656) (lf 117112149942421) (lf 117112149942421)) (lf 16577880275)) (node (node (lf 117110136283283) (lf 6346436652957855711262) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1130538762373087342) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 8781695132953935151192) (lf 761931) (lf 761931)) (lf 17114734817)) (node (node (lf 125905424130181) (lf 105565196386356) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 9002839847275296391180) (lf 125908377247941) (lf 125908377247941)) (lf 1990891) (lf 3359035))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 16845537300) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 130852890460196) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507057823917)) (node (node (lf 1171471) (lf 1425454) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 1130522266074546232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 891813886658396216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 118208171532435) (lf 7379508369780556333096) (lf 118208171532435) (lf 118208171532435)) (node (lf 499765) (lf 8560036922513145774088) (lf 499765) (lf 499765)) (lf 2056395) (lf 3482023)) (node (node (lf 127005338443943) (lf 139650191573046) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457260597382) (lf 127552879132686) (lf 126457260597382) (lf 126457260597382)) (lf 16443613413) (lf 3162439))) (node (node (node (lf 9740205138888510980100) (lf 9371765723749927010320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260774) (lf 1130533258909286422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965257) (lf 1071947978161913894) (lf 7583965257) (lf 7583965257)) (lf 7584210991)) (node (node (lf 711647915559436422) (lf 139650191573046) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925142) (lf 1130538759554515012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 9076843020541638803512) (lf 135804116164807) (lf 135804116164807)) (lf 1144050111280234678)) (node (node (lf 156136825323532) (lf 9372026945722454507560) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523341855) (lf 7305793433487435923464) (lf 8523341855) (lf 8523341855)) (lf 6510338079) (lf 3277079)) (node (node (lf 31338833174537) (lf 9371954913417183887446) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 1044913185855504398) (lf 44535120437257) (lf 44535120437257)) (lf 6912794663) (lf 3277145)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 1130484879725854732) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044945627757707400) (lf 90170020102166) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132506789388489)) (node (node (lf 11476770955) (lf 139648580960286) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1130533259983028262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 130855172161606) (lf 14430134419) (lf 14430134419)) (lf 1657386792662138960)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (node (lf 105565532881064) (lf 1044953871208480856) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510288969) (lf 8781623065464292442182) (lf 6510288969) (lf 6510288969)) (lf 2089211)) (node (node (lf 15033958558) (lf 7084369475098456277038) (lf 15033958558) (lf 15033958558)) (node (lf 12953559225) (lf 7231790286609372577804) (lf 12953559225) (lf 12953559225)) (lf 1585320401323098192) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 738675560569667598) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 1071939182068891670) (lf 130305886871749) (lf 130305886871749)) (lf 15772246187)) (node (node (lf 95117487743115) (lf 112161729380396) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 16846225512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 134155988795496) (lf 121510599237781) (lf 121510599237781)) (lf 2007157)) (node (node (lf 116560313360530) (lf 7379517371482252951582) (lf 116560313360530) (lf 116560313360530)) (node (lf 1466539) (lf 6789032397843495747592) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 9076897090125446414440) (lf 1827037) (lf 1827037)) (lf 17047617760)) (node (node (lf 810742502202318980) (lf 139650057355316) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1026932878649892996) (lf 9002983962463372509196) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7852597349) (lf 3408193))) (node (node (node (lf 10134560903) (lf 139647641436176) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 1130538756333289492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5033746447) (lf 8560262117887677497380) (lf 5033746447) (lf 5033746447)) (lf 1080994218402152620)) (node (node (lf 25840603750407) (lf 116560312827956) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015777091735) (lf 1130537659237564472) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 972878680488017976) (lf 48934106488855) (lf 48934106488855)) (lf 7986798647)) (node (node (lf 118209782210711) (lf 7379517376979811090472) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 9127460872) (lf 12685058221) (lf 12685058221)) (lf 6510321741) (lf 3211529)) (node (node (lf 100617059360903) (lf 139650862661696) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 7969822180245194080270) (lf 44535120453701) (lf 44535120453701)) (lf 16443547813) (lf 3342663))) (node (node (node (lf 9740205152083120300036) (lf 9371846788543219826704) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781505959233624260750) (lf 747687708499165220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 118759604551736) (lf 7583965201) (lf 7583965201)) (lf 140203907735727)) (node (node (lf 783713206178758790) (lf 117660629778496) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 1130522267014070342) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 7969885260326791331908) (lf 122609976533143) (lf 122609976533143)) (lf 7986913385)) (node (node (lf 1288081172555022350) (lf 8855247897879028072492) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114341567) (lf 891787498379329544) (lf 17114341567) (lf 17114341567)) (lf 1040479) (lf 3473693)) (node (node (lf 57728185999397) (lf 747682759421771784) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333810761) (lf 9002983963562884136974) (lf 57730333810761) (lf 57730333810761)) (lf 15638257831) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 10403020812) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 10066984982) (lf 1663051) (lf 1663051)) (lf 1080992019110461640)) (node (node (lf 13624500363) (lf 100066832859176) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 1130538757541249062) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 15570108496) (lf 64327403610181) (lf 64327403610181)) (lf 16175194345)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 1130537661385048152) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1044953867785797712) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529118)) (node (node (lf 29140078370853) (lf 9371810776238875213870) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (lf 843877) (lf 3457327))) (node (node (node (lf 7231862348606289805445) (lf 92368640737296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 1130511268139532302) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 8560036937906308562980) (lf 121509793800333) (lf 121509793800333)) (lf 62129722712109)) (node (node (lf 112709673787525) (lf 1409068) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 16846274670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 134156391448686) (lf 134705007206597) (lf 134705007206597)) (lf 134706483601589)) (node (node (lf 30238650327059) (lf 117658348077086) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 9076437670186895654920) (lf 2056363) (lf 2056363)) (lf 1810587) (lf 16107962560)) (node (node (lf 1026919682631049348) (lf 8855337975369133785142) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5839069255) (lf 9076473702282449567758) (lf 5839069255) (lf 5839069255)) (lf 7315693605) (lf 3522881))) (node (node (node (lf 11208351879) (lf 8264898028930557345808) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 16845553686) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423588385046542) (lf 107763280150566) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1080994217999302828)) (node (node (lf 87420906365067) (lf 1474612) (lf 87420906365067) (lf 87420906365067)) (node (lf 100617327796375) (lf 1130512371275055172) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1098979471933440056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310421687)) (node (node (lf 963870386419851410) (lf 8265042157312772997160) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 130851011411976) (lf 4362592303) (lf 4362592303)) (lf 15101305045) (lf 3244301)) (node (node (lf 1035927981531660455) (lf 8265105225299742343240) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933703852103) (lf 7305793436785970806798) (lf 48933703852103) (lf 48933703852103)) (lf 7449944167) (lf 3244369))) (node (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (node (lf 12148170899) (lf 1130512369127571492) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 134152767569976) (lf 62127843418129) (lf 62127843418129)) (lf 9372026984762366017710)) (node (node (lf 44531361898505) (lf 112163608428616) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543159) (lf 1130534361642156102) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 1044942872669454404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986815033)) (node (node (lf 10671546511) (lf 100067101294636) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 972852292208951304) (lf 12819226783) (lf 12819226783)) (lf 17114603743) (lf 3440927)) (node (node (lf 92919941079177) (lf 1130511267736879112) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 90169885884436) (lf 119310502125765) (lf 119310502125765)) (lf 16577781959) (lf 3490145))))) (node (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 1130522262853320712) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 127553281785876) (lf 128106595147913) (lf 128106595147913)) (lf 7584161895)) (node (node (lf 900799099506311300) (lf 105563719991326) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1089971177462849682) (lf 16845684774) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 127556503011396) (lf 1728595) (lf 1728595)) (lf 1974385)) (node (node (lf 79724190736521) (lf 1638472) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543145) (lf 138003205521488) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348821) (lf 9002983993249698086980) (lf 53332287348821) (lf 53332287348821)) (lf 7047159865)) (node (node (lf 8191210140077751713934) (lf 109962706092076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 8560262102494514708488) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1843297) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 85221547048972) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 7305739397988488773654) (lf 15772246155) (lf 15772246155)) (lf 1080992018976014504)) (node (node (lf 1140957189) (lf 117659019165736) (lf 1140957189) (lf 1140957189)) (node (lf 134702591025317) (lf 13288824902) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 127557845188696) (lf 134704738771155) (lf 134704738771155)) (lf 16577896691)) (node (node (lf 3556941829) (lf 1835104) (lf 3556941829) (lf 3556941829)) (node (lf 1548459) (lf 1130537662727225452) (lf 1548459) (lf 1548459)) (node (lf 123159866671304) (lf 1099005860212703312) (lf 123159866671304) (lf 123159866671304)) (lf 17114718431)) (node (node (lf 125905692598437) (lf 9371909855430677545006) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 828739302619283468) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3359031))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 1130534357884059662) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062962225558880396) (lf 118758262374436) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507057873069)) (node (node (lf 918828891648401546) (lf 112161863598126) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508503) (lf 1130512370469748792) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 8560172056890246201400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 10256777031044682629126) (lf 7379481348182792060968) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575917) (lf 8560027915313891016712) (lf 4362575917) (lf 4362575917)) (lf 1728715) (lf 3326211)) (node (node (lf 10847144912193109417990) (lf 8855401025763917086774) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044231) (lf 108861181181966) (lf 127008023044231) (lf 127008023044231)) (lf 16443580645) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 98965710602256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 137998776270870) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 130853024677926) (lf 7583965261) (lf 7583965261)) (lf 62129856897071)) (node (node (lf 96217938911371) (lf 123157516910646) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 1044942876092203076) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 8707908139066776682552) (lf 135804250415303) (lf 135804250415303)) (lf 135805189939383)) (node (node (lf 1269907) (lf 9371864816135868874792) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 7969822176946659196936) (lf 8523341879) (lf 8523341879)) (lf 6510338135) (lf 3522833)) (node (node (lf 31338833174565) (lf 9372026965513663807564) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 8560181040999756775438) (lf 57729259986953) (lf 57729259986953)) (lf 7449927719) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 1130538755527983112) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 9002839851673342902292) (lf 128107668906121) (lf 128107668906121)) (lf 132506789404873)) (node (node (lf 900812294115631236) (lf 117658348077086) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987297813) (lf 91269867634726) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 118760544075846) (lf 16309199059) (lf 16309199059)) (lf 62129722695761)) (node (node (lf 79724123619464) (lf 131955086458956) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288703145) (lf 134150821412944) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287332425) (lf 1071965570347958342) (lf 53332287332425) (lf 53332287332425)) (lf 1693418338057388088)) (node (node (lf 15101075601) (lf 123156845821996) (lf 15101075601) (lf 15101075601)) (node (lf 175926223011896) (lf 9076842994153359736840) (lf 175926223011896) (lf 175926223011896)) (lf 1585320401457348696) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1130531059214909452) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 882787995705966614) (lf 44535388872717) (lf 44535388872717)) (lf 15906726059)) (node (node (lf 5167489029) (lf 95669054717996) (lf 5167489029) (lf 5167489029)) (node (lf 134702859460757) (lf 14496784472) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319253) (lf 135254426697816) (lf 134704470319253) (lf 134704470319253)) (lf 16577880243)) (node (node (lf 117110136283269) (lf 7379454321087469649950) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 1108019659154571380) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 9003056061838852423768) (lf 778323) (lf 778323)) (lf 17114734785)) (node (node (lf 99517413499013) (lf 7822320306140008218676) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 9076626823570268815372) (lf 117111747289221) (lf 117111747289221)) (lf 133056612319460) (lf 3391803))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 1130522263658627092) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449747527) (lf 134151425392676) (lf 7449747527) (lf 7449747527)) (lf 132507057627309)) (node (node (lf 2080514063) (lf 139649654702126) (lf 2080514063) (lf 2080514063)) (node (lf 93696104730989123407855638) (lf 1130533261190987832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 7969885253729721565240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523800663)) (node (node (lf 118209782145171) (lf 7527082322370501181480) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 101164197019656) (lf 499757) (lf 499757)) (lf 1663131) (lf 3514795)) (node (node (lf 100616656707719) (lf 8265042170506912530496) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575462789254) (lf 130851414065166) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906676933) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 7896107262643771342864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071952929991475342) (lf 1071941933532561430) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436416017) (lf 107764488110136) (lf 5436416017) (lf 5436416017)) (lf 8523735087)) (node (node (lf 783705509597364358) (lf 109964048269376) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 108862053679174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 8781713129760258621496) (lf 118211661586583) (lf 118211661586583)) (lf 1112522164304265398)) (node (node (lf 156136825651220) (lf 8855220876281263800364) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953575607) (lf 882780299124572168) (lf 12953575607) (lf 12953575607)) (lf 778327) (lf 3375389)) (node (node (lf 57728185999399) (lf 9372026971011221946454) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 1107963581578215438) (lf 57730333745221) (lf 57730333745221)) (lf 16040927463) (lf 3359067)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 698140415009931276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 9076536757075279380502) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789388457)) (node (node (lf 13624254603) (lf 94569274638376) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 1071947981182058534) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 134153707094086) (lf 16309182611) (lf 16309182611)) (lf 1657386792527921232)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 1130533263338471512) (lf 516157) (lf 516157)) (node (lf 12691792317210438565960) (lf 9076770970644182138950) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2056435)) (node (node (lf 123158188507280) (lf 7896026214343152943150) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953559225) (lf 82472767504396) (lf 12953559225) (lf 12953559225)) (lf 1843423) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 747682759824424974) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1107967979624726550) (lf 112713566560397) (lf 112713566560397)) (lf 9224444023324234301610)) (node (node (lf 112709673787531) (lf 116559775957036) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 15838961772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 135255500439656) (lf 134704738771141) (lf 134704738771141)) (lf 7852679221)) (node (node (lf 954862087049461892) (lf 100066161770526) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 78074452492296) (lf 1466523) (lf 1466523)) (lf 1810643) (lf 17047617728)) (node (node (lf 1026919682631073957) (lf 9371810780636921724982) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276696404100) (lf 9003056020057410568204) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047258181) (lf 3440961))) (node (node (node (lf 11208302727) (lf 9371657637358869921808) (lf 11208302727) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 1130493676490096662) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449698319) (lf 8781695104366632828964) (lf 7449698319) (lf 7449698319)) (lf 8855504637150434525356)) (node (node (lf 2080497671) (lf 117659824472116) (lf 2080497671) (lf 2080497671)) (node (lf 101717107859607) (lf 1107986673805738040) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 1044936275599687736) (lf 65426915254295) (lf 65426915254295)) (lf 7986667575)) (node (node (lf 118209782145159) (lf 100066832859176) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565801316524) (lf 118756383326216) (lf 105565801316524) (lf 105565801316524)) (lf 794717) (lf 3260681)) (node (node (lf 127005875364007) (lf 7822338331533634011208) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 8560117990604973473806) (lf 48933166964805) (lf 48933166964805)) (lf 15369543845) (lf 3359055))) (node (node (node (lf 92918464454791) (lf 116557896908816) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466419) (lf 1130494776941264932) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 127555697705016) (lf 53331750395977) (lf 53331750395977)) (lf 140203773485231)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 1044943975603830854) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 8560181070686570725444) (lf 135804116066455) (lf 135804116066455)) (lf 7986913369)) (node (node (lf 1288081174635470870) (lf 98967589650476) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819292335) (lf 7969885227341442498568) (lf 12819292335) (lf 12819292335)) (lf 778271) (lf 3490077)) (node (node (lf 57727112224777) (lf 10402988040) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852041) (lf 9076770939857856561166) (lf 48933703852041) (lf 48933703852041)) (lf 16577847527) (lf 3408225)))) (node (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 16845471756) (lf 7181033515) (lf 7181033515)) (node (lf 630859) (lf 118757322850326) (lf 630859) (lf 630859)) (lf 1080992019110461608)) (node (node (lf 7453250302387237781643) (lf 105564391079976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 12349300792) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 15838576720) (lf 48933972254741) (lf 48933972254741)) (lf 16175177961)) (node (node (lf 14161436819) (lf 131955757547606) (lf 14161436819) (lf 14161436819)) (node (lf 417835) (lf 1130538760896692312) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 1071975465952673872) (lf 123709622493385) (lf 123709622493385)) (lf 14093884496544902398014)) (node (node (lf 10773348923201055662084) (lf 8855337970971087274030) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11953940565911115726917) (lf 108861046964236) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 876647) (lf 3506479))) (node (node (node (lf 1105927) (lf 94567664025616) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 891797947900542990) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 101166076067876) (lf 130305886822541) (lf 130305886822541)) (lf 62129722466349)) (node (node (lf 112711552868493) (lf 139649520484396) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 16375832692) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 135255903092846) (lf 121510330671253) (lf 121510330671253)) (lf 134705544077493)) (node (node (lf 47830836371475) (lf 139648580960286) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056347) (lf 82472499068936) (lf 2056347) (lf 2056347)) (lf 1827027) (lf 3195139)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 90169483231246) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7852564549) (lf 3547567))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 1130504671606538262) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407054862) (lf 108862791794726) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1957999)) (node (node (lf 96216999387275) (lf 139650057355316) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968418983) (lf 107762542051396) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1107986671322398776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805995245751)) (node (node (lf 963870385950048390) (lf 8855337967672552390696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 134149546344456) (lf 4362592287) (lf 4362592287)) (lf 15101305037) (lf 3162383)) (node (node (lf 1035923583082487942) (lf 9372026963314640552008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729796874311) (lf 882783597659455502) (lf 57729796874311) (lf 57729796874311)) (lf 7986815079) (lf 3342675))) (node (node (node (lf 110510650499205) (lf 94568603549726) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308936883) (lf 1130522264732368932) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 135252279214136) (lf 53331750363153) (lf 53331750363153)) (lf 1080995317913796782)) (node (node (lf 44531361882121) (lf 116561655005256) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655849) (lf 1107994370387132486) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1071964470836330564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986683961)) (node (node (lf 12819095703) (lf 7896071249239915102252) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 1044909887320621064) (lf 17114325167) (lf 17114325167)) (lf 15101321375) (lf 3473695)) (node (node (lf 128104447402149) (lf 1130512367248523272) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 101165002326036) (lf 128106595147973) (lf 128106595147973)) (lf 16577781927) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p31641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb41784e758b8e188a739c6c104fe1972738c4e9079d39be005800702b139b6003815a9cd7178c02681c49cd3044c16181c50f2305243c88e67902a1db2732c05f07990af60d4812f05730af419282b89b2701946c94e6389ce0f224bbc9ad02c30d141a3897682bb0584007815c9cc300cc0da46cb860e234a362c1150261197636585a70d89196632e85a50cb1397e2af844c8f3320643cc49d38d76274a72ec47508d2243a66ec21d04b133662eb81bc895b12b42a84bf98126030a5fac6a70d852f6e35385d30d852f5e1bc837d03c52f561bb82e897672fd45ea4bad99ba2fe466c8d1c975704540ad4ba997662ea45d5870117592f565ea8bd70e022f6a5fcccdd19ad2fd65fc87070e062fd25fccbf10e0a2fe266cc7051a4d2ede66b8cdb0d1233625dac4970aa120363d8880c97672edc5da870317652ede3838705176d396e00f8231033d337666e8d210e06335266ec7070e02337272cc6a71c85395e08a81369cab024c0754e538e2a1ce2378c6a70d8d1bb637685ab0de1394664f8ca10d123272727c5ff03c539361b88da49c97328c64e870119353926077822301260922723c55d0abe0ee23d4c8230f51391636b86cf11d9390e2fb87250dd53906121824b0446031271fc6eb0dd20b9c27d4e3d8126031271dc169018938e624786b29be3024c0764cb79be232da71bc223002534ce16281c499e333c4381870119c933c667887071a6538d602883be9c6709ec1a046f98df21bdc6704e31807204ca717c5fb0b5d21de341875290cf219c35d88768f071e0c716c8290ea938ae34188069c5301bc3e6c7cd104e1d4a6f0c00f1bc1389e5608e258dea2b12711c3f907be27fa710c22104d5387e2058e1d805e0eda70dc5af0e2e1ab42a84e198bde187a70bc2fd11d520861a483888e971d2c4104b95803e009c5ca4e15904e1f32709c53d0a9e11124aac2c512a9384602a80869c1f17bc30e4e078e2e381a706c5b707d60e8a705c75d0f09382633f82210681381e35485509c0b0a2c2dc80230341380e110809901d5032e08a8132818f031c00480ca8fcf1f9c2c74e018ac20e9c2224dff86d203640bc4dfd8e261b3c38e4dfb8b221f9e1c5877d8ffa1ffc3dd413989be1f9c3be4135826a002c09c408f805a1754153820703750236047800701191d06008800f0b0603b239fc0050e821cfa6fcc631085137ce0318df29bef16443908df5905a1fd26f9c4f71b41379627b8de4996f329c63b86ff196d37c66f88c750dfa32ba6f8c7070df631fa6f7c37f0e5537b62e483b09bd70b5c10181e09bd316e40cf4197832e03fc0218c1c9bcf12ec29044bd89ce0f3a255c4ab097a15426f2c2e71b85065e07f8045032e31826f1c17d02b6378600880ec9bbf0a0c1a04ddd8ac211226edc27b05d537666ec8cd519ae1bec66f4dd99bb2347437f8d289bb31c1c37e8d229ba313a41e8419781fe01045e480f71b8a03fc0208bc902fa2aac55680f704ba098c6e882d705ce0b746398ca5068237641cc859b032d376637f8c9a9ba303fc020803f1ba1375e1a38d448e571c543954dd58076004a6e9c48d0aa1374607b878b1791373e11082408ed320a43b44dcd9b8e20226e5c5d700760ed23e4c7f30f9137260be8159002203aa6e3c8290f0537160be80f09b871a9c3774dc185120c426dfc2f7113536f62f983cc906b045c1a0478b82fa20d23a4c7490f15027e0b4809e8fdb20543f64dbb813603b26dcc5f90c0209b26dbc1a50025369e2ab898e8ef7369c3bd4db58cbe09c23a6c74d0efd20d6076801102b11f6641a87d89b6718ac33d4db18e2a078c2fd85ff0e5536be30083cc9b5b17fc0f04dab823605626d4c11502b1369e41787f49b4b08841384da38ac2131a6d0c5fd07a1367e30083d09b3b18040f14d9b891a13323aec81d0eb91f5e41787d68ed720543b54811903a20426ccc6a70d81365e2af84449b2b20a43e14d938c0207823f2c82f0fc936463b287f68e9b1d343ec479790561e5a3f3c74b0fcd363e3e487f30f1136361a98d708fd71f0c41487ea9b171f0c41488089b1305940b480ec9b0f18ac32a4d858bee19ea6c1c22104d936062f8861c9aff088432881a7048535f62e386c30b561872313c5a30dd5189631285a30c4d35ee2d585ad0cf535e62d185a50cf535de2fb86ea9aeb04bc1d784ce902f1d3440b4d7385e60cd413a4d718442091a6a2c7130cd235126b7c4250aa135b630586949ad7016c0764d5d86b635723b8c7b50ecb20ac3b8474f8f7604043a787649ad3068c1aa82409acf1ed43d1c82b0f45359606081af0491358e13d8d6184420d541a04d5f86aa091a6aec279059d356e2e983b68d07209c3c646818d0216a434140f3819e3532078c0f1001a03ca3dec839070e1d463a887bc8f431d443d04835903220d23cec8190f3935661bf83710e6d1e6e417879a9aaf04540094d55891a13226a9c05301d935363898d4c9aa31ecc6a7c82f0ef535362bb866906da1c846a5c1791a9320dc3c0c7ff0f0120b6417882c9a8f0d541214d4586c215d43908d4387163506416882f0f6534fe1ae877786920e2c05487bb02e21d3c3bb4761815205c4080877110561d8269ec471071f15a42c8438d871e0c5c1c64d3b8aae0d240b74d398cda1a522cac4230885164e2ca85290b2534de31b833b0aa1) (ReplayFast.packedGroup 6 0xa8c1cb83149df718cc04a822c98af2efc62b84511889315e77d8c45188610142038c57188d3e7e0b98f9d8b0e06527cdc5ef0b8a1a6430f4f998b8a187a62bc05918ad31662168e0c98af114c62b83d10df617f42fc8c589f2f127c1d04f958b8e3bc27c9c37b06813e462c381929f1f01540424f8d8b9e0ee27c5c5f907a13ca60268f289f1315742634f878aba15427c2c50b109d3e0e16384d711c93e063538f269eff157c2214c5788a60f442fc8c569efb04b40904e7f804239fa7bdc5bf07493bee77d8bbe9ef312e41db4efb9ec23bec6224f77988e135c6284f7586460bca7b9c02f1ee317241da4f6f84f60ad27b6c5f10c453dae102805701113c062f88f009aeb35d461f4f698ac23d9e263854708891f763ee87c49ecb08143104f638986356a7b0c05907953d7e02c882e90bb11ac42e4f5d8b0a061a7adc425013d35ce1bb8d72982f0b0c1628c169e7b1d143c94f31885e0e8a77dc45118853bd66c58e9e9db7142c4804e9f8b6e1832746ce9f1d5939fe2178e0c9c7f173c1da4dfd9af2383a6e4cd7b1e4d35d662481ef187135762fd81de9a6f0afc0ae43cf8c020f3a417c5f3079d20ae2fb8e8c904717fc71f478d83da1e323b0c34f0ec120761f28e7e9033014477a480580b637223c5c05b0f15200e38c8d368fff018479e47fd80a23b6a3f9c0511df51be637a86f88fe315c46fe47ef8ac235d23efc2f71ab91c8e38987228e3f1c4c38f471d8e261c72390c7130e411efe1f78f308ef31efc3bc47678f7e1d9a3d8c7ff0ff91d1e3d887468eb71ec43ad47458fe61d123e9c7f30fa51d8e40c87628f4b208c3d2474390561d0a190c82b064114ce41785328f4f20bc3d347dd903a1f722d0c8050b411ebe40185a08a671fbc29947438fe214ca245c7df09150c863d78320800b1d0c00247458e8a00123a3c74700093a562e68e949eb316b432a4f578bf20f227aac0551dd53ab60288eac9d930f947644e398e2e38e272dc5bd1cb52e560118b949bff15dc6ff4e0583ea3812090c16702411ace38b86b28c6f1c6431b418782ca061a6d6c0611b593c362fe8f0c9bd701846f54d9d80ca36727a9c335065e0baa7a8c2670d013d3e24684f8898313040654f4d82163712125c2db1b850916122832704953d2e20083cc9e9317f41e64f47805e10040454f4580b20f32798c0251e613d0e2fc83cc85e3101427382f09e83021401784109dab173c76a4d6386ee358a79ec1151e793cfe02b82011d7d1e563d887949e5307bc7944f3d85ce057a79dc42508913ce60428f37801203ba793c5f71e4d38ae715860c9b5b0b9c6d64de380aa042c6f149b9858e136c4dc4f3585b217fc0ee4e638bfa398a3f0c7f710561f82799c5d31b32126c5ed828902553cc62db8e849e5f00740384f2d8ee20e1225fc5ff05b2370a256c4bf09593cae12881c29e53178c7704f278e4a1ba2792c0f900dd3c8e03082e71c9d3c862e68d989e3f00640384f1d89aa0efa78dc2d91b253c66154839b06293c5e16b8d929e2b025c2a84f1380be0f4275fc5ff1d7d3c4631587250cf537463008dd09e1f0e9c2904d9f80ca367a767c62b0ca520363ad880d0c1913ce2798ece9ce3018c73844a989521542786c06309ee0f3a734c04d1cd13c2e2b084c89bef15ac6fb48298d3a1872407c829101d209e102808a8ebf209c3af4791808e044c16484db0f223ab2784c02b0115148e25b8522902b172440a4f07844e09aa782c10b010d3aae34e8270902b12e475547ad905e1eb4190476d8eda20543ab4ec18be63b02781c39b06253c0635386e89deb135477a4eff8c561a6432b4efd8b5a19fa77ac1ed0bda3bd477dc2c31d593be601580869def17cc20383cc899f00ac04244cb899614dc2674ea780a23a9a77ace9f077d3bce2d2867e9de317c430f4eef8a8e150427c4eed866a09aa775c029021a0212774c32704d53b9e014810d010d3b962fa82051dc710346994ee18586071276ac0351da90a8616d831285330a8414c83409d4f3a9c74f80729dbf18942e484129dbb044c0a44e718be6100c7384edb859239f47568e9f9d3e1f4a76cc17d1be11f0e3e188290eaa01c276bc5c5006a0ffc76ac43f07693b4e02180709da310f421b85509d8317247604ecf89da1542766c09301dd12f62f8840309793b2e01880c49d93011c7534ec785be0b941a04ec58d323aea761c5c503ca3ad2716c5f307fe34ce2e4862280eb38b403640738bd634ca000c073000201d2760c3ff0c393afe16c81e09d7b00741d24ebb8c5619fa75cc6990bde19fa75bc69f0c393ad634f861e9d273a4c3294eb384520d02716ce2d0f853ac600e8e909d5f17ac16481c49d5700e47554ead8bda07126f5c5f51bd53aae20483b68f1b0b0c0e2878d104e1d4c0394ea98062032a753c5e909a60efa10ac21511413a96003800f1d4712e40994ea18b36149274fc7f30f253a762a084429d3717dc3928e430b5a19f274cc5ad0d093a5e27284e30aa13a5632a8e938b5a1b02748c5bf093a0e92747c7250dd93a3637586770b5d14062008e1c89ff13fc29f85009d1701946d74e89891a13f2743c6a70ba616ba742c49f07493a0e2e984b71c3d3a060188e3c9cd70b247354e7f89aa240273ec5e91cf7136c1df4e7980e21d663f987589cef015404542f18bfa01641e742ef85de)) (q (ReplayFast.packedGroup 6 0x2b0c52d82bf00861d7455784fd09ae3b7473387d11d922a9c1ff882e8ebb1024311400386760ca412390dd156e28744858aa3007600bc53c89f71ba2000c0f281f703d22acc54285c9081210c62fa862280070ca419d824721ba2adc50e890b1546374401d8a79046200bc4fb80151cb61e143c4875d0eb225c45598aab086203fc1fc80b3000601ba4b8c03b0072102450e8ab714f208c452583290676091c2a7853d066e11245558ded086212dc55f82bb051e25c26e8c02f13ee2abc6e883d307ca0fec8794dd1805e27dc557803b14f208c400a85450a9637440f281f703e607a45598a9f150a3afc6f58ac309fa43ac52d4dd1a066396a485ca1d156e43742a7853d0a960e742dd84330896439c1188a79006e292c6e88aaf098e127c4854dd1805a27dc00a8dd107a60fcc1ed90f3a1e62aca6e8c3a30f961d6c054806d008e01140218aa7150a374452d50e78a7a153c1ce844b143a2adc194833b048e439a879cdbd154d43c6021806a80030f4c00050ef87a60fe48168af6a1db43b457783f715e543b61f083e5160543ae26b88b8a1d30b5c73750af8ada42ba873c433116943962fa81dea1c705a40b280f4a1c303d451c50df86be0e2286ec16702d2004a86dc40107fe084a86cc60100ca3f1286bc0b102e14356322864b0b5d434e2e785cd09890b2e1ad82cb071243463d487b6a19f1c643188550a19b0eac20d50cb829a054c00950c989fe140c2468526a18f123428d84c6a18b089c13850c38ad6413c6fa858ea183106c20990bf8be60f4285ec5572155413e1b3904ea177155c8558d910b1d42e62398569216f155c8558d910b2142d63b38800a167183c1e08410a163151c2a084fca15f05e4856c77b0b1d42ae1a780a902e1426e67e8b7f07b634325b1c3d507da2d8a43bc877038909ce1b6909a84df09cc197826ea153072417750a79ea609b21c3c3871a821c7a852c4950241428e02e81daa1433c341e782eaa13f0db42bc87208f4309643d0845ea13b0b5c0308da8822f1abc08b509b9a9205ea6dac0cd1b691e7e3cf8258836f17440db479f8f021e7a84cc1c904d9425e1938323064a0724136872505d5413e2b5904ea12b087411a44df8276122428484dea12707545ea50918c9a191c2d7508f86c241de2b8907681770d8438f40b5817602d2846c22106fe09c283cc57706da41e2845c1a3056542263358720816b02d400950878a821122842c5cf076d420e0e782e8a103151c224507f8ba60ed20eec5fb03b941f602e8270a0f720b439047e383d231923bcc7790fc520963a88824a0f319a439050778d9e1c7a83ac2410ba206ea839c60b0d2d41c60d182b4a0df123427d506d83820b32835c41f08bd41a602e8012a0cf081c7ed50658c9e02fc123506380c636a2830c74d08bd417e28585929a970db46a5871ea0bb17dc374505b8aea107c82b50598cde1c8282bc7210fb2117a82ac3350485414e1b88270894f129c2a846d98db21c7a828c367209f1b4438f504d84f21eb23edc0e504e11e863d087daa09717f47a250498baa06da823c241044a194a822c5cd0d8616b432941b5806e06d2821c13b0d9a0bb2820c1c904d540fe03183ca8f9b01141f285ed00e21f341df503d9082036441d503b8b9640e601681b89ebf101c7af503780b6355a81ac5ed0385045e08b82869f6b01747da50338f121d64805d00b00e140c6049810901dd40be2e38fa18bde3e82816c05f1e851f0e3e18e909ef7128c7bd4fb180ba3ec277ec5ab1df940ae01981b8a053172c70c50278f660e2a6e0cdc1034140262eb90088f071e0c0d05001806e4002812c1ff0375408e1a090218d560a1a7e2c5d700763f1280fc1df1ac6078280ec06105ae078280dc0370baa0ac40dd501988ca249280bc03507653de61fe8f78a02b13d41e850138bae00ec1dc4df9812e37e2406c5e107ce006c2dc880ca02318cc116500f803601c2806c11909313c9600b80411e49402e0cb8000a01300ec1db480d901a01ba095c12b03413b660848ed8a00f00c475486c509360a247e883a4a00b00ec7e34f6380723d8a7e3c1ff1f8d400e0848bf8a00308242e58fff854a06ea7fbc28d1fed3ff62e3861c9ff7018c6de4ff98b860e8a7f6c5e7002e03e47f64ff78b820682798c5c31e613fd621186368ed709ec176412b8ed604aa7f9c05b1be13fc602f8dbc9fdf179c02280fd1fdb09447f5c06f10ee070a7f4c60103bd3f9e3e6806c9fcb04340464f379e6e021a7f1c10b01193f86012828b03413b860268ee09fbf17540dd4fdd8a6a13f27edc02d01153f661aa8d709faf02fc2234fd580ae022a7e9c5cb03713a1601385c31d0a0a2c7e8c7cb0e9206827e7c029010d3f3626a83dd077d20a62f788289f9700b40434fc98b86067c6c783a49f8f17d42e58fc583c2077c0dd8d6303713f0e2eb81ba9f830cbc1234fbf8bae06e277bc0591ded3ef601681b49f7701646de4fb9805a02123c3c053010d1dae3b58786889b178c0f881c2888f111c29c844c9b931c946e44f97804a3e5a7dbc64f0d413ed61338fb38bf6078a7d8c2671ab93bd677a8e7e9f5f0de41764fad892e1abc09044b5901236542348e0c895312d42544fab851204d278ec04f1e391d0e2c787430fed3ea63468c4c9f4f09ec1594fa58bfe077a7d1c2290b5d3e8634e861e872f) (ReplayFast.packedGroup 6 0xf9440c4f1789aa1f32573c003143a2b9c51c80fb15552b9e0298f3113ed2b8e27e8f6095b72b6c78b83d907de2bca56dcadb15ce0f8c5714f1795ee0f5c58a4eff8736064275ccd8f07453ade1ef83eb15b539ee200902c9c5318ac75c4e0f82ce05a40178012946b114451a4e0b87aa2b9a56bc33b06622b5a6d7c6991e212cbe2e286991c1d2ca60ff861e95af09b48714a23802e00745114a9b82ca064a059ce0b0165286600d8017143125ce0238e291d912036023880c91ab1a6c2fb8f1090cb21942fd85f71535219659585ff152d207602383be8ed32b447888ad68de3059c01b813281d703ac5948f11165d03ae2e68f211d9e2caa03ac62b1c5d000e0758ab300ea000c3838a9e8d8f07ac53c400380ea03ac559816702ca000c0ac82db0ed1000e86e807501d62acc50e80030de22a1436383fb07de27dc0178aa28d8f20742f18eb50a0a287419d83290a7a152c37d8ac30d8e18343438701157e17343538f210d8604bc15384c704820ebc32c46c7802a20244058d950eb21b1c80589f6903b07ac0f88a79005a27da378cab30de23cfc3b4c6fb15851bc640e8aa70c022acc75a801514b614142a2854b13ee0fec3b48aa30de213f41e846f19d7e07940fd900b14f21d546ca8dc71d220e940d08abf09360a242e686f08ed3010c1fd8eb5002a00ec01c8a79149607dc0898f1f0eaa1da46e381a1051e2afc37d8f331585207600a8a5b0a0a2acc2a2854b077617841f184d51e3a013c27d87cf0faa36543ad86c713ee20740368417075602ac48646c7805e00ac55187bf149501d60758ab3143a059486e86c700ea2a9c2f0886513ee00bc0168aa314f20f640fa81eb153e2a145558f3f1cfe43a456187c114b638540278e7a90cb07940fc83e703e22a7c5428ebf1586011c00a81651e6243a452d8fe71cf901d636390dd002a03ac5598a1d10ca01d44fb48658d8e437455780eb156600b42028a7903d636bc542407583ca059c0b481f703f229e454f8dd51e2e2a8c1f98aab1cfe03fc03a46c781d62acc86e86c710ca27dc1fc8aaa90cb00bc55183eb15551b1e86e8a1d0a9e14f4363802f15462aac222842f1146020447e46c781d62acc86e8eb510ca00545578a1d000627dc46a8eb712e61b1c54f4eb79e6201ba75ac5b70b722a8c01d8a788d8f1d546e38d95002a3adc5618eb51eca2a8c77f803714963dec55f86a7054e1b1a77fc01514f23bfc01e4f65802a00ec01c8a7914960684144828f0de22afa75acdc71b2a005424d83a5154600ec53c8eb503413ade3ac880b0eaa365400a85df0c1a1a1c37a8abf1d6e126c25b83a515453ade19d83291d2a1974702c1af048125ce3aa8dc71b2a25cc5518e7f155525ce01d803914f2381452548d582ce0594023804500862a9c5428a5b09d2058c17382d715861bf454f4865a1ba00540758ab3143a000c19d832902ca16c42e785d10b9a2a8c1208a79157e235443289f7007a0fcc4b9849b074a1f2c3ad87491fee2a7c798806f008a010c75b4f3181fe2aaa78bc047008a010c5538a851e2e296a4b9cab313ee0fcc53c89730f123bfe7d581a092e71f247988aaa92a303dc0c84865957e29e455183290a7a0cdc2a5802b1496133415d84a3051e25444b9807d0152219246aca7915462afc194853d066e152c0fb89f70056292c26682bb09460a3c46a4eb5897212dc525828f157d37462cd839b032903ae0b3816901d6004a4b8c04703e601c24b2c5c50f0b1a7c32a40eb81d6079400189710ebb171475a46579ba22a9a25ec5a90cb503ae3ae80030b8a153c19d83290a7a03ac34c862b097a27dc01682410f0912f607580030b8a18ac34c84bd0eba01a45578aa3143a14f42a58aab1c2610bc7b28657149600f426381a5093e2592075c4bd155e1d745518015143a03ac4fb83f1155610bc7b28a4b1dfe3e5a7b2c3f1002a00dc53c8f311dff1f2c3ad900a9d6f296c84e8a8490c717d47b240eb8eba2a8c25e8aaf0056292c24f854b0a7a131c0168a1d1556384c21780eb12c912f63ae8aa3143a0cec19884bd0bde17d42f98abb150a09b4553886313ee00b4015840f1556384c21783d501d6256a431c05102d205941ed8fed21c112f63ae8aa3002a000c50e833b065212f4015803713ee090453c886315762aac07f83ed089e3cc455387cb1ce21d6c52d804300dd253e553844f1555218e2e2854f0a7a1a643158785888a195a25ec75d1546005400185c5143a292c25e86990c563bfc1e98403081e2a9c5558e1313ee00f402380ff085e195c03781af034a1d544a78d9502520e8225eca4b002a000c2e28a1d15761e1401689f7155603fc2278aa70806188c25e81ff15091e163ae80030b8a00f4207861d0d3e000a075ca7914960cec1948331066e05a40b2807d040a08341368a9f056603ac1458a3901f6218a3aec0030b8a0cec194803b005e00e41208a7913ee292c3ae8785081225c475b4eff8b8a3b7634c861c9ba32aac2288a38897b0114738882f097a296c2688ac3022643c4164876d029125c619d833102d205942f785f50be62aec1368aa708b24382485c16702ca056a3c2c02f13ee0054557890b0f0a17d42f985f1150a2a9c56184d30f99242e2e283ab07fe2aac553844f1dfe2aea3c2c5c51d6d1d762a2854b03ca07cc0f48a9f150a3afc6f585f503c2))) (q (q (ReplayFast.packedGroup 6 0x32471d822f047e03dc53c806f12e61d543a98ac31b8e38542f8819f0b3a17047e683bf157e296c4a784d10d4e2aec125869f0c3e18ac717820e8ebf0f8455547498f1a0f4c3af805f00c6296c25a90e9150a011401f86c7156e2cbc55d8f250f261d643a48ae7143a005c87847499dae1d24551478d8ebe017c51c8331096a43a419d826b150a011401f85f30d8e2adc5088a1d1fda1e32508c75f066212d4874833b00be09ac5428045007e17cc55b86c701d601c43a986831e4a1e367628aba8ebf437425ac007000600d455184b50e930fb455544b5800e000c0188a4b006629e401a8aa3002a00fc3638ab714222a9c25a875f153e3a143a48aaf008639c452d44b5800e000c00a803f0d8e2adc5428aab0f1a2aec7f784b514711e3600380030b8a1e32508c007000600c4525803314f200d45518015156e00fc2e286c7008e1d2454f875f0f1a2aec56b845914711d7e2fa875e8e931d2473c87888fa704246f8478d8c561a643b4c653018219523afc2030eb91d262e18fe081b704a4421403f956e036c01f83d31daa3cc201fc03f156511360198012807f2aac06d875f007e001c01a844d006600c43638a7915463ad452584b51472010403787551b2a371c1d28129034112d608481651be111360b280f701fa37c451c403f81b61d7c22684b50d8e1da401f44b5956e05a407b80c3096a363c3a4403f807e01ba3b4cab70eaa36543a4403f82ce05a401f8012889b1134874875f01b61b1c0b480c91c7608bc07b87691bd21e243ac806f008a01040848a368ed32adc0b480c9047e29e23afc0db01d62ada226c0db0d8e2adc0b48aa7008e178422680eb00de1d543ac8d951b8e202c25a8749019200d40188eb51546292c30683a51ef61a1c24d8e95157d1d26215843f1556383455144b58d8e2adc117823f1bd229e2075c16901d5113655b816901ee113400a801d018a10fc551444d81ee1b1c55b8169089a0314061842b087e2aac117823f1546383453c87cb0e9237a2226c035154617843638aab096a11d474f40eb802a007400d8aa314f210fc11f80c881b7000c06d805d150a036c0758f1f1f562acc50c894f000600fc36385e315ce017402d8a6f152e1e346e88ad081d71d7c55b862b0006036c02d805d1e3e1b1c3b4844d01d62bdc5498a6b0ffa43dc59240eb9e3e036c3b4800300b600fc0038ae70d8e03ac3c987590fa601bc51180170032289450b8a131d46178478e8a2a81d71b1c78f80db0ebe1da42268ab70c56000c02d805d21ee03ac5458a631cd62bfa075c00301b6016c02e803f15ce1b1c075801700de1d4c70a886594b639f4561444d8006017401f824d14222bdc545886508992846001803f15ce28445168a93002e17b47f54a11800600fc432844d15092196001803f15ce1e4c3ac8a1900dd1da684e8b0907ce2bba3afc69b156d03ae5168a17143628c41f387fc81b73c7c55380db1e3e000c01f8ae70d8e2acc1f3875f1422005c03787550ea61d646ca8e15101628e4001806108a2116453285e1007e0efc2688e7d01d606fc4328ab715be2c34588862b1d0e2c3c38190e7159103ae0df88650bc22adc2e880070d8e0cdc2a585b71d3e0e8c1d286870856126c075876903f606ec1538a270d6601d45954a279b9229d2075c865156e1c0c07547698d0e1da2508ca1108a2289a3afc75f1433005c50e475f87ce1784001803f15ce1b1c03787531c2a0efc268868300d2019c0b28a851a6e3ab209fc5b70745036e78f800306760cc47d58aa7146a09341358061156628645738003007e1b1c03787531c2a17841df875f0eaa28e450e8a5b01221cfc09f80da946b000c76180690426074c5738f1f15663e5c3638ab70c5619fc343880d146a3112761c0690d8e3b0a798cab307e62a8a792c5e70386094451c4f1f8662000c02f833b00ca09ac03186c7156e2a1451c8ab3143a296c55585e3002e0fe47f78f2515761d543a987590c5617e46ca8683101639fc7358aa315863a1c55f85b50c1a1a1c392867c9d87043c78f46c7956e079476186c71e6243fc540800300ca3b0c3638f3103ca43fc540800300ba195a87fcab303ee29e2363c6c713ed3cd655981f9153d3b0e79a85f11d853cd676183310bea15142f7872b0d8e27dc79a869f20fb0e6c39b4f35950a07b454f4a81806643fa53ac33b06623cd483e8ebe93eb00e475149f393ea27cc50449f593ea2a4c0f48a8093eb07c40fb8a7493e727d40f589f29c17382c58450ff8ba208fc0dc4ee380f243e2547c5f11dc5240626a88e512020b0c1ee8a8ea1f7041c0014e0b9c162bda363c6c721eb001c01480028d8f43d40f286c721f543f602c80531f2d43ee0f2808521f3043400146c780a6015c02c86c71f363e5e5558f9714711b1e55986c7150943d60f285d121ea06e287bc5f70cfd43d611f90f38006014c02c8656a1df00ac099412b8b820a3c09550eb86760ca40b480c5018e00cc12150e982ce05a40328012a1cf0b647474dd182ca3742871c54f0a7a05a406380c3006a110a036c3d300d943862bc8178a13b0f8487750338fba0e8a805c5b303e2183278bc05d01e92a5e57d8a6f152e3c5c58c4fe99bfe3f9e6a883889f572acc1f38aa69f2f114c2288afa9ecb01947f44ea382ce3a8a799c16503213cc654281f115653c7e573883c9033) (ReplayFast.packedGroup 6 0x2eea889c15505d944461bb822106aa068c18581c90486360c34c8210a213048c884510f844a090a331c5850702198a886c27d022a0aca885c6e50e554426050816aa20f15d438f5105839a09b2881c5f70de5440633c8deea1ff19e433b8faea1fb193c12250fb8d9a1caa87cd03514253ade13b8eb69fdb0dfc33c826d1fd717fc74946639fda3fac749421f843e198c12c50f59c5a111a879c349142541662ba9058a1e32994873cd4902ed410e532904302ed435e29b8547089536d684f8db521c1421e29a9086a13b193c71e431f8e3208941a0424f863e093c166508982ce09f46b04fd381d23f4a83cc6e505d91e663cc8774a0e301840ef50698ac61542820c6c1056d40ee19a826ca06b1dc41c54eb58ac23ad2812cd51071540561d38446a01735440bc4ff986aa0cd414d82409fdb3c8c6d8805d14213bce2d18ef29fd73ed46d88061030d24761d48ec2912324740a288909fc30cd419382b49fa7039c0094fcd84fe1aca7e4c2b5056e00dc0dc4fbf84fa004a7d7cd6104fe16ba7d5c561074e363c262479f9bfe0da43cf4e7d8dc639f27cbc26d1e4a09c213ac22704e93dee1bf87150dc61b747b94f79806a106a7b9cfa306813d760198fd29e6300cc5fc4f2580ba078278fc77107193c7618981a304253c460498d689deb09fc1a04ee38b4e168c377424984920aea76ec0611b6139267248edd00be106276ec0531c913b6e01a83b89daf00440af46ad8d5a16ba762c05314213b0e20d841100b20f4275fc05703b5095618f82549d6f04ec1674eb5874e110a758c0cf0aee05e2751c29706813a4e2c283810e553a0633c85ae9cfb1b742d74e798cbe1a52735c2251fe938ae33a861b0d41382e2b981789bef19dc7fa4df586f20d026f4c1451ba315cc0bb4daf86aa068c51182ba9b1f151c2214d4b8356086269bc2211a8d092619a824899e309ec7d74cd9834608625ddc35503622cbe1108242965719c433985ae964b1c4c6fb481d87b22072588c5e3201525c61f2897092e70f944b94b0f87d63bd2586c36b211121964328e0a95ff15e46a54afb86aa41c2027c04f1f9920360fb880c95ef009c7e44af38a2a3b6a577c34f14e929962bc8a648db30d9c36c4adf804e3fe256dc05120692b5e1f88eb095a317e480a4abf80723de255dc5cb20492ade67886f50dfa1bec6714ab380763efa557c20b20752a9e2068f72879f01941e74aa38076336254bc36d1a9e20b454b4a9fa0f237d469e4a978af229940bb86cd152704ec27e4a8b86fe19e40e68d82950b155423c859094eb156c86b4a6f8ab60e243b890d694d7372c76a824094cb0db438f4a6383922f5236cc5710db1292e1a38384947f15648554a398af2353c4168177058e1c7a509c55b142528de2b5858e946b28c42d7871704fe3582518c1cd0ce6360a09cc13902ed0cbe1978323048528b617d838c945715b438985911bee1fd432f8d4f1c9a03340bc4a278b1e37d438f4a2586ee4102511c335064a068c1214a1d84da09c404990689437193c1234a1989a62eea50bc05d1c9d284e055817094230e047ae494f886a10ec2a8490b83f63afa480c5cd00e9207600e85b70bc201c43aa87531b2a38541d2850910390b4e0848e8085a30b4c18d82d090df10347dd478d804e170c1d2475f977e2f040f48b36889b059c0b4844c8e93139c37646578bf219ea25ac5cd1d25092e00383cc838738ac0e140eb80b603d201fc03f13ee03ac125805321f5092e1258aaf01d612d487c805915560f4c55b83dd07ea28fc57b8b2f08a62bea25ac0eb0d8e43e403c8077114103ae87a8ab701d60f4c32b84b50005195e07583d321ea1b1c55b807b107a2b9c25ace3b087e12d2075c24b0a8a152c075800315ce016402a84fb0cae2acc5538a5b155e1d2426a886e8e932aac1ef83f515e5195e0758003156e2cbc87e40eba1ea092c55b8ed501d6437402c8053096a2b6c2f78f96896b2adc3af84b481d72adc87a8ed501d6195c04345c18b86170232bd0f5156e1d7c125805915b612d2075d0f51c762adc0b480c30ca203ac125854506620cdc2a58f6b0c4208347a2865700aa13ec1748aa714b62a7c4808aae8caf43d4043428f8b86009c147424b8496195c02c84050f19195e12587490cae1e32432ceb715de0f6456f465780a6195a3c6cee700051d26125840b21ea1d24771878c8ebf05a43af478d956e05a4879875f847e030a3a4d0f307a6043425a45c1804e219225aca791546009c25a428f9ef60a3c7e8424b807e27da075c1690186193c062403f956e00fc2e2824b157617bc0758edc896b1b1c55b8169018a030c215822f047e29e42e1886484971d244a740eb955612d43a48aa70ebe00fc36380eb08122a8c00e85c10be2092c86e45c1807e1d242e0878d1b5e2ada432c3a31b1e067a2e0c7490b821e364a78aba8b831b1c3a48aa7008e2adc3af80eb155600fc2048aa3003a092c2e0862b0d32114433f82671471170656185e902ce059454287fd14b6242c26883bf02b21f5415f87951d59092e561824b01fa28e402e805b150a1ff452d424b808e01bc3a984511c2a28e402d886481d72aac55b8749154e1d7c01f80690d8e2abc20980eb15ce287400b844f12e62aec56186990bde3c42075caab156e12d43a48aa70ebe011c01f85c500d21b1c0b480eb087e)) (q (ReplayFast.packedGroup 6 0x311a923c511114949162c8877b02f1490e7f38178a48311ec4ad49e38aaa154c4f1523f856e1a9c820d173208148f617e8844a4770d1c4304ed7801a3b5a6dac82d1a9e08841bb8db4a46f2bbc3b891748f7b0d843de907694eb02c431f8a74a43f059491b81869cc3018427d41b7956606dc730844691cf1ad490f48919122239a91cc5c51b0d27a62ea86c2936727a44d95237a44a0d0291ac5c5042148ce16d8310a44b0b84912515d80124572918c009000e03b2356c6ad0aa1489608d906d8d5e0a1a824c57501a2489212ac1c105fe095483644698e9a11a2225c5831d11096e1bb825a836b41240db8e61154606d4225522f82fa13f2916d1ed0d4e4732915c4930aa148a624a812106721542913c5fd1c3547ee2d191faa44b19bc23452238b4617448b652218b563a6290fc123052943c61bb81c906da15e453190f105d50b3613c835b239e4344166520f834a483a90ec1a70421486e30b9138a433174432946678cce181c34a52178dae14243865215813610a2909c011001e03ba409c795102527a635d89e8a09b0d8c82646ab8d561b0a908c1a70ca20912907c0c1048148363588495050d482e14182eaa41307241bb8d82a3470d848d15207892e1aca165c27905ee0b2a6a2c3491a89481638b82850681480e008800b018948066a7882d1b6947fe0058e3ca3fb0d148f950f9869243e2149c27905ee0a4a8fdc5a50d0911a620f846908bd47e60d280c1048947de01480c4a3eb0a0417651d9a3b21eca8f9c36123e30c0c1c451ef8f6620b483b474f8e9e0e328f6c6a70dd5442e1bd910aa3d71adc35c85a0a3d317cc2d751e78cda117a8aec00701dd42561bc915c94eb42543cc8a74a3cb0724512826f231b0cd48c6503b82ea04ec8548a630e4a40ea525c35b1495404613090109ea707247a990a902fa28928f1c125024e1d1a821c5d1208547860ea826aa3bf0b7413551dd844235c412191db806606ee2e581baa3b3353c87051d783ee31da821c02d0375096e6a7882d20860cd46da425784b60c7412b51d5a356151c70045d9875a17628e9c5f51e4947461a68559025205ba8e7c35b071136d61b68db49bd30d946f451cd8b461b0a6b3c76502dd0e1601d8fc285231dcc3d2829085270e146b38292a397171c36151c98016003c04249ed80663f7a4e5c03300620aca4e2c9ed138a272a4f6c6d10dae27b28b5d16b0f652e9e5d38b6501f22f4a740c6771d0108d61a38234a38f37c402f8053082947160038132a387032c8ca51c1856e00dc15a51bf8d1631ea8dec031205528e61b38a390edd46ee2bc836d02ed43861b690e0a3730ebc0978da2889715842258547099946de0178446a36b465401682b295bf0f4c56f51b3922e144c48142758bee09d400951b187821062828c5cb0b8e0ae26a0c3610aea0e246a09050a35f197c066826e8ddf16b42d486eea35b146c24691ab874e368a849c151212546a62e68654836706cc15c51a78bfe1bba8d2c06104dd468e3de8720a31b1c948c651a18ba22ae28cfc1d52126016c137519d8b021caa8cdcc79187e08c45cd519984e209b402e8df0a32f07dc5a75195856645cc0dc51939af206e28c8c5d10ca9463e0e6826e9d671c64759518d84be0baa8c5c25d17a94626246851b0ac20e9c26251878b5219528c2c1510296004a8c1d17f00c209aa758c3651d613bd638b8ef4a30300c401982b8a2ff09c4135917d8bf6078275cceb90341374e2b08dd2a02302648084b91a27a00a400680c296672ccc5c880f901fa2e828bdcec5010d45e635386270d8141e61c0815520f145de24a8550a2eb0d1c1c5502ba2e640ac15950438af20db46a7882d208545ce15985d5056d45c6031815e8f430dac068866f0aea11a420f87a0a1070de48414df584f637d28acc21d22b145be15a85d11f911c8e41b8722a2db084410c805703c545ae4168a64a2d31e6411a5167825a0ada8b2c0530109458e01a8bf8a2c3160c0c3511384f6444a8afc561088545762c18155030d456e2fe86eaa2b319b43cf51578bfe1baa5a6c1f518c92d2e59b8bc303e62efa5a0cb4b168207d45a651558a9214ec2634b3981fe2ce289ac5ef226945360688100827315cc09c47e3a29a31243f18b58a29b45340f881f71871454e0a8814b1c6d454630786a0a0af15d482b514f80a6015c135513f86aa0a5c89f514d968607ac5a4481b86aa06bc40d514b899e00ac0078132a29317d430f50f18d9a04ec8785147815605b28a2c6cf15fd439e1b6857921ce427a4e2c6cf138927de79a89f6a2870f645ba511786da445a8a0c27b05d13b1602a8ec4a27f08e41a0513d805202125c8cb37172203fc5e4513b93f22a840fc8ab496672cdc59980fb16a944e630885aea26f386430f91358be21caa72ace031caa091a899c1c105fe316a898c3350481077e2ff805d03bd44be2f886eaa1f7197c87d512d89321542895c781106e2992894c36b20ed449e14d83409e73014c79c510da21a449602a815e903700a412047678ece206a88bc22104d6360c066865f222e4382891c05500a6061a890c0551f1e002c0af511f84e209ac2fd911d80ae078288dcba316ae03e45e546899956329c3448ca8a233086410880571c9d3ece02b8fb2a00f009c80351179a92427a841c151210543fe1bf90fea22b0df46b04bbb8c9a) (q (ReplayFast.packedGroup 6 0x266c51482c513722962162c715058a1ff44e089bd132e19ac538499b867a0ccc13687151336296454c82c709b6265c4e4866b138d266e5298a5c932f265c367899a94a70b1438a84db1392271c73486ff0cd2294c40a8b1a9453299c5144acb804a085c55fc5cb15231c6438b85ae94cf1c542cd8734949b2a2452f8ac70ffa2b62514ca29140e2bd41ed8ae4945328a44fe83e515b928a61eb83f113fd0bc638b8715225d00960f281fd040e00941e992f1162628a482582f0947b28f457283eb160d0bc698683d305e24c3c80482f1261e12e497b833906660ba438a86ed09a22a1c5508a4d1cd22972521c4bb0d8128a69788025040e28a4521930f1d06299c56c87031661299e37e86f515a9290e985930915e928a6589802507a6150c2a48a2915c528f61f783f515c128a658992f1004a081c0fe805907a600b438c833d0a9a0ccc38a83390a923b9c043810b04d6027c009811102422afc5149307147928a61f58a6715222b2c5148a43009a3ca401080911e7928f65708a3d08a62ba255fc5d7157d2c4e01283d316264c44274903ea6232ac401292f107ea2ab2984c6fb0e0e2b62589d2f1004a081c986930909d62c4a987d30f07be0fac56e530f95e20f645704b1395520f7c58986fd15954c26984930d95524c2e1f183df160d4c261e98ea0a5e3082c55a4f0580a63c12012c20b156a009410381fd03ca4bc2983c5f90d094bc634192f1150d4c1655086fd15894bc69788aa0a6072af42278aaca5e33ca452e87150dfa2b143838ab105e213ac55492f10dd90096103820b0f822ad455087031582175437e8ac50e0e2ac47418aa51b3216dc24d83a5097600945265301957a4bfe3468aaca5fb1a3455492fb8bf22af297cc7190e2e175c2d752f78bc2178c5464aeb8b6e16d45755033885a16ec8198484a5eb174c6aa51df8bde17ec10946218bde1a7431041c38bc6070a391c57906d637fc33787810e450c6619a91de84b30d741c5831904b1456606c9158a1ff1c5487f52f385fa473a4f6c2a713d94bc615f8eaca5df108c22452ed857e1a0c7564e358bda38d269dd0351a75493e2b5924f017514e62a3853909894bae2bd906ea5d307cc62552e7821a111a972c5610989471600791c4a5c702fc12252e19b2216326aac55d0a323552124c355034609228ecd1d907194b7e34988170ff54b761c19256a5b717cc1e452d986da41da8f8c34523e1418606c9060a5af159c285858ea5ab0d340b750e580ba43920bdc36d02f54b4e1b58a26a5574aac1f983e719013d4e1868f52a28f156c8a3481d808e20724b8c01b12e1260e1a489829bef08a46fb505986d64162903c285240d2b460318ad0a5a30cec01f86390652091a967c01b188928ae1b68a2aa143018c850499586ce2652961c349258548160b39204a0f715ac83d858ea59b0d841ae835b13352dc65b883eb170d4b2e15a8f63056549365e5924d18c54b260088132a58f0d3c0b852c586460bb24c1c34f13054b0e7968170a5832d540f48c60a50f172494352bf99062d541ed8c8ca57b12e48af52bb8ba60ee242bc56b0ada215a95cc27f0d7a1aca410c35f10414ade3fb8590a56b003400380c28ef71dec2c852b38c0216ba958c035076931ae21f8c6aa55f36b427c52ad845618da955cc8707b63242954cca716ae07e463a528399ea2dc49418b86a54f2d645a883d916a54a962a385390991493e9278836a0f741ec3fa52a3865a0c8c15a52a18ad60d846fd529f8efa0e3294ec11902654a6e20a83a90b5d4a668098414968b1f8c5a29297956a27e494ac1f1150d4a4e1b08b24a14701748515291866a09ec7cb528f9b3a085a931c00b04fa04b48ca5055818a06bc82a89ca9efb12447be41638922058a43ac27f24c521a643a90c310d14a361f98cfa9beb05946fa528b8aae1d82944c13305714a1e01a83b6a50b0d240b84cf599ea34141ed8d12a5070f645bb4cf587ce0fcc67a528198ea2d5c0f98c46a4ff174432d4d8ba012111a3b6ce9f1b1604fa0a3c76d028d490630090d4a147428c7d2876a88ef11dc9208858a4fb2d540f68c6091fb18440f1447f88f611fc47e527b8b8e172c15a52798b920eda93bc30f0e7135466a89174a4eb0dbc1b88d9c94df0d3c537527387361ce2513c56b144d49c66238c6303d22d5a937c1a9007949b64e580c8a4d702f40094f7d84fa3df2934c5d1207112f62d184bca15b15b48568174a4cf36b413752658d7e0ad2931c6bd1c714986097808489671afc15d44a78966129a92fc5cf0d41459e35e9166a0171d940b84f938eca2bba76dcd0b1a3a0f9c5be4ea386f61caa635c5cf1db5314e1968323057530f613e82ba987700ac15d408980b200b4044477b8ef605da5b4c56d215a05da5a3c35f20152456285851112292d1614f8ea296831c5413d8f9290b7227417e889e83ef216c5a38b4503d607dc5a04b4790b607e40f78b40968b2d140f88c3a90b7216c5a381e703e62d025a3cc6b03d22da242dcc53187a07b45a3447788fe11dc42d525d8ba61b0292dc5dd0c19496619a83270575319692c8c5b18ca07e45a45259a4b22d640f78b4ea4b307c40f68c76a4af161c0cc52558b963db2929c05b00ba450249dc555127549467df8340a49f1ec42c8524d84a232aa925c5ab0b461b02924c511111932a66548ba30462) (ReplayFast.packedGroup 6 0x167455686a30836286c2d080250e2a16dc70687c10f963654341875b101207c44b3813f15ca2784343925a827f07c453689970b6a2a542f18045038a0afc368813f197516d60f88a6d132e167c2ea8b270dea32ec37985b48d47286c2d0802512b607c6536859d132e2ad455c81f10ba21a8a4cbc9971346167455449a3934629b24ecc4531481268e4d18ab513b227e24f0c7190e2e174497d85ae93bf17e42d749d993b2286c38b89df13c21c0437d8b2716622b9456e85fd2121278638c854d067e150c29d8b17163a174437a9227163d276602c802d004a27624d1c9a313f22ad401680250e321c5c55e85f90b5e175402c8ac10e022ac44ecc4050115268e4fc8aad143616844d185d50d16197c31c853b0a922a943508ac1085a276420289e11561268e0168aad0d16197c31c8a1b004a0ccc38a859f03722a943508d83085a279c33789a293c3131424e89e092ab2b1c19983390be217d4580895515192c2e5888a8694db265c55445b58b6a29b256ec71924fd265e4cb8aac957f1c642f787150cf5265e38c871515d62b744cb4107820e44f24cbcaeb154a265c216842f157e1a6c5528997085a2ae255fca1b15ca2c8455f8af4932f2ad450d899715ca2bac1dd85a1004a0cf4195871515ea2afc0508247161600b48c94b0b9572105434789d895eb1c6419e83330e2a19ec34085fb04d5265e55a8aeb132e2afc570c45114752afe0128fb1143e2a1c55f802503e227e40298ae0932f2bac5528abf15ea265a57cc5fb0d09265e22885a1004a1c5c55c8ab5147616ec4cb8fb10f822a1c70a81f103de38d44fc8aa109a2023c7938e2695eb1a6c5754aed80a600945704aeb889e2af2572c71924312b8e2178a1e95c3041c7dc4add8bde1a7433d4abf954a2afc55649978042265a55fcabf085a10bc0128ad5943e2a0455c4abf804a286c4514a5d950e07bc55049df8baa277a507c7170e2a17fc16c86ea9407126c09a49fd8dea2b024aac2eb03da255201bc0371ffd277e012871720364554360443395da32ec2198a328cd719b433789de8b430f4c2d08a0f1b9619ac4fe83e107b62b824feca0307aa27f2335c5a107a6283c6e5866b13fe2b741f68af0941f0f4c5079009143700942a6853b1435283e012854d0a76283c50dc4451502110a507ca1b141e16843358815140d286e50783d3004a0cac29d8715067215243128a1b23b6297455f84c9056e166c9394abf8b4219ac25b8a0795522afc50183dd140d2afe1f083e5160d2976507802507a6189450d8a810a9a14ec2214a1b804a153429d8a1b1566111250dc33d0656286a507ca0f0b4219ac505ca0b15f20f845854a0f8cd616844dece2314060f9c57845a18cd62aa42d08aad07aa2a922d0c5a10cd60f4c0128ab31b96023419e805300ae0cac8328aa906660cf413587150d02266e51d8459157916861e985a0902320444cd8af507aa2c1a4cdc3e907ae2bc2408cadd15c20f74572466b87a620444fc80250cd5204657187c48d47167c54345a1804a3f6a0e3c6a3059216843ca81c68f8b167455a466b80b23f6a2cec5cb139104fe38b87150bfa19aa012c13f0b3a0f4c74580248b3b167455645b580861ff22ceca0f027e07fc0f2859d0b6a0094300859f25f216c455a868f0c1a20246ca85df154900960128aa88bbf007462c45b5a342009409f8aa90b3f1c6438b92b28b3b283c09f81ff0e321c5c2ed92f90b3a167c59085d10b5d167e09f81ff141e176c97c859d0bbe009438c854d067e150c29d8aa9158a2ae42e892268b3b16743478ab48b3b2a942ce859f003a10b41d187c510221902012c0250b6a27e2379c4eb0de516d609f81ff156a04fc2da92f90bfe266c38187070dfa2c7c4de8b3093431a3455e499b827e07ec55045b593362a94560804703ca1c5c2ea87fd0eaa3654360849b0b691bce38b87150bfe0b9c379499b954a079409f81fb07ce011c40e899b1341296638b871514b126862f08e9f0e061a1c4d04a598bfe1ba209fc13f150d0b1638b8715058928a638b871522b504fe012813f13f11e4e50183f5140d0b162fe84e70dd104fe52c813f03ca0b141f38a5d15821bd455f8a29158916d62db83f31d7904fe56a8683100e29642f182c503ca297409f847da5f211f42da8ac088fb2ab41fc92fd0c1904fe1628a5d15aa1a0c40387930eb21e3c6ca8a5903ca2bac09f83f907e62b8209fcaa50bc61834022801d027e01bc23e8aac95c70fe45564ad583ca0b1452c85e3008a071415f87170e2a297456086f50e022b1455886eb0e922afc5544a5d8e2e2972565d2f90e2e2aa455f8a5d15812afe37a8ac50bee4c0a538c7531c2a38d426886ec94bb0a9c4f44a59858a082455a4a538736394a162c025058a085a514c7170e2a1ba437584d1057e2852162c2c50a860ccc19c85490b96272455f86110be20bac51487150e6a1cdc0c6815c84e729942bc82729453299c27c4a159d1a38d2507c02513f1272638c871723d1271e00b8019142926f62eb8717103126e62f982169343299c566499f934219a44cf499b90161d643fe499788660e8a40cc4b70d811ff61f98f2e8cd7139c37942c586720ccc174802503ca150c2a4821705e22b2c2ed86110c2617bc2f98503058a283c56c8a9d14e62c0440c8a67163d0b1619e833304da0ce41748aa11552))))) (q (q (q (ReplayFast.packedGroup 6 0x1b444bc4ea780b23b9a521c0250e2e0cac19c85c71486472a74fc02b1c210e3e239838e9d1b123428c84c49b6f091c12180931b6d3a0e1bb822104f6358c844816925a2272c009925323c139b61ba919c9cd30cd419382b29c4f00ec5598fd91f85389605b926a9137227c181889a9c47174403a4e21889a000a70fc00b1cd93836353920a9b230c041c64d49a0b235246ff4d75860e0e3251bc34925e51df62ab8a370efa33da695c0e506fa36923edc37d0fb533de1a487c498f30dbc63c4cf58612376a65dc3711b05324e28890c298f30c243b54b5b98f24ba45ad4c6d873631245ac81f318ed2d361cd8218966335d459881e7169931661188c9e96030dac33780d120ad2bc619e8b0093b32bf44ec8af0983f02fc2224b45a5823112598cc5b03d631da596c0e52129290e52182b2964f327464183d919192c8e1b38b24964304240014b1f86be45d258ec5690b192c6e0c4873c962f0d741c54b138b0e1cf2588d2df0b252c2e80587f6960300941214a75869e29d2576c025067a0cac1214aeb86920e2a572c50725c247421f3c3e716dd2b2e1bf8aca95c71df41c44ae19f261fda56ec4650b212b562b084cc959f47443bcc77909491e7e10e80d90f3d2b2e33a8270958f0d841a291ef23e51dc63b8816e953309ec184836f05d12a566c8859282eb03340ba4a8d84020782538cd0f1a3e34ac7538c6c94db333c26b8c2694a715ec27c45b58b6a323a528c57b09f5291e6498c4304622e7a520c3711c4128ce1bd91e4945f33d41f283fb07e233da510c5810aa1286e1eb83e316e51dee2b683650ef527b615f86ea87e70fcc8a149e78b0606524f0c3e907ae2dd24e3c27b06aa422a4d1c7f70b25252606790e08f8b0d841c446f580523de22daccaf09b6307a07cc62b0c5e09c2035c0f900d501be02080fd07f201ba2d0c5b90c1912e695592a6896f17345fa43a5805e356a19fc4c720fe13220f8cc9d03ea31ca09fc0270749022601d802521d24362012caad027e00941c2832b0672022419f81f11d0612e44cb82b683e312dc0f88aa10e0e2ac22cec3c109f114069848ab0896f0cfc044813f0bae009429d8549011e16d219fc13f0bae0cfc38c87171c5e2af409f85d7011214044a4447d95522b142698ab0867f04fc2eb80890a021bcc09f85d70112387c558813f0bae022428092f90bee07c42d0833f011e2aa45508a870b3a2b1219fc701158107c6044813f03e2103455a41f1827e372c044802515660cf4195808d20ca189455a40898dea1f1437a8aa9027e175c2cf8a87027e4be4012838513f2175c2cf8605096e268c2a1853b0e32153419f9227138e0a9c37a80890bb6168402281f100de1d64405847c938f1bd44e387c58f8a2aa24e3c6f5155204fc2eb87190a9a0cfc2a1853b244e4c1237ac3bb027e4be401283850bae1c6438b853b0a921bd42fa8e2f13c2106480489c722760a9c2da49c7804a04fc5598dcb1f6e16844e389a112bd278609f92f90dea17fc38c87170bae38bc2fa8997138e113c59686fd15a5271e2278b22932f166c529496d8b0e1cd237ac13f25f21bd455a85ef15d51bd637a89f90c0a0eec09f92f90c06022401283850b421c5402384b712da265c4d1806f002e2b524d1c089004a03fc56a49978ea64bb4538496d889e2a6237ac13f25f217dc1dd8ac50dfa2b2c55041f18c0a04fc2eb8025003207c45408cbb14a21bf401b8ace83e304fc2eb8025002e271c01b86f4811307c44fc8025027e2acc31c833d0656091c0448aa9004a04fc5598639067a0cac1238aed15c10226012813f1566100404480bf1b95259e228844f148d1a8e27d86ec8b3b07bc75341f18c7207c42ce86a28deb28bc51986fd1441167609f92f90dea16743e0c5f90d411bd609f92f912ce009409f806925f20e142d084190d4217ec25b89608d4707c40348639027e4be437a87c50f82259c20c86a292cf17bc3794949889e2aa23e0c68b156a17bc55e46f583e201a431c8025027e4be41c285d70c0a1a3c35184190b3e17e4302833d06661c5425b826d12da25243378abc8d4704fc2eb85a1004a153429d85491b9640244af8449227627b42efc0371e1516d601b84c8896f01a419e833f06662d1489d41f18b3604fc2da81f11e1e04fc012838506560ce480984b70972294c15b45b58b3614940f8c639027e4be40128ab3007615342a1853b03e2112405f80b90b6a402495e84b71aaa177c37a85f70d451bd609f81f1004a2acc2a6853b0c72112405c85b52012177c37946a38d4643222efc13f25f200941c283c709d23df46ea45b5804a04fc55981f10a9a14ec31c8449017202fc97c803b0a8615241fe85b50bbe1bce5758aa88bbf17dc28190cb1fe516d609f81f10a3a0ff420480251566153429d8639089202e405f92f90076150c2a485b50bbe17dc28186a3a196064a2efc5430666180c2758187032516d609f92f90bae009438c833d0e2e150c19985491c5e17fc138850300c237540a781da83e3372c28d9012827f29b42ce8ab514da07c42cf85d5004a364c09f859d132e01a45568a1b0b422a942168ac10b6a44ec16c8e248b6b256c37a841b058a2b120f8caa5155a04fc2d0899714da167455a868f0bbe36544048b0a827f2ae409f8aad004a2a045718aa4827f2a94536859d156a265c00e806914da) (ReplayFast.packedGroup 6 0x19ae018900288673a2c37984330b831c6438a8af888670a2c7458433137a070c1458605004a10cc10c913b12c110ce14582150b82015c5338025067a0cac199859b1dce149c1208433021609c434d82c5130d10ce19e832b004a090402b87190a9a1c5c29d87150a923be40468087039a072401785af0dd6111426685cd058a25e421989848b833a2c4f7447d805e0eca10ac2151d1611f2280c01b1da511f60e1828b042a1c5c2a187150a92208c2804215851611f43c982148b432974450421583860a2c52e8605004a085423ec1c3004a0a2c302821114ba11f402a808b005e28f4450447d83860a2c199833905d214042a187150a9228a435142f18e2e14ec2a486c30cba174c263428d8cba2f6c263428b956a070c38c8717051611f48e582f114ce486c0128aa114f60a344fc8aad03e625341f683e1154a38b455442f18386152438b847d239614ec17885c9098a2ac45608aad051a2a944fc849d07ee26ba178c0250e321c5c178447d804a1c6438b832b06720ad493d8a4305e327242d785f505e2083c31242f1940e184475e895513fd0b2638c85c50ca50a360128aa114f60a3456042c5804a29ec50f823115710a2e55a833d06660a2c16285f5040a41c4046810b04e21a7457a42c583860a2c16283330e2a0ce416482eb0d9a3c34374815505e21a744148af50b920334408893915fe2422178c28b03860b14164833906660bac78686f2859301542a1854905e20b247298ffb09f205740af81890016021a164c2f100aa1c6438b85430e2a1524164800b1cde057c0c5818d09f202344d28736859301540458087031e486c39b42c5858a00942a6832b0a760ce42a4859b14ce290c293869f056a112455384cd00561b12145c1c3058a15342a183330a760ce42a4828b1d42166c5338a430a4e1a7c2248aa7099a0b2417482f11f76140a164c057040a3c22145c1c30a860ccc19c854905160bc437482e91d1613ea145c1c306660ce4176828b058717d4102911c851715242a184fd1ebe070c14580530216023404381e5005600bc012833906660bb440889bf149a0b0c60b8a7685870b2416182c715390b265348a491d0a2982145c5490a8613f40e180250516315c55081e7150d0a2e1998543030e152427e81c305160cf4199826b065600940e182c5048200ac164808b1ebe16842e48617102211f22d0cf5f0a9a0cf4195802504821c6438b853b0f0a11245538811227211f619e833304d61c5457a866b15790b267af87190a9a14ec38a82c900ee21dc40885c9154e1e1422442c9801e00ac7af87190a9a1c5c29d8549011a0b2409b91cb098a172455385af0c22195422442c98386009438c871706561c5419c82b524f63d8c2d788290c2220443358ad314e2259c57e42c5804a0cf4195854306661c5419c8549005204347b5808d010e0794006800f00b2015402982e904d6061c16284fb05e20a2c7658131256a06440c9842b24f608bc4a387331052204462b85c10cd62ba2145c3330a86061c19c82e9004a0b2423e8a5f14ae0a2c524447d804a2a8423e8f83149e0a2c53f447d804a2a0c1458a548593009419c832b05660ccc174847d15b22b345448a5f09ae0b244d5447d88fa2344441814511ad11f653486ff14e50b162a18ea10b360bc486441c3804a19f40e185b914f5070e40c8a0f105e11f4162867d252a16845438045057e00940e189631012201c4058dc71c2a1d641cd8997201e2a0a4cbc0250e2a28a437684d11c6a29f400d8dc092c7178c980860c8387283c41782c50cfa206494a85a10386009438a86d10426258a2d0c82f141e11f455e88190cfa0b1401285a1141e2a1a2d0c04514f617740e28683100e4bfc2d0481993f2070e33e82c5105e283c23e8819004a2a1c5568a7b157a28ec4d085b903d6094402581c29033042c0298025150e2ab453d85e3134207ac2d08087101200bc0148d95154a39fc50f467d905e2ad2162c82f156a20bc1628aad07ea2ac2162caad1e160fac1628aa5158a27f438b85d3103111f655a8aad08fa0fd44f6447d956a009453d8a8703d61c5c33e8aa9160e28542688f27132e11f2583cab50e2e1c5415f8d77158a1bec4f6c997156119f60128a7b150e07ac2f18719067a1c5c1998715205a17e41358a3b0cfa012c34389970b422ac440386fb0d062b144f681c48f271e4c1fc83fb160d283e4178ab5132e2ac437d8a0f1589282e4de8a0a9e172ad44f7caad07be2aa24ebcda906161b124d3c2011fa926262fd82670d09251e012833d0656090476a8af0905f20bc10186250d3a3a2c379c6f3155921de49789631a92251a417c719067a0ccc38a8989105e17cc816869d04d619f2417c5f30a9a14ec2a48997105e38b43ae8e75098a110c5588aad15722a94560842d07d212744eb482f932e08340f2802515622a1c5568a7b157a27e42f383f700363fbc51d805f105e21dc7868ac50dee2b042e389c890ef009453d801b008a150c2a484fd05e20afc43b8070934b185c4e44989932e26224cfc025150e29ec0f489f893131c544c4869d20f926264c48aa91d7a1c542a1833d157a0ccc136854909f23c2c23e899f134a19a44d3499f8cde19b44f7466b8cd6267a785c7190e2e486a75ec6250d3a4c0a4c4c5430a920bc437482db132e13ea374c7170e2a17c437449799312)) (q (ReplayFast.packedGroup 6 0x422450e80c110361b0424d80350a7a04246b1822f0ca61cd42d4862d2522079466c8ffd07a61f4c0b98e9302fa061437784a709a213143b48c4515ee30440a38b6e898b13143b4ce5d10a513166228c3318522fec7428c2e8987042411f82b90b9a4224315869b0ed23f4c0c944bb84e201d413544a989760dc41628d610442130c6a38a23036212a4262465b9c7a25e48bf44c58442130c6a382b1058a0dc48448033143a0d446b18ef5124e166c7218cb689870ac41b8822106a23bd4162829b211208fc15c85cd098602e4060843f0c92494450e8faf229e0b4c03a85ef23be1054598892712c2166c32d44c385360ac411f82b90b9a12ec1b882c51ac6194c07c80cd124e0634398889311d6130c49544bb8e66249a158c37106a208846b48241056206bc1628d611f7e358c8bf80df1fb2131425d90891fa62192262c1af0ba20dc47e38cbb0c5617bc7d744bb86e20d4411082411ad206bc1628d6105623efc6b1917f01be3ee425d44c38da22bfa25dc2c506e208846b48d63056245fc25d8f250bfe32da25dc2c506e20d441108241035e42246b48d63056245fc7e98fd90ba232ec63290ff09850ac61a88221048206bc1b882c51fb217446b48ef52112453c169853d110618ac71190ff1fa6038c7d785ef18ca219415884190976131432d892e90cb166c0c9453d9c9a017465d44c586e20884169914f1fb20d4412085d11ad2372c20c869f0953452470c8cba85630dc4110914f06a209040d782c51fb217446b490890c923ebc0ec8a4119763f4c87f85ef18ca130a14dc221058a0d441b8829b1ff24b441a0429b858a0dc48448221006228742548d470362068c7d08371044212a46a38351058a0a6c1a0844d05620b4e02f806504d50ac611084a91a8e0d441b882c505360d04226853d05a6153c2218ea5229e068c1588419098a43b45008a0507ea2822262c3710442453c4b092a91e6a283438289fa85a70dc411084a91a8e0d44162829b068211348a781a3056214f42a581691d0606c40189089143a4154169818f04d604cc2fd8d9312021314456851b0c4621944fb8960915b364c29288ad082924066c989f51b961064456c69d229112a601882c506e242241108a1d06a218e4315803f1dea12a421f85cf05a6268232dca2f2506278450d8b6c8953196c1b8822100620b148448a1d0d3635e41b8865b0b8a0b148448031044212a450e8725196d12a611083710cb61944169826b0b8a168c1628639007e358c0189089143a1a6c11f865f0b3604cc4568cd9021a47dc0c980970e6a161425448ad8b36141488e8d93082a1c6425c895f12b6257423c8b108e3331b438c81f5232d1c665a181f9187d196e1b882c50c7200fc11083511dea00c48448a1d047e18ac7d790ff1c5e17bc5208b3104223f4c261c37110fa12ee88b88ac858b0d4419c8717004a0ad41628af10b9a1b041a88339004a0acc1b8833d058a09044e582b515e217340e187190e2e12ec261812d143a150e2d786f30bde1042162c65b06a20ce401282b302460ad438c833d0a9a1c5c38a83710a86063439991a912021b0409784c3025a457c4d282c513222184499898b24021dbc8a349018e320ce41a88025056a150c39991a90566153429d85d30d7e110c4c282c51179150e32d83510672009415982b50e320cf42a687170a760dc42a1866b018e09c41358e2f1202174c22145438e2a1cd41a88339004a0acc15a87170a8600ac09786c124f6173489d8219130d150e1b883510cb60ce401282b3056a1c5c2a1898f025a04540c986c1030e49ec2e682c51356099c35049ab84222cc44a2498f86e2196c19e898f032626ac4d7cfd304e1263e1a88339004a0acc15a86bf0265261e16289448cb70d4419c802505660ad41b881c30e321c5c38a818f0312261c4c7812f098604b439a89970cb626ac350860f0b5d26ae38b8b2a934b19ac50e89a19c5e09aa32dc719067a153429d865b0d3628742224997804a0cf457882410d3628724c7c351031e06244c38339004a0ad438b86c0930f0ce401282b3056a153429d87150ba649ec35f85cd0e6a2bc422186a1130a197c16288bf1b4e24cc1b6898f131611945924985a4da272c9644979801a001c06249679fce05da4b1c55d074e365c28f8547098d25560fe911c929b156c05592c292970ef42868d16928f0ef423049398b8e3662081d0b502051f8624a814d09f9163637086db0b5d141e892800b1c21129628384890b1a1f842524883844209ac6b88e2304811dc61a4877119ed1de63bc816e90ef353c6ff482fa0c237fa411c55902522b3a40cc2d71d7d204611c823d0681202e2f886af0b5d201e2be86808f272acc93484468f0b3c7c855413f8b86127c09f475980be0f2a379c62b13bd1b2670384ab0d9101ae020801700d51ba62a9858e8d4715ec7a7467d8c5a168604b84288a03082492a4433879a16a421441478086044c0a3850085170a2c5f984511a290a2e227845317c9085602c8f4a83870ce438a83330386085421986a30dd219f42d0828b0c0a00941088fe313791ba678682e90e911a8e0e19305051519f62d08433042a0a2c30281c3004a0cf4199821104d64c1433e8a870c0a1c5c51d8251157a3c9c2738f0a8cfb070c145843314ba252a2d0c433051618140e180250422070c14584330b41) (ReplayFast.packedGroup 6 0x235e18188d688d3033c2bb89490cd211a208dc11b04d505264ef85ae800b052473380049e1b04748b84cdd8cda3372785c6cd0df639e4749444d8cda1132769d16b146d3af61bb90989d773b1c35791a69d630d340b84eaf8b4e3d62752c3ab088d3a3628f8faa9d0b15d48d14ddf8e2e377a735c1a31a8d39761be818697770df40b2864f06aa08845dd8fd91dea2bb40608b2b211226ba3b3c767020938e620885fd1d8538d673e8e928fb341243ec90589c47107422f4dfb874e1494952425388e6094a6a1c1c91a85376e32f8cba9a8728cc066903a8f3319bc232905a8e9b15dc33680d91bfe1d342264235a46e18fc0588aef063a1e6411a4b0d86c2350c5864d6184424824512865f019a113208dc11b1ac1370618a82ee9b4f0d841a38d4320b135e61ae8dfa9ac301840af4d3b965609c267ac4710cd24a4a636c22106ee358c88b8ef515da075c8484a8595c22a1251cc55b06da25ac51c928498d30eac8604c598ac238941d78f66982f17f460b4c2d8b1a2bf2614c0a12585309e3728c78982f0f446f98c1180be28425fdc309028d2fce1418e8097b747048c24573869205142b9896696db124c7e64af99d2612342c28a1115f213f2592c6e505a52c761ae90f8962315c48d14b0b8b06432c0c34b07874e14e42224afd8b0212341c090cb1d26061c2258af98a06146c8164af586b62612578c3810dca444a574c2d30e79118e3ec846281bb038406e801295c7427c22990e095b3108c2d74ad3a26a187252bc57b14ad2b3e01a8d5a959b0f241e585a3000e0ed2564c5fd1cc92b160178059010d208e35d8822958716542d740bb9a9e1e043d9883721be1bfc05d4ac18b0641ba55ec3511c652ae62fe8214956b069c30b821895631af42d74aa99fa6061a552c2d705b242c2129ca830a5a2c020e0c3630382094a550c1a322312a76796816a95130bf417c88d2950f079c63045c3804e170a541c36b08e619bc5924a7f8736051a53ec34725411e8610e87a094f7286c73b4a7789ae134c6134a7381ca09ba538c483216d29a66138c2d09a630aa359c6b31c7214dc2a384492025177e0fe85de8f1b173431685ae8b871e342e18fd094c301347574a238076288a52fceb50a8e46aa3cfc66f0f3d297664e8c4503d6318251ac023146902462bd83d0803f024400f4a5b86aa2d0252bc48d0a3213f252acd93255d293e10b802d0421293617182dd068129262fd82671d75290e14090a4947b01944fc4a3b8bae00da51ac113025528be88491aa94571cb430f4a23854e3f7a3e1c01d07e21f0a50fc23b046e3b1a50dc00b000e057a2efc02d1fa9023e04782070bbd28561228a13870a111a0f8c1f11889283e1a487e6941b0c0c4c24a0798b22e82166c34505990a4e1a2829293ff0dec8c6495b88e6256a408c025102127f60b2911487e70fac1f94319865a0c624fdc025200927e60128fc68d331a6491c46a38a321a8a3f0c5830fc10b4e1bf82d293eb0dbc67a49ef8aba3a324f6c0310d8927862e38bf482f715e40bd467d887219f24efc6491cd527365dd8a3484ab0d8c12a42758bfe09d2166c2f705990a4e1ad82929393170c80349bd865a4a42165c345059526ae2e29222934b009489f424f86c6093a4d0d2f91f89263e13f916693170a0c35949878922131a4c2cae30b1d21de43b87f4915b02fc87e419f86fe0d02059c8ad21bd007e00f80b3033d25ae2ad92c292bf0d2469d495d88e645324adc0d12515255e1a68a1292670aa4188492f86ee0bca480c3490ab605ba14dc30b053522b63d98d4f105a22b2448c349112122b687091af213d1ba628886e8912315b42ab838925861ecc0508d4f02f20334087487184a23182412c0a902d51c36386882507192196209820d0821215e1ab83408fa711cc58e476989d6149232dc389104a1c3a2b2d16b19ed151634e826e8a7b313c63481e916bd130e61f8b4f03d2316a254c2f707191136233906a871f069410742d38cea1caa162c5f31e250ac6235847110e10a6e0e48dda828f0b141b883510442422414d814702ca152c19b854525a2272c15982b7143a068c2268e83205e453c1698e5913ee2b0c158818f017e042413580610a060e3c254889114b512a623288a2871f2c2437e8ac88563051c96882c506e242241108351066e272c50e829b056e0acc0d1902f089a453c1698e831cb22b0c4fb817312d61b5c4ab41738a8a152c27c859b1535051e1628371211208841a88ef51ac60ac405084a9028e351c0d88033143a197c87f8b2b02e602fc05c9251094e130c2ab838f0ad62c942c884c5862e2c2a1c7c557071e13144e6438f8b220e3c42b44c58fea353c49f8eb110f5130e1b882210cbe3f4c1358061030e15942ab85910fee1d940b88317164a24aa253c47108e621420b9c2c506e20d4411081471a8e06c477a82b1211200cc50e8b2b095205cc23bc58708e24064487417384420b146b182b106e235840a38a231a8e00cc0b981b12112287487f865f0952155c4958b2514560d9c442417386e2062432d41478952161c1588371058a08841a88ef50536422411f82b90b9a12ec08484c319762874060881b006a1b040a386470d3e42448cc867d146a1c6430085ff030a105425384771bb1051e1b8835105360ac411f82b904423bd42e682c51ac212a42c384bb0986))) (q (q (ReplayFast.packedGroup 6 0x3cf624689ed244a132c76084f89927495c2c390b724ae2ccc86c8c9311fa38ec55a83b50386074c1c98353018a088c1a08f3d19b21a7c7354f3d8aae11fc05089ed0d56132c28285930fee1d9475888dc91fb001c0d28b4d11fa083a649d257072643642c390b719261cd2720c58321da1542649c5811dba085c89a8fd49507001c0d2838e844b0cd41128f6b05d9262e249898a896b160c25a49e39e4613ea25ac14d1c6e464a1c7cf3d1699074e92b8587096a278c1c741738b020e4c1a98b4d042e33640d38db11e5e074c0b9913a937336744dc49e38a4e42d459989c380f6020479680112131139620184e493630f9c3fb89a98eca26c24c9ce8b13710e3e2c39167071d246e17782ed03fa44c21c7c58724ae0e3c85b44e5880a4a3a1c7c4b50b0e149c1c7861b24ae1cbc28290d906a6139427184e90e1202044c98ea91e2a0ce401282b31235264e25a85870a4e495c1c7861b09d21c24040872f0a0a42641118d69123711cc329c5930fea1fdc4168765123647444e1438f8b0e459c2c39257071e42da067c0cf11010e3e32984b514ce161c27284e3071e00a478a438f8b0e436425a86530326138c2728a67071d246e4f188df218626a43ec89928e134a645a6438f8e6a3c54331838e8ca7161c92b90b7096a161c2939257166602041a98193213205341118f4f048e41ac2138652896b495c2c384b50e12193c8fc909b0c9e47e41a9824704464262384c58722ce1c2492b84b50e5e43642c390b724ae246c01483530b0e0154043861b0326160c541841118d6404c7204a83878213bc8b680251e29246e48d861b251e45aa48dc47f1936324c48d4709a4ae2b9c59984b5072643641a98a8300f602048a68709066a38dc0a782ed05d21b7c37381fd21220912384c241048e377c8098708a29b495c2c390b724ae2ccc5418081096a186c573839321b20d4c2c3819322e242640a683c1044645b41238d691022408480c513988e6326a80cc47317592a0e92b84b513c61cbc23f8c9b12362a0c28744b5a4ae161c25a90b5096a453492b8393166601ec0408f2d2272406488ac4a7193540669248473231912d68bb8587229a456c8b38a9b010211cc92b839321b20d4c84c81930022088c2c191150416090c25a82c92032464e90f905b09f1445688a8baca2ef45348ad84070b0e11cc92b90d922ee42da8c6c0cf179145de27b8dd8a2e30e4c1a990990326088c04f85831ad2153490f8eeea2b74534599915b22d7104c20c80350c320ee28adc58722b6459e84a8192a2bf053c521515b8782161c54d925716660e4c86c83531b3a085c1078619004a068c0d29057216e161c27a8f14a29b11cc8a651558b021cd28a6cc9b0a1e03445e44ecf848a091c0d181a7066a38dc82b8120937326e47ea498b8dbe262a4d5c9ab1d9d3f5610b8fd5041d451e10b820f0b9620a28a1ce371b6d0a3614684c8a27f13fc2498e429e2b158c0628e3b1e2939862c08db11b3a3982801cd8d2006090a89dd0570a05318e6238c6303d6329a89cc0110016484c585512f8b06064a893d27d18e544661a0905b20da13f288bc7170c922bb288ac411083200bc95d51139ff613e2884c6491ac943f602e8053042d43b62c1818702a6021c5858097166541d6110835320ea363286fc025169926be6bf8221042e086413381cd034a26bc4ef92050b5d43661cd9256910708846e788831eb606949028012a1af0dc411083531b1a41ac07c8652a16f064c1c99160906b059c41a50b58182426e05c909983260e4c5855047a08e0912845c1a31fc235a283fc19302fa112a838cd9d1c9e13fa79bc583030e054c79b8217042206940434f378b063c8c74584f8918b014c79b450f9192143c462506b848e174412050659bbe1922830d2050c91416e2a4920d0681415e249920d063e16ba82ac61724392dbe1fd83ef16dd412606c8fde8e1342cc84842c78e120b1c388487790ee34f281dc411005e10626b2c3551ac9363e29b8d8ea03739bc065501983460204944500f8bfa17c420c500b8d363d0c4bc8246a00f04b48d54f2f8e4a401a4f5c6bf1e5d1ba624684f900c63a22297c52f0dd1270e4f5904f1385401e4ef858c964b160459249e993d20912802c3af0182111a7eec6e51fb93f562e5861c89cf139c7ea5003806638f24edc91312ae237a4d8c9db12ae26c250ac0c123f228527ffc16722ed3ff624986489ff30d246bc4f2d9e5a02e400940db81b621320cfc7150442067a7f9d15d1c92104a7f7d23d108d3f9e18f858c9c13168c2d385a5050e38227efc56d24893f767ea84fe9fb708941234fd59d2640b45084fd1850a42927e3c63124292a267e38a8911c13f1e5448fc69f9b055c0a780129f8f0c0c46849d39f623e0a4d6c9d313593f1634d8e929f870a1c2d581e09f7711944254fa18a6e3f727c9c51110993e0e13d82f28c93194432485ae9e5b3cb40094f798dce3dae36f85ae9ecf435c27d4f598dce180a724c3b9202617242e78e4887e7009489343e7a1360fcc1f38cf2932b0d841b589949e9f054c8658e37013d3d2e47682f711bd2aa61be8aa8886710cc2a84f3d8c26078c1074f35a19e277a797c3ad25c93cb671b8f5a9e533a2c8168d829e1f161c39c491b8a22246a649c9e31232324c475492f83ae24ba733c3a70a3e104a4a4c3a71cbd) (ReplayFast.packedGroup 6 0xbc61cd8f6521ca428c178480b878217c427f45358a6a3a72402cc651eca10620edc4730b0e074c92b8393073601740c98583212a061c402815303b6449a0f7c1ef18c120162c19095030e3afc7c7802d188a2a1c6394709a08a27a2329c4cf1f720ae2313c4130b924522272c581221512d620c84130b923862178c39b082a0e1438c42258926253a0efc47300ba495c11280f1011a161c2c18dc503be0e6c89388aa83bf3d940ef90c88593169c313422580ba02345999257073601742c390b508fe31cc0e99127022e32742fa86230b9631140f98b5483a7017445541738b0639042a88009006619f48878428822f07e45aa405d822e03c42c38a9b022e01740299257072643641a9817d03a605cc4628081242603bc71b91430126377c84886e71235074e08b92570b0e43641a982f102e5069e37382ee82e7045c0be85830b0e2a6c02e805324ae0e4c86c8353118a020490980ef1c6e450c04982411ad2416c408906d09fa1394281405d822e03c42c3925721b2045c02e817315360d4c0be81a70a36186c83f90fd169a085c909915d1c6e00947639070834f045c0be92570b0643642c3805d02e62ad43978a9b091a0d4c0d385610c9e3cd48fc92132286017c83790c90a0a1b347bc84730b261fd4416892b0ad61c74827866f1181069e08b817d24ae43642c3805d02e62ad454d839306a6069c909915d1c7a270a0d3d2570b0e436408b805d02e6155c0be8583156a1cbc47e847f1c7a069c83790c90a0a1b3425a859321161fd43fb882d0eca276c969904f1181069e02f8d9d1b7a085a0b9c1a701e212341a9858302fa05cc28d918920fe13ec35385fd2426457402f8649228505ce0b98999132643220d3c0f1153612341c983530b0605f40e9851b09f641fc02f921322ba450c71b8e3d048235a40128811026212dc83684cb07fe069a0e9c17d0b0605cc4cc81d2834f05f41c98353169a085c0d381d1044a3b1c0e9caf90e6905ce4dc81d32191017608b925721b2161c1648353153605cc3278aed23f21c24329819300ba186c87e8cd9228604d4521405d86a605cc3278aed15361c2432991f9156a484c8a1805d21fa420c8a382ef13be202a384c1730e12149c30d8fb71f6a085a384c80502e6193c8fc872f06a603c42c192132286017c87e850f89fe13ec30884e189261baa1c7c1351f5905ce078817306a60bc6909873502aa160c88586e520f20bbc19a805d149236da0b9c0f105e2201454d839306a60e3c27287350b060e4c1a9866302e6083c309861903463cbc89d438f8e6a160c3318217041e184c30c81a320ae3cbc27e42f18a4e0bc2164c50f022e495c1c990d906a6161c54d82c9156a186c87e8b4d042e00941c7865303a208946ef834121220a046db438fa4ae143c164861b21b2085c6ce87088593161c287811724ae436416480f115360e4c1a9858302aa457471e89ab14ce13843098619044a091c714838e89c343f438480ef09c2026c83449aba2ba484c7f98e4900be106c71b86191b6e377c379838fa2161cd2164c11701e2495c86c850f1506045c402858715360e4c1a985831c7a484c09982c909ca1c2430986190e6a411c0d190570a0641b47f342c9a4262a0c1c983531fe6392402f83c108360e3c71b8ecf0592068c88c450f8386045c86c92570b0e2a6c4d5850f156a0d4c329915d072638f490989c3938643f410b8e3703a236dc6ef909093871a7c3088225048d194e02d817d1c063954526869f042d143e92b89ab0e5e045c86c88fd1c7a484c099850f034639a46b4450f88fe194c49582530a1d26ae2c38527022e43641788dc503263f7439a42f19372201427f81d3942e085c2f88fd4822f495c2c3811705e2270c92b82f103a6193c8fc81170b0e26aa0e9c58722ce0bc408b81d321b2495c2c381c30ac212341a98a9b22aa154421290b721323a7c0d29005241e0ebc26686511cd235f436185ab22d92fd624689c91c76021a550c3c11eb10bc664982f093331b9439a42f1a4ae161c17890b6896b47b45fa861115410bc60e9858724ae436408b84b505e2146c282872f06a6015474f8e111dce0694120847f1cd2164c3fa87f7105a1d944ed904f04a62662362c5fd23d90bc689790b7091a36c430d8e9b01022a6c1c98353032642640a682230d8a0bc47304e9b83462a841088d9d09f10bc617890229cc3186c24684c9099614ec2009193154213e26d8c393135612340d280290326091434f8f3695ef088c04f49c9805e00ac26344b5822e074c92b839321b20d4c2c387350b0236c423984b50a3626ae70890b6896b1cd44d590b706a60e4c39a85811b6238ec04383d315361234730871503ca3d3c27c8e9b096a3b2c4f68097034612b462289c91fb512d61e98a9b09360e4c0f28353045e064c84c84b5012e068c15c84ab188a2bdc7edcbdf19e6116467f4f4f880e100410881a3034e08dc4f683410d56132a4d5c58106a60e4c6d890b70b0238ec043917106a60f0427b8e6d13563f6c33f4e3b80aa01648374db18052001c0d28db1048a48d48234117822e161c92b90b51665045e2c39167022d324e2c39166822f074c92b90d90b0e324c28d81170c36085c6ce8418822f2a0c1c98353166638ec28d848d0e6a1c542c08e61042e083c30c81a3046e0d043558f3d20de3a2476081170995)) (q (ReplayFast.packedGroup 6 0x237c160856914910b062aa88b1117e0d241ad8b230e2615ac92784e70cbe1fdc40082710ea2086c3e282c10641237e1108da5016a45fc135865f1ad206fc94988df059623b22b1c55511f623842b48b2309ce197c3fb8da50eca2bbc45944b3a53e34f20d6c58305a61b8436d8675164a1cbc1be816501ca09bc3ed8a11218a36b419a832704523e8c27890cb0852185c0d6807d03a608642b18311025e12ca53ac165212a0554535c9e904ba2a624d5c1a9043114b67e389ab08510d1e041810e863b0d1c91b831d0a590c66449831914d62c4c23b856d14ce15b41b58477150629fc2aa856d0b221fdc3b288eb11ba0d947588a751fbd2a0e2aa84770b221fdc3b287f50fae0dac2728bfb0cbe237420f845f1d6229d606680a121ad29ae18c872f1f3922ee57788ba94cf292445e43199f3a0dac495856d06321194524c55515c2164218cc8bd06e215b411092010fea139a175c673231d05d60e490a905d604ec0ba831894870ddc7194a3d899e46d24f2c1d904dd26ae114826c9347037c07180129333038c0e5826e92771634169484b9ffe004a2c5c5150b1514b657780b122d10dae1b5852d118d20be0aa8c788a5b14b4019836b1096256c45a452d86d6231c4cc836b134626ac4f281890a5214b4238866d105e24ea4d5c99906d6268c4d58189111526ae1b48477209126661b588c71332268c1b5872f122526664d1818906d63524445447b88f63eea1b5c465119a26ac1b5899914ea24a24ccc033117922de28888b686d723344d5803313460dac068885286d71cbc1b58998935726ac4d18a318312224a4d5c9ab11992886650887190e22f2231ac635085106ce35f812f036518fe31f88bc943f149c64d49e393c613e231ac6350681285e28a851111fd1e660b3922886d70dac3cc457386ca15ca4fcc561160d1c660128a1e89cf155456e44a58ace12920e3c39b0e31013602681c6856311cc15843f389d2139a155c2ab07e527a61b78abc93b700cc49049c388022b12083c053020d26e61108a24936343a451e48198402206214dc3770535265e02d8ed88d930c3c32e462b8ba61b22199c333132d12962a984a48a8718ac2a1496786be259a0e3c5eb038d04ae011812a935f0d5474149a3922211944d149ab8aaa26a61b490489347244447c88cd0aaa15a47fc499990aa256c45f499386ba45d2213c427255925de1a6897692f308447e5821692373e4c861886a86e7160488586e506e523f628d8e88918b05543728af8806700cc42948a18be613e240dc02d1035194e891865291072adc697481b805639a440d4709805e0ee2326ce3b13920212270cbcb01fa2d5a258c3ab082911fe27084fe847f35dc2fb8e9883bf2efc5e681eb178105ce1b78dde80bb16043928502806700cc92b805d0b0e05cc0ef8d8d018208841a98243073642d40a38735047e099c55d8fb6847f00cc92b805d0442161c0b981df06e20d4c1218d8d01820e6c85a819301d23f4c902873519761a745958d7f1f72076e63288aa8067495c02e81db04420d4c1b880331bbe05cc2c3839b028e12c48b39231047e099c0e4919920e908fe2c3925700ba00cc0ed822106a60dc46ef9167047e05cc258839b19761a6c34e8b2b1b1a090c82a85d71be2471c8a7805f08fe31941f388a089630e6c84a815509620ce484887348673075c0d3423f82e625b2019c5870326495c1a9805d03b608841b8839b028e416c0b985870b0600cc7268cbb01d2039c0be833909621cd432686470d3e1c2471e91f7047e002c5a68fc28e1303a41b8822106a6373c3848fd320ea481451885ae8e13002c0d28fc2896308841a9900286730dc4110835306821cd438b8aed0c9a455c2cf85028067495c1a9805d044205cc2c380330e6a1a6c8014033a4ae160c1a9805d03b608841b8839b028e416c0b985871482061c2fd814d09620ce414390210b4e35ec34d869d1b1a090c0198f150e12146c80c4709a4ae017452085fb06a6088434d824312aa3634019869d0b06076c1b8900b08fe0ed48c983e70a0a26a44d144b186e208841a98eb3068219ec34d8aec82e7495c02e85870b0212c42c3819324ae0d4c2c38a9b00ba08841b8839b028e416c0b985811fda1c240be88831cda3e5c6bf8f2e9107160439282670a0613f47948405080631944d788aa8e130dc411083531c9a42d40c38153110645fa0b9d2570b0201742c381730963442c372839b032642540aa837384ce0bba178c05b1b5505ce2c3819324ae0d4c02e81db04420dc41cd814720b6067c39784730b0e05cc17880e901ce05f41b9851b0ac6074c21485ad0c5a0a1c8ff8d8c86e70d4c0ed822106e2051c82d819f0e5e160427e86db0e4a41b465d800b1c7a373c38489f917590bc6110835306e2051c82d819f0b02393486b81871bf205340e990210ac6146c79e8bac82e7495c02e822106a6076c1b8839b028e416c0cf84730b0e16040b980e91e5205f427d90c90a0a1c9483685931976002c3fb8e3d22f636346e78a6b13f20f9c4d44173a4ae01741108fed06a6076c1b8839b028e416c39784730b0e160438a8e4d1482435c0c38e8b02e625e40a691930ac612c47738e090a0a18744d8859283bf193c39a41db807e2b9c31c90ea83a71c54510405d80ba076c92b80f11e720dcc0ef839b1b8a074c1788473224d) (q (ReplayFast.packedGroup 6 0x21b607088928f3b36744f1477f9a9224aa12cc77f1a9e1e743d98258899b182c36b82ff0e1d117e0708f9c884315841d3848d231242cc4f586bd21aa2b0a0cbc4cd0aa1038607088cc820716ac8e640a78aae159c24185910ff6205c28587630fea1f5c068866d089a25740818d6d0d2a1a4c22f888b014e065c03885b308421d544078642863f155c18f42878d620a1a070c0e111b9206e5988fbd18c91d8660b8f8b1d25070636b81c0863f120c3b040e181c22c6c18f45638c2a2472266c5470999129e0d59264894b22f454a8928863f2bf492b872f073621b44ed835107021c540b284a70ac609ec46f88b1121e0c7c09186b51d2639f425286bf1231158e019866315ce068c2b1820f14223b1440d921301de38dc7884ae791d644cc45544cd8ac237ec266486d90da214a4d4c7151ba61b6c2c68425158a256e35f91810185243e4d4863313d122ee6328b311d8a3ee2436c95b1179095645d890e849f1b5c43641c18f4e1e6c17f8255049e07023e9c50b15cd040e23980d102061f4a57ec0e115fa2c6e0c488f88b1715a4235858a95fb214c129892a952b120c54a90bc941f0ebc1d68c2c81c3237407088cc8fcf155c1c1c5690b1d038696e80e10692155c1ae85690fce142c49040e1870606b41ae8569141e14142888afd1231037607080dd1c4a3a92583c14b1ef92bc61c0909509ca2bc437281551f060c2c7d84afd8b0a1c540b28dd3084a108c24689eb0b1a2bf437487e1025e31621c1c3831e1d2b9e3678a2695c3148448a8c9a95bb00a45fc4ad9932242f443d4a0f8aae283a509c0bf0c9e284c4564ac79f4609b24fcc3a71c02108c22391a913f12b162238ddd075a2b624a6ca39129929be1928f74947328e45b7874c94730fa41fa83f716e525ae5bf8edb07c62dd24a6cb7116f9251e01c83b49227018c0ad4179801205e2480c07f00f2004a478c1151c6123962fb85ae91a3001c09848cfa04a37fa461c469079922fe06f90c4916b3ffc71248af861209ec93d861f229217c44fa47798ab209ec7d382b502461ad43bc489b84523612445c46d128d210e2238449075e1f6621280128f3f35440bb46659dda0bca25dc33504fe12ea330c6650cc247aa3b8c30324851b462c68b6c860312242848822819f0344067413d8da22392002c005124e1ccc09e41138d9e22e2058c6cf11950016493813d0162001447c811312210bee18082fb1b7d0c0644e830111a113262ae84c88227044c396885312560d844a682fd060e0c0c47588ab22222372089c72d0316044a2adc35518d9044e495889302260d841a48ae6822724ac42188ea800b2444493813d000a044c42388c30e5a1f6447d411395c21cb4057c89b11f50016002891311990016493813d01620014583835f119a22ac18383491fd100164458b07119a044c1a488dd06aa068c00282f505fa23ac13d82b3024624041b09034800b156c1b0896b015e029467b87710f66353c4169129000902c6493813d0f3e244447c80b10e5a22bc45f8add107d22be3968ac5125502c648888f9016222f239fc73f079102c6445818b06c2224c57780b114de28e43b782f504b623aa445c72d12551e8656388dc8f3f249c09e879f0f4222d447888c70e5a222a3d0c72d0f42230c45788cf158b0d8491b47a18e5a244c47d88470f4222ca489c35d1589222e6d389128f3f249c0c58927027a2c6c45a88c711161cb43cf8912963723e445e889306be48da55ec19d113d044e2ad835d06062b1c8fe896b0ee21ecc05780a51a9e20b400240d59cfa1caa002d1bb21c2299408980d50da2001244dcd491185210e3688ed28e9b33f468e83f116fd1cfe3ac84688d97211c42a8ac71085181e479812911a511a62fc84679d1609ba22dc41b0be6104a20fc89b060a1b2a0bcc00701e904f609e8926828308e4734413d827a1cc449589291222063c429818d08d2224a09ecabd0e2a244449488f9124e04f40bc8853083e224c0a0845b163a233222dc1651ac6237487983031e3d107e0bc885312220d7c87c431d860623720bcc929122205045838349122224a43a6857708ce0d7c1c587b30f72353c3eb881702f2358406688ab211a182c73c413d91f22c6c583892911f2244409e8141917a18fc18e413d925224443a688f9069223ac1ad8911083e119c2bb82fd146e25ac2b989670f661ee405780a5027a05046a787d7102e1cfc0bc87cf019a423432f845b0d2a181c30483be963723ac1ad8ac512211d363a688cc960f062c4494ae79b6a409a570c18b110d2b761b090f8958b43e44294abd92522aee4958ab59a8a23e2170c2e11ef52a6e3fb83171acd092635a824895330c343e2413986ca1b5c09c4a87844e004a541c30b22810b9e2c282d30cea039453982e71421299e1c0811b142129261aa8df493a719d469549a9a1ee19fc2fd89f491bf0d4c0d783091f4d22c61a981af06123dba435c1ad12411f161ba8d428ac7443410741b188ca26a20d7c1a30e2a0d546fa822306f609ec0b2831f036206bc73e91851d26274c50844e7866a0c9c15b447b8fea20b436c886a86d731e44fa8e1f00c22eac8ca432183ae32ea18cc7b322e90b06592873c835b24440d6847b035a00cc2b48a66835b119418c81ad0b0e2c6a0d6c31906d60df4072916102a605340c490950b0e06b409d85550ac6) (ReplayFast.packedGroup 6 0xda40af82b102ca161c13a8a6b056e3df47e980e5019a0df40a3818512da0a740d99137117622a222fc33504fe3a0413642b783b6134448a85870a420a241b4815f01ca4452158c17d02bf06240af42758e2a1cd20afc5870562057c187828906d2051c1a881db09a20df40b2858708aa286c76b811b04ea030c75984a70e6a19546ee854708ba3a4c13787ff0bfe370c15b445d9b924ae47404455861e0d4413d8f530392289413782271f022f6a13ac1db09a22454144836902be0c3c0a384a482bf0e6c2c382b105120da41a881650b0e057c39a8b4113fe499c749415f83b613441448369028e0d4413a926302be018495a91250ace0df42c38b3304d606047c28557066a163c3fb8735067222ec1f3d27b226d0ce642f8765067109d61cd858704ea0ac6508873484eb076c1448369028e134448a85870a420d441be827504f622bc84991c3147a272c954911b107909d650d91c302370cd408d41db9242076c0d6858316260a241b482b106fa059413a80e701d216740e18dd308460f9c187817d1efa3f4c09781a9057a39a435f86bd165644142d743e7835a05940ed858305120da413a80e701d216740e18dd3084610745898a75019a158415881890e5e02340be8f7d1fa604bc57383af1b36141435f86bd0b5e0f9c239887287cf161c2c987f50fae15a422e83bb219217c48ab83e687e7161c23983f284eb06b40ed856116260ac41448369031200cc1a8858306fa05941cd82750386374c2128423161604bc1d78d9b0d7e1af459585af20a60bac19a808d20562ccc4294339a17a25120edc2b105120da40d68b13031200cc2c1872f0b0e076c187845501d205f419c845f0a4e138c6de850e89c703a45d5445f85120da4589818900660ac40d688b70aae1cbc0ed8455067215a42c787f50fae05f407480e7019a0c3c0f2842b0b061a1c1e9861b08be02047df8fd317f21254852812309c6293c1dd89c309d211cc48d887a89d334745d8846119f61774010876c89c7155c2c787f70eca00cc20285030d9a2b645138317862e05ba22fc30f06a2437c5b7445585120da458982b1035a076c0c48033116e155c397837d212a15a42c787f70eca1154239846b10ba028457e8b0b10d2186c22f80812199115658982b105120da43978189035a0d4401990950ad20df48b0815303b60bac2c3830f116e155c2c1816509c6149c1e68b0517d6342c22a84590e86347c243869d09f225e4375825f1de9138e2b48c9b08bf186c1be91610b060624397816509d2138c22f840b07562d3458580251da22bf222fc61b0aae163c3fb8765212a00cc1be841501022c2c57e80a110ba155c2c787f70eca155c85e845f1321076e14483691626062401982b1035a22dc2ab872f03b60ce43b484730ca611ac434465385120da4589818900660ac40d685570ed21cbc0ed833908e615a445b858f0fee1d9442e80a1105e03a43298583073605f440581e108fe218434f90f490c34aa43c98c628ca70a241b48b13031200cc15881ad0ed2076c19c882f0b06194a42ed2c710c1194e07483510736194c42c869d0d3e183c20489bd088e46f45fc465386fa2e442058653147a111c925869b137921661cd8c65038e364c5598414905f11cc41e476985120da458982b1035a062401981db116e161c4558a1f0672062464d80e90ed21a7c3078409081e111c0f08f3116891da6074853b873607c47dc8ab316e62f0219cc35104f60c24417815514ea0ce436f923f0a76153486a866b0891076e144836916260624019835105620df48b090950736054c8bf83352386470451e924b03c209bc34e81da87e7217442c42b196260624435892113b62c4c14483690b0e1da407380e916ea167415880e701d216742b0848d0b06059439a8af103a6108c50783f312c20c3c0be8af91efa1b8436d89a91fa61e3415e4961811a189414e83e787ce2f044b043f38b060fcc73285fd245d2f061cd9126941f12340b2856103a6108c507476996260d4414483690b0e2f0413a87350ac212341be916102ca074c2128b0b025e2b9c1d78d9b0ed21afc35e8e811d252f064ed8b75916e12922cec51b235a2b9c5ba429d84ce3fac7924275891a0df48b0814d02a6160c0b2851b053a462457389eb1d661af42d782750b39129625288529017202c1e08419207645925d5ca4f16ff3a2c4bc4b75825a004a5b7c0e901ce0df40b2821916de085a5b9cd93082922de7c990b9116d2dbe12e81a924a1293e2c184fb09fe124c24a9157149e3f4a23fc47f09f522a6454883d063e225a589c28906d2495c5898b6f035a243448588f5124611942aa83612526197c695923711712dbe144836924ae2c4c2c38b6f16e31ce4485c0e50b0a0b9c565867505a6284419a832704de1ffc2ff80611b860aec48582b696df03941be9161212a054c0a68e2515fa043c585807d005a00ac1898e6922fd2db607c91a8964b08841aa8e0496473f841354b1d80c61d8257ec2271eb52b9e24691b891bf237c45e40cf819e40f22c4c89311d604e66f481451a9e1fd482f92d70a56162409c4a9588e6214a4aec55725ad243e4438de911c1117e45b90c312f90da6466845f10da0da4397877e86d30da446648dfa2b224a21b4c55706d20364458cfdf08e311c4494487388d621ca14ed1ad053a4622445cff50b5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aa2178c28906d20dfc2c3852108be3f24925861f05e20dae95488aa85e320f408688611155055e13d835106d501762c38275107a0a241b4896d0e7a0d441cd805d09ca309c4ff814f02ae21cc521405d85120da44b685870e7a222c1cd883d06a2160413a803d05e2017429384c50c3a17242e2927b20a209f480d91c51b7a38947b344c591160d442c0820b1152042c03b810d1e8a2bf47df8013092a13e427d901b247d0176178828906d225b42c3873d107a155c1cd837f04ea00f404188a90c32017419a827f1ce6117c74081ff20a60ae406681230ca6224a02ec2f105120da441e858704ea25b439e839b010622a430c888b0aae0d442c0837f0de21b6c2498eaf00ba13f427c813b07fe1314223405d85e20a241b4883d0b0e09d44b6873d0736020c454861906fe0d4444586f10db639b475784930aae100c204805d088e04ec262c0a1116e15b45b484c50b1d22de01e88928de31b047b990410de20ad2454c35106fe082c6a5821703964374454827f1f7e3a0445f48a991160dfc7b983410db6097c73642f185120da44b685870e7a222c1cd883d05e2149c2eac62511564aa4086911d10c10bc617885a50b0e1cf41cd883d06a20ea42ea927b20a2259413e91c51147389422345d585e20ea441e828906d225b42c3873d11160e6c01e850304fa17542238e950ba20ae4091813300fe155c2c3873d10b2043c066887d0ca715b48578a9b0b1d17562d285a7021a38941e1929a8a070ea441e85a70b0e1cf42ab839b06a200f48208123238a0784281916f088e0284086885902da1d943fb858f0ada24c2281c5d5166222aa178c28906d200f42c3896d0e7a0d441bf839b05e2222c2c091370b2639b4740849309fa140c293459386fe1c9436d85928a070a241b4803d06a20dfc1cd82f10b0239b4740849309fa194c281488b8cf21b8473648739c4a000a434c5950cf50bc673791c3066a0bc48c1485d9d0239b241ec587007a064a417c37f04f628cc5a081c905362a0c1139037247d202e6388b5303f232423ffc6cf12b11db6829826f03b23e8a3b4c0770396019a3a1cd670fed0a7614e8012846b08d445c467192aa043a323c2211cd6191c4e645d9866a0c9c23945c387c2344a270c4e1193514de29b90808b3b041c8db45939f463e5a267c10d0f2511ce0168c3a88ab085c108810d0106362a158c0e506fa45840a9814d16160a767128afc841701f44d541db84de09ac2f78fa282bf0b0c1058b22828f45fc23d8335238100f61448369007a06242c3815f03b613445b8403d828e09ec0ed84d102ca0a241b4858703320e6c01e817d14d62f5452c8c78807b161c0cc839b028e09ec0ed84d105120da401e845514c500f60a3827b05120da42c381990736424c0b2837d06a23acc0af8bfb007a076c26888ab147a11cc89381d7053a2c1c15e8013232a089c86282ab0d3a071a0a3c15f03b6134414483690b0e133c0af803d03b60a241b481890e5e0e6c0a38473056111ee543917e8563417c158847a8a1f30cc26d8d0a89d319cc4f2447b88f62152239c4731f750fce02b8084807b0fcc13d815f03b6134414483690b0e133c1cd803d14c605f422a403d89d20fcc583827b02be0a241b48bbb03b613441be81650b0e0d440c4839b1d66424c51e85930a4a143c1d3817d1fa629ac09789cb004a00f22c9c35104f60a241b48593038627a41138013025e0ebc4e58f688a1f09ec292850f232a004c21290c50d364af2287c27b0366470435e85af03ae143a2c9c3a721822e449308f6887e713a40af828906d2076c268858707e6133c1be872f07361bb443a859302fa3df47e9812f036606a45958e6904da073486a888a8b270d44175859d21aa14ec13582710ce238bc35f81ab0bb114ee19a84a71f450fce0af81db09a20a241b4858707e6133e5b8819887e713a42b0849b02be0a241b48bbb03b613441be835103121cbc1cd86ed24c621d426780e902fa3f4c09783af036614ec7b48da30052151c860844315e61a7c1f9453b89a2161c292853b0d3e164a29dc4d10b0e1494144836916561bb435090d50e86367c20a8fb9152a0f4c29d8c450b8633cc68184db185d1d0e26886ed0c06194e20285dd90b222aa267c6ed10ea0e6c14483690b0e133c292808d0b3a2bcc1f9459d86a21a74829826f066a08a42fa927b0b5d0fce95483f31bb1133e2b083a70a1e367c26784150d3e18542c9c60f1585133e02b8fb922fe133c734450f84de09ac34d8b2b044e256c80a44e983b613442c3815f05120da4274890b03121ce2274c1db09a224542c385212272214a271c8a315de225a252c34f0aae05ba22ec1cb00f6019a19cc6130c3216ba15ed1c103662ac2158c7f70eca1fd44168557215625f436c899082bf161c39e828906d2057c1878189028e0ac40ed42b79d02123c22e415f8b0e1cf41cd81db05120da40af80e50b0e1cf40a382b18a16129214ec58715c1057e2c3873d0b0e09d4144836903b613444b6829d13fa0d440c4839b02bd0a7619a827b14cd057e0af858708ee076c4ae87f70eca095432c858504ea0a241b4837d02ca0d0419c83e71176097c728415f8b0e1cf40af82b106a2161c13a81db09a20a241b4837d02ca0a7418782b71efa3f4c09781a9057a06cc73482b30d7a1cd422f8e811d763a4a14ec39b0512) (ReplayFast.packedGroup 6 0x6de50981b6866f11dc0024333942e46ca143c5570009047e08f82868657079440240bb8af202ea18bc00b18b10c261958332860b281c62242f3869a154c09482f18ada1d0c2c742e18ace142c50642cd8ede1d940d892b6858f155c53e42bd84e2075c7d141b19a9e20b457140ad8aaa06c2051c60b060a1c3c38886d30cc247ac31d86908093155c2b6858f0fee1d942528125258e028c05687f90e961fec40b83650ef60be47ef8049058e1c3c8f187450d721adc36a86610f5e18f4348414381ae050c85642b7884a1112159c3050d2a43ec387429d86f60bca13ac97513020b344bd425b8bfa3c4a12acc1d19361354646420b986e348c26a8d1083b3155c25941d38b46158a0e5d1d10eca1fdc288852f104506ce7d18636835724dc49f86d9127905b61b687d282bf160416986751c561a8430a859282af364c0f085f50831016e02d91a4827b16145744117822e3272097c13d124500f62c38157007a0a2453f836880bb1c541bf908906aa02fc02e92d1033d01761aa8221017e037c592824720d604bc009403d80ba00f4285886a80bb00f4285892100ba00f428a815f0a0a1084483415f807a144448c403d8b0e00f40ca805d0e5e161c01e8195116e057c2ab830905120da42b6858f0fea096c495415f8aae23ac861892a82af00f40ca405d807a161c0ca805d0aae00f443592d70fee159c44987f5105a1d9412a891125b224ac31f8d4f1bd223ac32c828906d20d4418487c5115e138c3058cb0828f0d7c1b288e080fb1244803405d907a01742c38275007a0a241b4819500fa051c4b6827b07360dc41a8815703920a6c5418a33094e0b840718b2082af09ec1b8835101be498c0ab87250dba1b8c8cf8e250006004c0d98f72828f09ec1cd835101be1cd42728c27111619dc15e8fcc80fb161c01e883d00ba06541cd828906d20dc41a880df00fa14140a38af302ba1cd41d38f7d120227e4209841b0212367c135826f066a49ec15b4147873609d4246873513d606ac18b820a81bf089c06f8425016e027a097c0e3097501f641e805d007a0a241b48587032a0dc41cd81d302ba3df439a814700fa0adc0d9815f0396099c14e407d917e26647128013075e04bc03e926e828f161c01e883d032a0e6c0e981d90b46051c29285d4828f01740ec86bf0b46169c01e81d3107a0a241b48587032a0d441b8839b02ba15a47be8147056617148288ac5024602842ab858f0fee1d940b64147821601e40a342b38b0e00f42ee819483b3161c01e883d00ba0654144836906a20dc41cd81d302ba1cd47be82b7117e0acc292862505e23f243f7845f137a07647df42f1807a05747be828906d2161c0ca83710ac21af445592a9021604343b68b6d10850ace45f83a712020bc420a82b31b3e117c7e442f18c3e44dc2d486550a690ace20d84151bce367c22f826d056640ac1149191088d074e2c3803d107a01740ca839b05120da41b883510ac209d4246873511160bc410583170b4e06cc253815f0a760cdc0e59251084a074a18bc88b062e1872105c88b06e20d4410588a9021601dc08690dd15fa4944009898f0a750c5e44583712312146c8d686bd13f22b9c0968e811f462872178c28906d2161c01e805d032a1cd42b081ab0d7e0eb46cd81230fce1fdc2ab876506d506ae445859310ea217202ec83d00ba06ac13d8a17122a161c13a828906d225b427286e50e7a0a6c4fa8c7906a20e6c92388af04be470c521807f13ed06ae01e805d2492285c48a858704ea20f414483690356020c4b6873d06a20e6c445855711521864475836505e20cd413f8e8120a6033445842f1922a1604144836906fe00f492485050de20bc436d849315250bc62ab84710ef506ae50b89150a0a161c923873506fe160439e839b111606ac178810b021a11543c9911d16450bc61d4839b06a22164209927b0b8a0f0c13e88a283570e6c89b8859223a06aa15acd93223a17fc27f41ab98ca2cc403f81b880bb017401e828906d225b41bf81ab04f60ad40e4829b15060c2c6e48e1f212e467c86e882e856b06ac13d883d05120da44b6837f0b0e01742908275007a1cf41a8839b115e055c36e86e30de222ac954810d0f26115415a41ab907a0a241b4896d06fe161c178873d06a20e6c2ab83830fee1d9418b81ab02be072c1f3820b1a96043422a810b15fa3efc15a44559d2a174c22343e7a0a2048c2ab836b82de0d3c45e415f8356084410785c70216057a18bc58705120da441e805d12da0bc439e839b06a20dfc2908275062e072c0e6836b00060f9c06f810b04ba49441058c690c390dae2ab838306d61fda1f3c1cd03960d1c57e80030c3a082c92883b7045219542234317907a0a241b4896d0b0e0bc439e855707061fdc3b2839b06a20dfc13a845f07ce0334071810b02122c8410b83411d66259480890871bde48fc09188b7062e42ba1f3c28906d225b441e82f10b0e1cf42ab83830fee0e6c13786791b0e115430e834706d702843b292c711790bc641e828906d225b41bf858700ba148439e839b05e2364c1f3836b0c4e18921f3c10b021a447c88e879324963f82178c83d12da161c02e873d07360d4429082f10b460f9c0858f131dbe0daa1f3c05d12da161c14483690e7a0d441cd82f10b460dfc290826f04d61c9c19a83e722e6140c8e288ab1e12)) (q (ReplayFast.packedGroup 6 0x34120dac3f9251906b65a78c7301fe2e6a0cfc0fd1785065e7328466827b2d3c63783ed18e504e62c08456824f25a435d8952824b32d46568c8b16be207464b40d381a631dc3828ca681a71c0c3808c74815700cc493407187a601c2052c6cf049d028e01989c4807b15bc33680d108ea3374226869304ae35b434a821f08c2199c2d9864300a2204c0e24033807a237409e80ab0146065c05285570a0a04e4019892b124215ac0e5849b033e4b540918127024a46b418b8907056211ac44980d30b21067e019892b0ad6155c09c8765059a1ed44498b2d031223ac25488f8832f155c494803312562a7c67a8b1b112504f6055850b13b60cda055c1390156067c09e81ad0e2615ac2ab834d0b1e1fd40cb81b506ce09e483d87ad0cbe086c3ed8892836b062444241ad8156067c09e834d0aae00cc4768895031215a447d8f4b15e904f609e856d0aae0d3417982f10b1e049c09280d381a61fd20cfc0ab027a15ac2ab858f0fea1fdc3b291d125aa049c09280d3146204e4055813d0ad6155c2c787f50fee1d948e892d5024e049406988010ea200cc0cf8235165a23d446b877c833f47f444340d3905a353c38990e12376427c0698a64815702ac09e856b0aae163c3fa882d10a623ac85d86d913b622f20cbc8f911d60bdc3be40aba4ae155c09c8377027a15ac2c787f50fee20b43b28eb110a6028405480ab117a24444ed821d0fe2075c6ed4175a35a239c8c440f381e6224a09cc139119905b66de86a0827304f4129816d063e04e20b6c0331e1d050e8e889188273224c09c88cc827b00cc495413980661dfa072cfcd09f9035e1aa81a3151619245974033806606b2056c4230b19029e6ff88c8809335cc5f9829c8067012405388cd0272035c05180330b0e02b439e40d78092155c05388cd027215a4110837f006623e418183450b0e224c0a1835f01ae122c4908985019a453c160851522fe020c48340a7809200cc47c835d23e21ed43dd87650f62029c07280a303b224842ab81cb02ea4b52072c35d23e21eec3d889db152a417a053c03302da23e2024c0490b0e00cc053813d0d9a155c1a688f9117a0c0c3c2885303b203944908a11212a04ec47587df21a24bca024c033032e0b1c0244197814e04e40ec8557006623e445e81cb119a24841ae89930f76257c3d881758b16048c8d68906827300cc92b40498aae0122053c0331f39012647c8853117a34fc4664033814e00cc051804900ba237401980a3014e01240c480bf04420d4c12381390b124b441ba87150682017483586ab023e09dc120819b124216044a788eb05f20d342ab829102462b540e5413986ea087433c8320809306b439784710e5e00cc05180a70312224c2b685570b221fe43a587fb102e1fdc3b287f51a9e04e42c08375039622f449484a5024646b448385150c120acc02488ab11d60c343728174827324842b4803d0066028c05381891126155c173859112321fd445e81391a9e23ac54c88ab036a06746224033835a0cdc4ed8f910066214c0cb855725ae1fdc3b2822e832f029c1108fed02ca0d4c0cf858505121cbc1ba87150b0e24a4241905f0fee1d942ab81cb25aa3ac42b08123014241ac10e86ab023e065a19bc853217222f2117c9571221087611083531b1a4b4483240e18cda388a053c21d03120384019822f066e214c49080a711990cde3978928843b155c3978929119a21dc44940e1866e03843978929117a233410e831f8312214a10ec21d06960c7c53890bd019a14c42b3876f14222484826815511d50cde397889311be23320e5c1cb12310c9686a844882b701540ad42e78ace2b92170c43f1eb50b2e0858c5685230a4496a4287864a4b120ecc1d9035908d6052896c83b32c6c052892906060762052c0a50e5e08d209cc139112508d649580a50aae1f4c1b68a30814b02940d6c03d11b902be0578886814b23e4052814282db0d1444980d901ad050e449835f094d029605280e505ce3c3a056c0e506fa34ac11080bf115a11dc4dc86730ce209aa052c34d119a23e42ab82e0814706b44908911007a237411a856d02da04e4475892908f2142c14392d70ff21d2c3fd88170fee1d943fa87d7015a0cdc75892d5014a050c6b091e3014622aa056c235015a23320b6c16d0e5e0b1a0b6c86b046a0a1c0b6892a858f3e7c11ac8930312161c0ca803d058e119446e88f9035a0b2c259891f046a0e0a259c2cb1222159c19bc929150a22f2165c0e506fa155c110826b037e12cc5088569066e04ec2c882cb10021d4447589b91b2222aa259cd2b0cbe12ea232c2c710da23e42ab8569066e23341a28d78858f00f425988dd01ca0b1c173c67505ce284453988f9027606fc16588ea858f131447c846512560b1c45e44c59a56274c32f88f90977155c25d846588ca244225dd293125512ce436834d0aae131425d84b2898b23342b485570b22131447c44bb89760b8447c44c590021d441ae91f0897711941c144b388ca231a1b1c995133a0d8c4db448b86be122a170c35d05c1129e1a6855705c1122e181889088af1c9427e40d78ada0d7c3b840d388ae035c06985330e8e1364352848a88ef193c45681b7017e3f6222fc1e5103511562b0884288430ddc8534317800e0c5a1f3c0e30ed10e0e0d6890c86e300a48db436b8a0a28e21b4c5a70da1) (ReplayFast.packedGroup 6 0x4446f5828f024a106c037813f152101be16b8deb0222049420c822f030213bc27a841b00c20a3c0f081fb03c601bc095829d1cde36a40ac801105a2063c18882e7021e3ed4131825d24a20a8c6aa82f7129e3e3217bc6a10e6d0b9e76880c91a6e31ac33e84ab1aa90b4677f829d85ae060409281111bd6106c20c84f509de08bc09580050756157c768894f1e76432a095c2d71bd604440928419045e060427784f50836018414781e3000a0eac768812b029a432c7e98afc82570b5c117806103c2078c6d581590256378459982cc825704ac1a3422f82ca39bc874412b84ba06541ca9275068104960888deb025604920bbc3b525ea0eca092ce8b0156060409282d7022201bc17a818b02ee1a8c0be818d11c6242442488ff11de0d9c5998559185105de03781bf02760bd4366817705a21ea4419890906ce441a0bbc2d711c5049616b806100de06040df813b024a1b340bb8935045e27020bbc2f505a21eac3c0888906ca15dc0bb428f822201bc0c08deb05ae0bd48d8860109760e6c471890911de0d246a0412582b2047427c857b05cd044616b82011e0501be0c082d700c21604088829d151a01ba088c58100c2198c3ce811d02b101be0c082f70b0237ac1bf811102ca01bc20c841b09ee1cac12f8677024a38bc09fc3a9000901be6f58181027e0b5c17b8061022216cc037817d01561cb4147830d04be212448284751ca10c361bf872504e10a3e055872d0b020a740f081fb06fe1cac12f86771e86351c27c8849120a124c59984751c5e031c6c785d31c9504fe1e9812b9d1612ea092c36905463bd2037c181022205340be816505ee0b5c0308581053a07840fd837f0e2a37ac07c81250b9e06d420d806f0532089c00980310b662ccc424406f86fe03e409285cf083606d42e685b103ca0a24265925900de2b2c199818b120a212423a8e4a80df01bc64d412582ca0dfc2c0829d0e2a16342d78faf1f8a3aba037cca716ae311c5e5801b0f0601ba088c2f705ae01840c08581053a07840fd81e506fe0c3414487151bd639bc6d481590022059c088811d211204fc7da825d1bde494427b82a30322065425d841902121cb42cc89050aa204ac32c894f0c5a10ac2c685b1024a326c642828f1f523152147cb951d71049625d8125063e3114601828f19050c7e2b08b9503421e243e48e91063d04ae72886890ac2140c0958554827f1c541bf908902ce00440ca8581053a07840fd81e505121c543968191021e0324768855f036a106c2a88e8b084610e477787250b1a16c44828e510d121584281802303421e243e4813f063f32042278c88861b160416b8375061e3b7414e901c85ef0e6c16b83108303367c6f581810832177416b813b05ee05740df8921031a26fc17a86d705a227443d487b7146d0bde18682d7063e04ec17a81bf0dae0b443d487b707360e3417b433d8e5a02aa0c0cdeb05ae01841009125223a20640ae91c922fa29ec0b3811d1a56062c208818905e21f6c350833d097a06044a745dd9bd60b5c1e984bb040229ea2eac085011a016420845c39ab6174c74384ab08460ed22d9c18b0155164e1be82eb04ad13661a991dd1f36171426c451b8b06146c47e91890d8a2b022c8c05f1f15017602e80048b1f2f0c0be8c188b1715d41c3458986fa2c2a2c3c09d068115b61bf8e81158d0dce0aa8373212915ae19a918a8ad331c426a8c1888d311a47a24503980e1a3c60444d9a29232ea262c4c517c20f545f344c587d60f7c5ee44bb89761364262850316ed159e6dc83cc8ac33ea4624455784d6226c1374555996a1a3465e455399621a2c6594371821a0dc422383a7011514ee6388451178514d60c780aa8a670ddc3324531885e39fc3ee83208a5f179c795452793de00e46aa40db8cba04d406d8867181d145e6618ccd07b62d921b5c49f06d5145628a8cc3198a0fd466345158a2a33541f58ce08a2b0fbc1f48cd68a230c2c4e3418983121a1c39e445b8c3e116c312450b976e142c677868f19d1142e5db850b0d1a339a285c68b176d138e32884e28a0b18c4224450389b20f7c5c344e38752397a26cc4bb098a0fd41ee8b78898b0fe41fb85c2897725ac76d83fb07ca3432259cf831b8112a615d827b0625129e53b8cd281ab0dec06a44a591ea223c10e88ca89171b5c3ff44859c5a018c860438786c20e1a09bc48d092a04da241d18523ea004a23cc57712cd11c6155813488d72a442a844678b46461a194cdb310d1090e0018e2106760ca401f86390486438a232ce250009118605f844720124b8a22bc0bf089b193c2234383881a38721a5c3ed069504ae250812a86d70fbc3df87eb066d00ce01989b2869700cc81943378066145a190c03309090c7e01989ba862f00cc48b430d8066277217bc033139d0bce01988d885e300cc49242e78066240a166c03310f10b1e1a7882485833b0c1e18410856706147c38198856313ec7a484fc81cb1b94072429d8dc24402148c09f1201095e59582539f4609c2002c0330009093e2e58b28848f0c8c7e0424198ee31bc1ec8c70846b39ac84e8d68845f44ac8dd421f8abe307a10ec35f0692233a0ecc1d911062adc67586ff1a69076635a86f9156e34c43828cec8397072c0ec8b8d07ea2e0a0ecc3fb07ee349a0e5cb891a5e0fe469041b5929a0dac0da874d07da))) (q (q (ReplayFast.packedGroup 6 0x1ab42d9837d256a028c1e88187019a19ac56e8f31053a186c0f083130482072a0abc59b0c1e19cc0b287391ca60b4c0ab85510bfe0a7413780291fa612442904181862e00cc21f84390882192c32280db120e05942c1893b02be42cc28e873882bf192c0c090d48067036c48385b30066057c6cf82250352017c52092b4844b00cc0af8d9f01b6241c2d9837d044a15fc175818701d216446c18bf90b362b7463442eb8b660df405180630f163e2c6d242258066057c0ab873882bf00cc06d890702be089430d831707820f0c2d983650abe147437a82eb1386110c21280130186432c3f08bbb0a360e3c37542eb81b6241c28e855f02ca0bcc20d8a29086e13ca112c0db120e00cc1e185b3227a089417580ab05e70f042c181650abe14743f086f508362aa41d4843709de11aa175c22501b6241c0198d930b06100c1ff8d8f09fa16cc3c58544844b16cc06d890700660f0c89e8d9302be0f042c1837d02ca28a4276874909ee47b476891610a36106c055818d0626090434e8d8304da19ac798925918fa130c093415f8782057a0d4cf8b22a20f420abc585182e0b4a019c0330352055c06d89070b660df4055872d0afe0634376831304824ad45c880a3030e03343358bf91e6212c430781e10397163c63f84c318e22ffc62d8791169d055e05582210396036c483837d0afe061c07481070b360b9c0ab869d1b05072e2d9837d0f16460a0d4c03301b6241c0d481cb0756047c20941cb8b660df40e5878b02a6053423d41cb920e160c5548495023e13ea0d4c5830b660df40148f8f020e061a019c0db120e186c71586a10ce600cc0d480ab0b0614740be847e8353160c06d89070c360594055855f0a3a10441d484370b260606548922a823f1474055403381b6241c30d86a1015600cc2bf86730c360df40b281870b36047c761856305ce445c7688593092e4492019c0db120e00cc055818d0afe186c71586a112421bb40c08a8918fe06a426984db0b3605f461541a982fa166c53641819776047a019c18101b6241c30d86a11c5600cc1888bbb24ee15fc08fc5b306fa028c0c3826715ba3cc410940a39dae286c06140338dda063418786c9014604d4019811f1825060606d89070c3638ac1d384110a3e49ca08dc22521a9036e055859b0156046c0c6837d06220c4c2bf872d01b603a41e9817d0302072c6de8e8b1cca159c2fe8335064e295c3f0924b1fa606a4239821283970df427f847f20de13ec33985f1039a492c24a826d097617647e9418181b602ac0be872d01d20f4c1e589210dda14342da411b823602ac0c68e1711f1046e2d9811b01b603a41e9808d010e00bc0c08dbd16fd06066388c7307aa31ba08dc0db01d202ac08d82f302fa03a41e985b306fa36f47458f290e7e39942b3897918ca16ac2d185fd066a0c9c2cd82f70d86295c09381ca82370f4c1758dbd0b36145206dc0db07a6046c0c6872f12421cfc05186ed07a614944a5411b81b60f4c2d9837d02ca046c0558a891fde090432383748237036c1e9873f0b6624841be8333059a1cb42bf86ed014a061c08d8a1b072a021c17f836706260c44652818104d60c9c1c9418187a63a840c0439581b60df42d98333059a15fc0c3811b12421cb405286ed07a61cfc02a806105fe09ac1898311064e0d9c6528393872a0fdc1c9439588a22dea1c9c3d307c20fe41f68d1b1a2e33e41048523102a0aea1b3cbe917de0f8459e433381b60f4c39f85b306fa059419983670622191c05583758afe061c76b8a1b01863844599436781b60f4c39f85b306fa0d942bf81870a0e0bca1b2c5b303310cce1e9808d06260bca18fce2704890bfe06d83d30b660df4166872d0afe1bb4052818719be2dac81f83e119a5090642d830705fe238209ec0fd01f62cd206dc31f06fa45840a983d3118616cc055872d031a04f47f783331d3e021c017802d01b639a413582c304810cce1be916102a60f4c46182f285d7145c5b18b6107c2330209ec37d0b06458409d80ab0abe063418f813d05d6054c1e988c3029a16cc0b2836515120d9c59983330c2e164c54884930aa2109400981a9006239a4755436786fa458409d80ab031a16cc0a983d311860c7c1b28a89027a3a7c0438fcf035200bc73484470d3609c21b2c3d305e63f3c6398b9b01f6163a18fc31f062e0c4218fc2f5027a0df48b0815307a6230c2d981650c8e0c3c055872d063e211c42a884524763502199c59b09750c7e1be916102a60f4c2d9831f0666021a18fc37d0b6602ac2af916102ca2ccc18f80c3084a089c1358deb00de282c74b4333805200bc1068333164e03ec5ce83d5173d0cce2628bdf17c60f645f6431f966600d418f92bf01fa0fb45e2431f96a62d541ea8b50827b04f41898317831a02aa09ec37d22c2460c1108327066a0f4c2d9808d029a054c23d88c301561cb40c68317151204f406d431793960bdc14e830d8d3e111a17bcab325950bce6398b4f07c231c206dc2f301b504f6599803502790bce351922d0a4d0b9e20c82d78976241a168c94f1c7d0a7620a84b9120d0a3e1c98399068108be0aa909515822b2422541e382ca15f438a85191ba605340a98ae70fb104fe11089fd04fe4422095c37d211227f475b8aa882530ebc865412586c241dc41c87511ae9047e1798129062d044608f885680df) (ReplayFast.packedGroup 6 0x2dc012803b21d202643008215013a043c06e8d9d154605cc4f4822b019105ce06e8aa30bae00ec0a48099004a02741dc90e90c0208540878d9d00ca367c246909502e6004c04b8183032a391c2a84173829e3df20a4c025007643a404c8601042a027408780dd1b3a01944d880bf1c4a10fc21e8aa302e63bec4f48149092a0f420a4c60100ca061476840b7804a00ec87480990bae180410a809d021e03746ce80650b5e052400280bf016e389421e8aa3045a125c2a889e9030b02444f383d08293180404c8215013a043c21b85a0813b18042eb803b136243a40128e8b02920624147806501320b34723809107fa03746ce8263077208f431685af07a210a44c586df013a1af48588185037908f611e8550851f1a840cc885084c7391c1e881930b5e108c7ff801304560b84213419393161b7c70390b1084a3f320c4c0dd0c02064c33f86010326052416680dd0311064e0c98149059a02442eb803b1c8e009487480dd1b3a026430080650c66433c1e88495212a3cb455189e90321064e0a482cd0122175c01d8e4721d2037430080650772064c867823d891a0f420c9c67f03131cb434241838122065206ec1490076009404c8183000a180410a8065087e10d421d810f15fa0b3406e8012830702640a48025007643a42eb8601042a01944d8818304be09940c9823d059a06240878005017e037c0ca8aa306a2494211ec0050c0201941e880910bae00ec723802503261a1c4d881490132060c1328215047a11247ff8e2510a508f621b8423084a043c33d8b0b0e6206420c9c0250bae00ec4d881490132060c1328601042a064c11e810f059a21440488733030e064211ec005032600942eb803b136243a47458089029202640c1826504be180403283a708e208f4131853f0122048417882851a75098e21b843d05d508f60e480651c4a0b344288733006606420c9c0250bae00ec4d890e90112052404c81c903062b4400281931da213bc7864193804a00ec74583a70bae26c40a480990306099412f8601042a01940878f5b10a2004c69d8df3240a481c156865c8307180410a80650d42066417888511c8e043c232800502e7066421b82f28133052401d89b10132099c0b986a103320bc442889a30132175c01d89b100ca02240fd802521d2052413381c902e61a8412e82d320263fd430085af07a2064c1319205050a0664249819b0122063c76881830d661ad415688db11ee0a4c47441999ca20bfc2a9418389ee3eb40c181348327004416680ed10a206347f7850a82e7180478982d3202610ec04c825d04c60524012803b21d2175c300819902e614fc0c98183037a08f4830418384fa0aac8524173887610d401d80251ffe268c42940dd87a202447ff409985a6404c0a4808903f6009401d90e91d1618044d885d71b3a03740c1828f086a0b7427980990b0633c42a88ffd03790266012803b21d23a2c16e82d320260a3c21a85d71362052406e81831b3a180478b809905c608f4324864f1bbe05cc249837b0aa2024439d42e38112009401d90e9202610d42798d9d03f62a8c4f4876b06f61cdc300815f01221ce216ec6011e250a3e01285d7007626c48748e8b02920b4c80980dd03060ff43008f131b3a18040329031033f14dc843844909fa108c7b541839b3a0ff430080650abe10ec1668f131f421b9436f82df0b5e060c319828f0e71060e350842705e2062407a40dd9b3a180406e814f1e25037601d90e905a636740c182dd1e46404c0a480251d160ff404481fb00ca26c40098099149a037455182ad03b1066627784f5129d0376049881106a63cec2af82cd01ba06520c9d0e900ca004c4d1809b059a02442a84149829200120c2c23d1499060e13182e31b39052601285d7007643a43008215033e2ccc07b806502922a8c0558e47012206142a883d1084610946dd85af002603bc0c1817d1fa209741554185804a00ec2eb8601042a067c0558e4701222ccc2a381851ffe3c4a0c2c149154600ec3008215033e2ccc04481fb00ca004c0c2818302fa039c1e88d9d09da1daa0c2c025007643a430082151d16067c59980650026026429b8149154602ac1fe83a701ee02240fd89b103220d4493a89e90e661cc477a8e950dd607620a4c025007643a42eb8601042a02240fd819f035a2ccc07b80650346052400880990136061429b8649047a1ac41a0927517ae06420c2cb3301ee01940cc81850122064a0ccc94f0aa236dc2af8353033105268748601042a2ccc07b80650026052417b874101de253c0e48d8d15110bde7898b32833f03dc01d90e90c0201942eb8025033e024c00980051e620524768874107a1052624a84970b2205220cfc03b1d160ff404481fb0c0208544d884e1033e1c1c17b42ff9ca21a343478cb885ef2f345ac80fd19390246300806501210bce35082f107a215ec7ff42eb8f320f42169ce8b074e00120cfcc73033e2d3a09ecba7027a2ce45c9422588b606d20f0c011001e03d20e5c1a51b9e05e20dac1b50836241a0d4cc7718e61a3463d41818a8e125457b801282db367c789826a82af0ef448340db9e8605b2052c0a5109d00ce18b80330afe161439c4033830200cc21f864f01b6241c2d9837d02ae4ad405190c115ba061a0abc181062e00cc21f84390882193c325864501b6241c0b281571522)) (q (ReplayFast.packedGroup 6 0x845a1807100322ff449082a91cae13fa000c2b7189200841f88c4705be0014000861b0c2a0b6c2098c3f074e1c141fb4001800a0adc62482e5074e000449c8c4e800300845a182df1886001415b8c4905ca17241d3825b055e31142f8861f07e2311c3828c3f04060fd461c87d50f9a1e543ad8019002e114456d800117fa2e645df824d01ee471476642e580422d0c16f8c43055e0adc624825b07e2311c620801d0f860e740388c4f0c3236643ab849b07290b7e15782b71892096c0108b4307e2311c1ff8c41003a1f0c0388c4f0eae1fb419b849b12710abe15b8c490be200845a183f1188e29e40f282db187e1c140f68c4f1872171c35385af07da0ffc6c98f6501560b9416f8fa31d661b040b689e1055e0f4a1f6c1e507d90b6e16d83ed98860adc62483ef0b923bc41f68c4487df00841f8841285b70adc624825b00422d0c1f88c4707fe310416d8c4f15ae12741f0c7c7072b1fb419b42db856e31241ff80ab1272171c2f88a2b0aba3c0486382a913c10ade01083f1188e181438386fb187e314416d82b707e2311c37d8c510e02313c0108b43000a0fbc62085d3074e366216dc3f1188e1bec6288701189e1c1c61f860504b6008462183e1082d0ade0f283fa809f0ccc622402b9be63142010c3f90042103462483f1188e00ac3838c3e805700ac60a83f900421004621840d189231141f88c4707d61c0462786fb18a20b6c72c402b87f200842008c43081a31242f0825b188a0fc4623804f0e021f4462787ed0ba60cdc37d849b1b323142010c25b188a0fe41f88c47188200842038c490e0e16dc38086fb187e313c6288f3f1872178c1b58bfd055212dc625842d0d1e00ac0f2839910123654501839480570fc462383f90042101c6248701189e1c1c61f825b18820dac78c8bfc8043310c1f883f9082200841f88c470bd217942f68c51189a30e41028f3f187e1c148178c4e80430fc41fc8411188631046228c4708362e64010842f0056305402787cf0faa36543ca838f084e16ec6258f9b07d500ae6208c45173210bc01083f907e2311c02a843b0f9e36541c783930b7e127c6278bfd000a00ac08a84c1056e004a21dc25b188a0fe41c18451089e01445df8c4d1872099c7a6441b87e20fe46218c4104b6311c20d87d10fda10ec60a83370936127c7548bfc8877310c20d87d50f2a1f443f68c4104b60fe41f88c47084e11045fe8eeb0876041c62b80ab0af638ea220c49f066d10ee086914a884f0fc41fc841103ca21941028c3f1dc230e220dcc4507e2311c0278c1508a2265c5df441980b23baa1fcc3f1188e0fe462182eb188910562bd8dd287f331141f88c4702e60a4c620886f1891096e26883f1188e0fe462484150df61c046288c4f1f02311462b825b07d6310a1fcc3f1188e134420c83f1188e0bfc0028c450856142426883f9182a1354621840707fe2d0c6208043003a0e4c3e5875b083601b21fcc3f1188e13442138c4f0e0a30fc16d8e8f07f1109e2688f8107f1106e07e82c5177d10666288f7709a630546218063217d10565a183f1188e0bfc28484d118921bec380870718a2313c61f84bf1872084c3f18045000a22941f783a718810fee78d87e287f3313426883f91886113c62243f9989a17c47898c4508a62efa1fbcd99189d0fd61c185e50bda11446268c39177e1a743928f5087c30eec1f88c470ba6366424d83370fd238541c185e10bca17b46248c4d18720f84817439d87e20eec034839d082e17c46238f950c3e313c24e8ad70f8e1fb419b870509a2135461f8ee305b630521f7c01d0b6e1ff4002875508560fba1f8c59b01550fbe6ca838e87db1a741f5c44f18990fa653483e9199e136c67243e989aa129a1f2c0bf0afa1c9436e86e313be035432484e3158a1182097ce45025d0f8e1a48a9c87c3080410182e687bf17540da43dd82e62d9a1edc49501c90f662e488288747055c1d143d59f120f5426443d78d4e23921eac5f71d0d0136314804c82ef00bc0bb43d38aba431a19fc55d067d0f2e68481731a5d0efe1828ca905d6291a118ccb904622e921decba3172e13545cf41798af605e483743a38516342a1d0cc8719220b74653439f990a0bcc640439987a6183219bc3d3066d0c861e98320872b0f4c1cf439387a60e821c7c3d307450e0e1e983be86eb0fc4483436987de241a1b3c46f120d0d96236890686c7144c48343538902241a1a8c3ed120d0d2e1f5890686670fdc48342ff8a1a241a17bc3e5120d0bce1f1890685e30f8448342ed87be241a175c3dd120d0b8e1ed890685c30f6448342dd87ae241a169c3d5120d0b361fd890685570fe4483429387ea241a131c609120d05b66dc816c849f0de424140e58b02039211ec3eb0a6108ee00e834a8097012c297422d8bea093a115d2cd06c508562d6836883f717241c141e1800e31a20c4c09b0a5906167b092db0369060e00788d082f315742bd8a57091a35542fe84c7079a001c2e1417387d2241a0a4c45f080e130a099c17903c204ca06ece89091a444a05dc0bb21c103262da84d509a6309205bcc1b0b6a135c64c40b59bee2a2c2d7409d8c6a154204ccf1d0621022601d85d7004a019430090e9011208540fd809901ba367404e810f02920ee405b82370e3208ec05a8a4d05020bb493a8bd7032a295c1e840b78292) (q (ReplayFast.packedGroup 6 0x1cb4494885305b611d445e80a9071a1e143a787b90ab203343b18919142204141d38b1d00d2104a051c0ab000a035c490803d055e23e40c5872d1252214c16d8475117a02a4475835b05fa1ddc1f1874f0ab2048c066891923aa028c50840d7807a22f4055871502ca001457888eb0b66214c0c688f905fa292c3da8765147e0b1c48c81230a3212340f191ab02f100f6055803d01a3062c429403d81561cb4494803d15e223ac0c688f905fa0d2406891cf0a3a1ee440b80d708ea32947858c9a81af00f457888eb000a02ac0c688f905fa0d248e787b50eca1ecc3d387d701a21cb4494835b0abe16141c087150d9a1b8436d8f2f0c92138c1d480a1017203042218171161604ac20e84750a5203348f388cc81a300f457888eb000a02ac0c688f905fa0d248e787b9102e1ecc3d3872d12520d6c2c2871506a6098c34a865f1d261b343708d39119a04fc095403d8156062c06888eb035e00f4490850909120abc47c834906aa214c3bc82f505c9034601e85591242142424482af11f20d2417e86d70b66214c51b87b30f6a1f943b2816f024615bc12484dd0202055a01ec0ab0316248448c80d70dae0abc47c835b007a22ac183858507021c540b2800510a628b43d987b70f4e1d2c06888cd0442050409582ff02023592068c0d10381035e15788f9007a22ac183892101561c540b288eb1ac623341ae85b310a60b841c6403d81560abc47c834912420e040b2800501ae23341ae85b310a62c5c3d987b90f361f5c40b80e1046a00f2070c0d1124215bc15788f906922c5c3d987d70156001417f872d020224a475a847501c108d649086d7055e23e4002838102ca035c46685b310a615bc0558349162e1ed43b287b30fca08d4091816f02d614ac05084dd02ae04044a4423592421b5c15788f905fa00141c0816501ae23341ae81a301560d241aa8b170e1a196c3d986b50f4e0aec92c8277059e04ec508915d046a166c49484cb074e098a124c38d0f6e1d2c3da87650f660d241c081650a1215640b880a10282233406882e50382485c12488aa85cb05941c080ab071a1edc3a58141119a0d74170c7b9102e1ecc3eb879b007b00f416fc72d125105060558715000a1cb406b8d63125222ac26688ea82030abc47c83490ade0e040b280050c72040448c85590602237414d8a3f02de22f4091864f125211d40a0838d0f72205c34990730cda22ac06b88cc82830bd417e814114b623aa14dc76f0eca1f943da8b1725e60e346ba88cd11d60bd4455829b04f6298c36684de820318e42b780050156157c15788f90b0a059438a872d125211d417085511c020b7c24380a10ede1dd43b287e50ec6205c3da81010d2e1a4c1c684590e0e1bf426e42e1800a02ac28f872d074e157c15788f90a8e14e48d590d305c216ac35386bd1d863a4c46e81831f323e2c181886518e50b862c283810f1a150c89a8e391d250b7e1d3851f0c720d242af858502ca1c542a88e01091e02840b58123099617342a18e93182e38e4733860500d21d9c34b42db85fe0d4c0ab82db182e3d5c74942db9d42342a15bc191055f03cc154c7330155096e2ac891881e702ac0c7825b10a602ac0c680f31251096e05587311255035e11083551dea035a128cb5705c63212126c2f705ba2d4211dc3a1073e0b841b48c8e844b02a4423420b910e21fc6eb8894838b0c8c7744145914e21f417d889d02ba051460c4163913e22cc0b188d2833b113c2288bd882c7067400c4115863e111a07ec20b0a1e135c2698c3081db03b407e84d709b62f9207eca19177103b65f48bf709aa2ef2038c09301de00cc076406b887e1a7c0da404f809e01ac5f682eb17cd01ae14982f317c5013e5f58be505da2fc2025cd5502c61322010c02100960834022404b808a0234002804b1eda2a3c2e292e68097012c64c82eb1949012e022862505fe1bdc02582eb05ba328c64183d91cea00bc772808b1cee014c27484ff1442232a025cc97191a39d42e381730c4217d46408c9518be00bc0458e7700a613a427f8bc704a2232a022c04506660bdc646404596a60bac5aa40218be600847168f45008701141998375190500861068021008601165a8817316a9010e2f98e6516aa2cdc22983d916b90086101833318c207941ba83330042320a015c7250cad008600c85f31d8217241ec86870d3e328464f86290b7a008401a83b508563fc45e4804b0f1e203c320402180322e840108e651791008603587550ea6371c3418e5b009632e200cc3f1188e00845a1804f000300040108b4307e2311c0218045008e305461c8c43003230fc6f58c490df600aa00cc0211686011461c8047188618040218c1507e2311c38286ff189e3794628400181560fc4623800118a2096c0108b430032126c19b87e91c2a3b240384019803201c6621800500422d0c15b8c4907fe310400e85f307e2311c0008c510dee313c37f8c3f085603f40f2820300e230e43aa87530bd63654341839314c2071424f8c15057e2ff408a806302b2063449940fd8abe311462083f1188e314437b8c4f0b8e096c0108b43044a1d743438c4b0886111c11d80fd12422efc4cb90b080330fc4623800118a21bdc62782b7189200845a183bb1d9200143ea875b188a104c1d5801903ca40bc1f5401987e2311c0008c510dee313c37f8c3f04b6) (ReplayFast.packedGroup 6 0x141f88041014e165c0c7801701be16cc81781471dee0ffc0878301017a3d741bf87251f363eac6c78145078613f4072813b20c62954120831322fe4964081814912ee11e443e4145800a1a1c1ff83011f363eac1bf8ef71f16367c242816d238a071429992590282058c0f38144828f029c02083f1000a1a1c70c83a90b8a051a056d0dd1769029e0558005002e0fc402080a7015a05e40c78aba82f302ac2cb826f0bea157c6f7837f211a09c419d822912ca051c1d4840d1c3610dc0874147a5ce104a056c0ab014e063c02083f1002e16cc0028687019a042c20983a9015a04cc7788def125635346a288868267165c05540ad8156165c05580ad031e005c343813304521cdc75e86ef1bdd04ce05583f1000a02b402080a70216104c1d48613002e0eac4d182e1019a063c2d985af026624ac6f780d502ba3eb409a805d1126051c4908e0b1a9e1ecc47c8b1f117902b60558041000a029c1f8810b08260ea43098a91002e0eac4d1818f0abe1a1c2bd84951ffe13e4211858d0e6d029e055818f0082005c002855f0d0e17cc1ff80a70af60f0c0bc81091642365c223854d0b8a02b439b41798156010400b85f3014e0f0c2bd8ef7000a157c137810f017a4374099892b0e2a02b427286191b2504ce055818f1569029e7898d9f04dd010634380410bde0932020c3f1002e1a1c0538133008232ac1758c948267005c3438669015624ac2be82ac8083347c0208d0e814f17cc0cb404185ee0b745c08cff02161724431826e802f02ac34380170bde14d4002855f031638a433f8631089202fc00ec8cd00820d7400e4041910e4564459401d86920e2c3d98d4f1bfe224a00bc0ab000a0fc40c580170a6a1a1c17d857d0c4a09340f18179004e16a42f9837b003a39bc0ae80dd05f23bbc93c8d8f043e195200ec4ff016e129200bc0ab0b36005c1818ca0802f0c0c655800508561a1c07b8017017e04340848b5d179e01042288c9507fe322400e806d0eaa365456b838f072632f42dd849b1d2a32e200bc0ab0b2e32ac00282fb0316063c07b8ba5051e3254187840d074e043c5ae8133019a011c00b8c0b00da1d4c70a8ec9197e24e465e84a1119222344798259014d0c3e0558d97088e104c21185c501060354120831318f50a3e0558ef707fe043c147805f01e90c0e33688cc855b0dfc0bc42a3867248149038357055a0a8c10743018156157c2f7832885f702ac495818f03162334057857506922c3217cca5301550b961878736826f02ac2bd8da9026e13f2171c0ab0b360b9a170ce6701550b7e0858c64849b1894013861c831b063416f824d190102d64d192070169079e00c81e709850b7e0c6824d06ea2d4a0f3c1e703e62d2216dcb3120863192167c1b515661f8a163c04516ae0bc464742bf96aa326c166804525b6327215dc44f08a231ec7d88bc28537084c6ce82e6852b001c7b841e998ba07a45a840ad9bde02b42794139865204e42498e80851f026c0498d9684f3173c3844277892a2942128ccc919d6338c1b58c0e84932ccc1474235859a0a4c5aa422596b232741998ca6840b349c68083691a41069e74581a70799080e35085330d09078e31280271b0104fe09f81e316120b3450041e386660a4c504413f827e28120e0c35f0f3d06be8e28ef8832b091441f417995a6009c312416f80aa05ba0b9c17902e60da464e417999060a4c6434105954e497c38440e181c2009c41440c9895e403204ec105013902de06480b682df15740438a1b0a322fd2039c55f1e75014621e88b4809b3f844f44043998633541ba8b64804f05bc2e48619004e0814745804c804f010c30b86190b46009c7a28fd4804f172c0b78c45008617242e381e500a21e3c6e3802719050146021816f0b9218640f28c731906318464682dd00a21fcc7568c9b00e6307415f8ca509d63b8a026c1791905009e0138c731fee328a021c5c9041a1864021816f193607942e580191906171c65181791ce230740d78c030b62185c2e28203193e168c7318e6525b60f346528183009a47141878dfd13de2be40ca41af894628d20c6c251191d01366308a21009a32820bccb5505c632320b7c617125218641b24143821a035a080c4ad001b168c080800d079904ae0da812b088d05062548314827f2c0c1558b148257365c3168964820b161c2a841038c0e04d44d68c0e820316941d6842881c31a7431240d78086321464d835116ad03465a3882081470894459407d963a30443b0403d81560b7c2d98853007a237423a807d1232197435d8ca280fb01f40518263007a237405585850e2a05940028519091a374c462842511d6283c1a6827905f227bc6d186b50206048c0c183cd052a13e43d186cd103e1c2a051c03d11ba02ac002818d069a23e4181838d0f6a1d943d1814302ea231413c88ea80fb16cc429803d11ba02ac00282af124223e41a2830305b60e3408087b506021d9448c851f1d6a0e9c2a38a2f1cbd00f605580d100fa035c49080ab007a246428f872d05b624a201ec03d117a035c15788f9147e24841a7856f053501f606b82af11f22484055803d117a0d3c002872d031624a442982db0ade0404051827b01c20bd418388ab21061d8403e8919053628fa03ec55f1d6a01f47338547084a11544e480c281c302ac00280d7124200f415788f90316))))) (q (q (q (ReplayFast.packedGroup 6 0x87c08780351ee204cc0e180d91c4a02ec96d85b302ba019c2fa824d067a0114376812f195d03660b384911da102ee0a1821f021e092c76a80350b6614d405a848d038609942e48f7101ba078c4148ed1086e02fc366833d0662059c19d8803143a3de405d8a451606114c58c40bb925602bc1a48263017615e41c382fd01b22302132c1c305ce04fc768800c843f050c0848265205a017c001800d1b7a1d6405a81c3043e374c21a82598d42007210fc21f04b1099e2f88e8684cb011412c426390fe369c440425996ae326c12c82ab00be36f4112425f959204da12ccc8f05e2326a125c0ad0082405a0a1c1430039088602b88268287050c1108233861a00120d2c1a506963212110c23b036a0164085810d000a0344745818520963d0c23485470a82109427e8221043e08a692688cc844301046d189c91aad087e1b18918843b3a2c7a2821280b7016c1f3421b85ea08441204149894633ea006c00d052a36f2006c21b159a070c24680b5015a04fc2a8800d076a251c0038148843737b41d8847d0766168c12582e6843302d40568bf481db033c076418f8d3e0864490821b031e0bfc647418f85ba063a10dc18d1242320434f8447005204340438055190a0bac26a8c2e8433063405a8d8f088e13ec014810d1c21085e367892a842b44fc0b141b38b5e2cac0d9402b816a151c8588631005613ea105c3210fba2b7a0a4c0ad029204fc0048432840b01040b48d6e83c702d412681e3114107be10283cb05260d2c68341e182da2ae409b41cb842e022410c40438086072c1a883dc83972d841998cc4838307bc64e41bd837a070468f82f31a1d070614982ed1a2906f66968d1905d634920cbc5fd032d06960b98ca6832f492c0ec418f991e326c1698c84815709dc055418b9d1a02aa039c073015504ae09580aa82df05bc055417987aa02aa0bbc177015505b697580aa82c729440554149867e02aa0a3c4150155012e02580aa8123024405541459efe02aa09cc4e3015504de52b80aa82071a8c05540f9900e02aa071cd55015503466cb80aa816b15ec05540b38a3202aa056c55d0155029e2bf80aa80bb1cc405540498b3202aa020c55f015500764948017803a0d9400e8263002e327200ec0ab031e23e400e8d4512550076055818b112602ac0c780490d0e23e400e80410aee029c02e82211ab2107c13580cd01a1029e10e88cc809302ac0c788f90156001400b8041031e062c1f8801d009204343c9810b00fe22ac59882f5014e0c4c449838d0f66353c1a4835f015a3fa446640ad800a037c13787250a6604ec7e68dd11241029e055818f0082001400b818b07e20074024810d0f2622ac59882f5069224ac17d80b30415012616788aa803b02ac1f8818b031e010400b80050106084c10b81b50336009417a83ab0752165c0538049015a0d1c050843f11f20664394801d04d6086c1a4838d0f6a1e5c11988bc815b02ac00280170082063c1f88083042e084c01281b507560ea42cb80a700920b9c34380ad0b223c4c2338198815b02ac04180170082084c10b800507e206d41d583a9031e00942cb80a7009206f4153818b236208542b6801c809302ac2af82e7036a02fc9688099021e0dec1f2805f0e5616442fc81930091029e0558083002e010410b82f507e200140da82130316063c343892b05ca2a8c05f810f019a3534443866906923a12020c0ab0b36010404180a7015a02ac00b818f04820c4c0d440ad8156029c0208079010602b417d8fa50afa3a8a056c0ab000a005c05381990082042c0c7868706ee075c07c8737015615f4272891d01a9029e055804100f2020c03f8017000a157c34385fb1aba45f406f8013014e0ca41ed8ec2814f0104041807922fa01fc0028d5d01be004c140816704ca097c2fd83a915220d04053810d00e9029e3438d7b0dba481c00b8397196d01d605585fb0abe01d428285ae80a302ac7e68276808302ac00b80050abe1a1c0da82e707560ea404886011b3e0194874859f0082012477e84930326099c768834722f90126055855f0de616bc3188051089101060558d9f0122005c002855f033210fc21a810f1ffe268c17d84e51b39009e0f282ce802f02ac002855f0d0e029c2f78027017e005c33d8db30a09005e0558017004e063c0208005017e138c9688687014e2afc2f783f10b66157c2be837f21fe3a0489b8083068e1c941338049015a0eac0f081a5039604e4107834302760bd4449847911f102b605580e30afa037c2d989a3092e481c4a7865d2182258c0728136809302ac05f834709c63f5c8fc83a70cba02d2013c0ab014e010400b80050d0e009c130826704d201242be818f0cee1c9434c810b0212111c1d483ab226e0a8c4d140498156009c05385ef000a157c343867b1b6618c40848448804f02ac05385ef0cbe01041f880170b661a1c0c78103004e0124056892b0cf6082c6bd822921ce427c1b68a25027620dc41c882b09fe1e043a88aeb121e23d2056c0ab000a0104081834701060fc400b85b3014e1a1c0c780270092104c21b8597157e3a04056845d02760512056c0ab017a157c0568e24809317bc002868707fe0c0439288f9028e3e2c6cf80630092385c44988eb0ae624820a2c14511f1051e05588f9000a157c34381390276051644988bd0aee0702081c0ab0d0e) (ReplayFast.packedGroup 6 0xb404290391202410c2d9827d0242269416a815c8453111c1f8822884c70794125826304ca16bc2e8844707e20b0411442638082098a132c0410be60ffc2e585af04c7108c2ca8a8101a104e612581e507e2098c13281390656100422b801c84cb2acc26781b48273098c12581e5017e045409c86490de6180416f826e84c7079413283f104c5099602c8fb884c706d40448c6484b316bc4ef81b884970fc40f2801f011a092c0da824b1dee0fc406b424b83ca38b4125424d87e2007a125c1e504860fc4111424783ca090c3f141998d42066449442258b9e1bca111c2230449090e02c8f468007059c0018e25048508d654883a9038508a677581b483eb08a400c81f303ea2d62114c01923ae2d3a0c6c4130319088e11a8b570556326a0d2c04115220f442d7800f084644b20b9c1730349088664884d51841087e24c8204843b063c0024219835224a210bcf2f0e6d084606880048407372c10941b3892606ca0fdc0b3043100360da800d05cd078e06c82f8839f04340858290839b01ec17341c588a62f420dfc44f08b22f4a0dec8d3157a22ca0bcc24502f106ae1228fd90375065600f83bf0329069e0208448834302d41584179995220fa0bbc1a11b9a0e620acc0a7030d051e24c8ed08287108c21285af078e004a096c0ad025a261a09fc27b079e42848a04101860e1ef2075ca49032101de10b88f480c70ea4223405b8b66007430d81b700b602fc08a8d5f044603ac087405b9eba2acc223404b848a291c41f4045808a34a41668b84808b0a4c1998b8e803f00140998045028600bc78285350b6601040258f6100c6070c00f801d067a1a8431c8435210a00fc2a8848f21aa24ac2ba805b05ea269c495826f0c0602bc3668349070d016e0a18045005e3c1400e85b3003e070c03186a10c7200fc0208435009642142a8848f21aa12ac7db85351ec2013c13781cf05162eb2027c5ff03b1007e00e8143008a01dc017808b021a1a6c039801300b61a6c19e81e50cbe03842d9842b125615d41b0872110621d9400f810121ce224a00fc063008a012c7b08143005e3c14027810d01ee126c2ac9009076e4a1462b83bf0b62007a080c13b12323df418e40e18a6a23e202dc143008a00bc086869b00e6004c19e808b0cbe14d40258f6100b6419c12283bf0201016e34d833d125615d432f85350b66016c140808f015e43c4443408f8692468a02dc045021a14dc19e865f0a6a16cc0258f6102860574376805b07d204fc59585d72422038203bc65f008a043429a85b300963d840a1807700aa015c00e833d0d36023c18986ed04820fa409f84771c4e03864c183bf01c104fe32f822b015e0d241c487b3105a06ac84f89f0811f011408680410d3611242118537067a050c0178f050a6a16cc0258f6100c6051c101853305de168c17a80db076e0d64123808f039e0efc6318941125a04fc4a141478d360cf432f8045021a14d40258f6102863c9c357922108ee389c5ea83bf05ea04064c180e111662c4449540e192fe3a144c640df86ee155a06dc3151f060c4a031c0e1028601142d9802f0442012c00e833d021609bc49580630177232c6a4888e80c70bfc022810b00963d7c1d1404b808a050c05a804b154e07ec2d98e3b091a383c0e1814701be0374952842304cd012e0a18045005e012c0318177021a040406d9009076e421410885a30a6e39dc05d40db816a050c022806302ee070c0208e3b091a383c2a8894f0846007435080db02f20be2080c0b5008a050c08090091c76419a080c0450286018c0bb810d005e3c1429a85b3009604041db8d5b210a11842d385a30a6e01cc7a2804f077e0be40b1923300aa3f340ac8c3d0592390c0e2833d033206f44b7845310e1040605a8143008a018c0bb81c3005e14d40208e3b091a038c1d6808b1c1e154410281e1129e108c7e6831102020be406d801c827f260c7f4410187ae163435082e480c7012c05a8143008a00bc06c80631c7616cc04581c301be372c10889d702c601140a1802f016a03640318e3b0b66070c06f83b51c1e040206fc0b51c7600bc10281e11f9a36a2031c045028600bc06c83b711e2168c05d404b82860114017804b00c60366246929c80c7050c022802f00ae022c03181c90b66012c6d481cd01773d140b1404b8286011401780570116018c0e481cd0b66080470785df037e02d40bb804101be14d40868013038612547ff894f08463d1412283bf05f2058c3668e8700960ae41db85a71c860664350827480c7050c02280b500c605dc08680bb091a3a2c4f140bb816a00bc1db90850b4614dc7a289e280c701140a1802f00ae022c100806311e24a740b181a720e1018e0228143005e015c04580b5091a1e744f181d11e8901160a1821f021e092c76a8035017610dc0229009159e0edc93c85a30b4a0b9c09f83cd043a3a2c1e48063038613cc00e8535067a080c18981d8817700347b882e680cf0b1c15f40458176050c10f810f1daa01141738f5704b1016e142815d0dda04847b19206808b02ec96d8143043e043c01a8f710b9204cc1ec81c301b23894022805b086209ba022c143043e043c01a8f710266070c06c8e2507b202ec2e4804500ce08a410f810f028600d47b880bf0b6614d400e81cf867a24ac05782ff1196369c45c40678bea073c31140458286)) (q (ReplayFast.packedGroup 6 0x15c7cc405d83ca00b4046801f00563e3c1d58f5501a2108c2238317002a44841f8841100ae38a42e28e350e6d00b62d9801f805600b419e805d003e14d44958125015d007e00f802d067a00ac05d892a80bb0fc400f802d124207948e4815b00563ce419e801500ba4174076405d83ca007c03e8015005a013c81d83f3082247240ad802b1e72248402e8ab318ae318c52e822103d603ea02ec02d003e079403e804f002a40ec1f981d300560cf44ef85af0c061b34067892b15fe224a027c08900ad00b600e82b6803f079400a804f01120fc400f8057005a17140318d8f1eaa058a016c02d1de23d5477780d080af183c30a8064809f0fc401581e5002a007c81d804f07360aa402e85350d020fcc7c784ff0d9a015c10c892908ea070202bc92b10761c8c420401f803e0232027c01503ca104481d83a900ae013c0858079010a2acc1d3802b0116151c24a80d90a6e073c31785af016e13fc060881903e239a420f853a8183180c34d8d86816f17fc790925901e5022e05a81e502c60be44f182a11661021607a81810b520be42c687370bee3eda027c057002a079420883a920763e3c27f81630a6e013c3278216809f00540f2903b07e600ac79c804f0821015e0868190809f2acc06781de80570304042802b08160932015c02b0182079404280b7055e007c1d48b2b0626042c06f402b8182079404280b708ee2acc017801500562cc402b808b08160e9c1d48b2b0d421b0402790d481bf09bc1bb82bc816f0074042c0c1005e079400a808d07e602148b2840b075209bc02a8b2b1d02046449080df016d046613783a91d022cac00a84ff0aae0ddc6bb40df81be440a07dcc5f089e319a079c1e5062a0b6a060c1e5002a00ac06083f1082103961a488f881ab32445e68451193903060f2807c805700ac044c40d00fb0934046402b8056013403e826f058617d41bb825280fb041c0688547084616bc2f88fe3081e0be44908de3016d00ae2e28447020e3bac02b826f1fca01542e28145081e18540158dc9016e2482026cb2b1d020c02016cef109fd00a600c92810ad207cc5a984d5167d009e137837704da0cd41138d6b125d0056125804d0752079400a8027005200b4020807d0b5e108c224822503ca090c0e382471b3e364c272873680fb092c300804d03ca090c00a8027005200b43f1404d83ca092c00a8027005200b402685f90c022cc406885410b46108c0f2839b20fa0354189404d84960054068844703ca009c014802d0f1a013403e84050fc501f606884250a8e07940da8ec316620e6c39b8313062a0394578807f03210136068844703ca367c6c9811f154a013446a81d8809b034408f8aa5036a4624212854d1c26139439b804d062e14d46a981f117522ecc07d885110ce1552014c5f307fe3e642234027802a092c01383ff0619009e00a824b004e0ea401b83c10c0200a201bc0410b5e108c1924029849607940138243005a27cc1d383a9002a00a484387c1034900a612582a903ca009c121802d03ee0c5494b89f3074e0ea436083ab21aa17f41e28029002212644a780a71226036c7188c52805307940fb929713e6004c0148133129d00a6189811d023229bc0a0402784960aa400a802d088e192c37990d5248203ac1e085fd01a21094343842b03ca10145988a5d06260c54013819106f2036c6f181df08a62e946448cb301f608f2013cc630d0e03dc48082cb025a082c9258c870e02322a00ac1e508320fc40148015006e092c0f281b5075210fc3508b2b1eca009a014c24b005a00540148089003a092c00a802d00fa00a40da843707521bd40f281f500821f8c0488d9f0c023d942cf901d1ffe2aa40c8402983ca10042028029021a0f7a03ec1e5083201f2044c11f011101f600a802d038d005612581e50be60ffc00a80650c2a03ca032c04100c9005612583ff0be600dc016804103ca0054032c5af0b2a191430f401588060ffc77b8615002a430400e92b4802b100c2e385c50c2a0ffc0a28d8f00fa3bdc0f281e7084a16c400a806506250056268842b002a0064938853d03d212741f0838e80fb10940f28d9f1b263d945528065017a1cdc1b9819080cb039439b4037805a092c02081e5018202e401b81390be6100c32481451b1e16542a7854d0b5e185403e8d9f00ca364c7b2901f01ca136439b407d8806363c77b807d02ba0e6c0f3415d8c2a02e406081e50e6e039418981e680fb185405f82af0e6e01f40c84139817e079409c8059227904e601b80eb87e206d201bc0410496030405c81e504860ff41d483ff086e00dc01680899b3e1f8a01bc0b523620f0c548884a805b092c02081e5004a00b41d58ab3006e10dc05c8089016a0f0c425408983ca00b45598037046e02fc21f824b04ca04e41c283ab07520224012815d04b23c4c0cc81e501d506661548a4100ba1a020aec5f9033103ae0758312806f07940168ab304960ea407a83c1078a00da07ac0410b5e1924977403783ca00b4125826502720eac1218f8b21ba079451d8ab3070a0a7c14b83ab008200dc29b8f3b00260e6c09080f5032205f412440f580823cec2d9810f1ae203d201bc1e515660e1401289a50472193c00e803706de03aa01bc1e507220c4a016c1e50496099409c82630b460f041e28037045218e454086c701a2151c21283f1036a) (q (ReplayFast.packedGroup 6 0x16600a808d138601641e0913d21aa111a042c5470365020e00a81f7027a217a03fc31306f2036a02dc05b062e0cf449588cd11f20d2458b87b3105a416203cc015015a12343264077814e0814094406d8d3a38b403e405b80da0aa419e892b015e016c18391d9112501b600a80ce80b724ac43e8d49113101368cd81ad107d011e6028c0106d2301a01fc0151e6500e600a81908043035c00a80a702ca00e474582231ee23fec6de92db0be649e42e48e2d026e0c5c02f9095091a2a441688ed1166620a47f780850042140463a833318e5008600a820f004205e200ec08100f6004a00ac00501c2005419e801c802b005431c803f008214d42d9824d003a24ac099869f07e2224c026804700b6020c03f806d01a242cc2a390d5152e064c3d9824119ed01b61268083003a005431c803f008210d40af85ab000622aa02dc0150c7200fc12681b5236208d408d404d87e20054086806a808f16cc449824d12560d244909145019a0d1c08088aa803f010479d84491f9a067c37390b0802b14d42d9824d003a0cf449580470d420fc430d889306da3524026801f075610341ff8015036201b40878537019a2bfc36682f9016201dc0d5805a80db007419e892b0b66224c00a81b10ede01b200fc5b3003a011c1f88893049a0cf449586a11a92186c2238057021a042405e818d003e09bc466404d849a007402386a10c360fc40999015009a3ad40c583a714be151c02b86bd0d4e27b40c184fd2181011e32f804680db14d405080e504b605c201dd2a31fc209b200dc0d902c5005e5578ab303190056646824d003a001419e85351256006c0418015083e0c5450981b7188a06f40b0810b037e3a1200ac03b003a0cf449585b311260db429a8015002e323402384590cde438457f8d4f025e01dc058855b00b70c6408940478b66224c29a801d067a24ac84f88390ea20db40728046809b093403c808306e1011e1c588f88077093400d807f00f2020c00e833d12560fc400285b3112601046468eeb021600ec22c90e70276058c27f80ab0a8e036429b8181039e1114559925903c23c8201dc01b02162f2200dc01d07e200142d98893067a24ac0208015191a2df4173869f0d3a2e0400d845915fe2cec36681091dde112200dc4591242134c26a8272802f09340b481671202280200ac3f11936007403483f105ce1a7419e892b0b66224c2bc836d002a323400b8c3508b205ec3c088370e3e1b3436784ff1241005e00e806907e20b9c34f8017191a03dc037801b259e2d144b980b68037093402d8004802f31cc03482e307e20074126861b002e01a40c688ab224e07cc0308aab13f6000200bcc1d002b005c00e8535049a04ec646804700d22ab46398aab07e20b9c0c68c9b04aa186c34e82411942179400a8383188a1f543ad8970802b093400e860f0c360cf449580050b960e1401d8ab3009a26bc00a866f1195005e034824d002e00041f8824d000a0b84173818d193608248008a231806328c2508918802f323402380050856093400e801700d203dc0cd801b101a01b464e87550ea6186c6ca8e1515be02446418ca5081214d405b831305b22d1205bc24d003a0cf449582f505ce14d42d9861b10fa159444f409189b617a41c1408b807e057a042cb55166e114c5ae407d80fa33340df8cda80fb06740e28cd080eb16e40bb4065a02609e4122403180624b24061405d805e45ea016c3f1047500ae0ab892080530cf449540278052248200fc0410122367c6c990e90325005602080b50325000e0f28015003e0fc4157802b005a0b840c682e70b920eac03280f7096a187c8a48003201e01744cf831300ea2acc03e802701e2033c3af407d8626029c1bc80db230a052c0aa821e80eb0c4c4a883791492454c06d406580560074429404d817e03d2016c02b03ca189400a801f07e20b5a015c3f1003e00540f2818d05ce00ac01685f10d3e0134033405d83ca0c540dd81e6809b040c17c92870a6d00b61738d33031900ae00f83f1002a0b9c307818d0b9200dc21b83ab05c20abc0f2869d24ba00ac18a807c805716bc86a80410d3a04cc31b825910064a7492c400380ba00ac00f8015009a00b403281d703aa000c0428075125102160f28084805b007c00a81e5005a17ec0ea8003010a07940168fb1045a00645a581f318e611446384085853a26840fa407583ca08b47cc8b5b003207cc8df8c7280cb0ddc63281e7084209b42e585f11f45013600f8075224e019402e8015009a07b407d407d883e013203ac01f002a079403a91490b920fc40c6404d98e20134639407580ca017400f8015101624a40d481f9022e113c6594065803e005417081e5096a00b477980f9023e35742e08e1900ea003c14e89f7028d01760f2801f002a013c1f884b4809f2d745aa844f16a500b60f28c652052079a015c1e5048200ac00a8c7118e600b4026c44f18f500b6639801518e2007c0f284b5005a102402685cb0576079a016cc7303ca0aec632402b83ca090400f801518e231cc2278c7b1de6077470c8c64803f0fc40f2802b003e00b479c80a700ba061c1bc8ebf06460cb418b91c9011a0054032804f062610441d38e3120820e145984065803e0794016802b1e72017450883170e6d01760f2802d011a00547c78f550756111c068854700ba047c17c84110be2) (ReplayFast.packedGroup 6 0xde400f80010d3e001400b820508460ebc768803b230a0654141820903fe0ba2017c015000e06440418379012100ae00a80070322020c1bc8091002a001c0c8808306f2019c0108fcf010e00bc108402180a601540ac400d802a04cc19e8007003e070c0c883f1001a0b2437681fb004241bc0c682e300ee1a7c6e592b10329008600a8007067a003437681fb07e206442fe91ed0042038a006c0150266001c1f881c3032200ac08186e9026e36f400a81fb000206d403b81cb00de0032015c015003e0cf41f88001005624840528043008a03f46698d1700820a4c1068d1a808b3d8496d80451716348c1558d30808704cc00a833d003e0294015800707e206440bf816f012201066888d1706662dea003c015003e001c426401f800e246400a813303220fc400f800500d2010419e892b038600fc1b380431ba6020c20e803316022332021c367057d010600f83f1000e2464021892105fe326c07f8ba2803f001c00280411232010c49082ff002a00ac1f8801f16ae270c6474043802a06440fd8b3302fa0222020c00712320054099800507e2070c01f804103f612346e98ed10a72108c075803b0d4e0372020c01503220fc419e892100820d9c17f8b7c80830054099802b1f9e3a9c0298055030e0de41b386ed025e344201ac133002a00d476880c4805b00543d9882d220e21ea007c133028a18e40454007800e011c01683f10439001e023800707e20612003c005002a04cc023802d0096013424d8001008236f47a28ffb001e001c8e2809d088e363c0a292b50a9e050c15483f1032213f40c980af1b320cbc03082091512010a04ec69f0059011e016849b24f2001c6de804680bb108c32281a6808f126c0168ded24f200e494390090d3e0fc41df88bc805b0054099849b013a06bc0169009074a270c0178e11076e021c3c385a30b4a0aa4007819100ba2aa40ac868506f2314c1888a8900f900b600a849b013a06bc0168f452496011c05383f103de12840a481ee814f0fc40b9404787e2011a04ec2e31d16000424d80eb2012084a018c54900610236056828c80ef123403b408984be013a042c1cb000101460208324802300440284083816608ba03fc11f236101e60018fb680db191c00040619b5e000202fc11f2165016e00190cc80b302b44e440578d520322027c0b302d9013630b800080971844000403ba436000201cc64f23f20002018c54b0221009e47c91751179007e0c28017831e08ea006c001040606d2001c61b00030aa400a8191002a029c0b28001001a016c1f88003000a3edc3278115177628543398aed006602e41ef918507523b4404280168007000c002401780b60df40134003802e0fc402d837d0006007c013c15901d2009c6cf8da10965007e1f8805b02fa05440138d9f003d009e00a8001001a3d04173401f82a23e2c1374003802a00340e9800100b60c4c1208033000605f48908a1b05ce06e46c980828007016c0068033067a1bb4120831312420df4000868702b20fa478985db0b56000c2458ced175e337c5878ccb074e065a00bc01500920fc402d837d014e0004006833d09a2005c8e48b9100f243bc00f8313048200143c9802702b22aa415a903b005e16741e084450d3642c47cb8b3123da39a40938250804f00541f88001001a016c0be8f8f207600bc6c984470d3609ba00fc015002e029c1f8807917220124000800d212a05548b2903b000a00548b2802f088a167402c90b11e42262a00bc00500020fc40da8ab3001a46c4053816500b60ea411a83ab02360214768801f0626090400a804c80030054006805b0c1e1854548800108060ffc203801700be0b146c480b50d3a1a7c042803906fa009c6c98f971b060cd41938049013a00cc095402780b6000400b82c5001a1854307869f010a02d41ff840302aa13f436f80570009005e00680010806016c01c840706fa056424290951b261512000c01503220054030869f000245942ce80048003003434e869f004e0c5402d81650c2a183c54883131ac60fc400b806100620004027817d009200140cf8921077a03fc12a4001802a20fc0258305089e08c40004031802a041c8b1818c804f0fc4002805b00c200ec12e91d30d3e1a741be80a702ca003430a860f00823fd40be85af1bbe0a1c70d8027022a041c21b818c804f005400686150c1e1a7c34e805b00c200ec12e8ff50b5e474c0be816506fa377c14386df12421a9c7d5801706ae0ae48a58031004e225c6548305148e13542278c2280771a74030805b06fa029c00686150c1e0cf46c1826d002e3e8c01d817d0ad611fc37683e9124100ee02d841f0482383401d406187e20184044805b06fa05647aa823280c3016c1be815902ca063403f80611bd627ec6d6805b06fa056400686150c1e095c0468875083e01b2046c05b11e21a7403682711cd2107a03fc69d04de016a006c01500b602341f8819106fa0034057818d0b9234cc2d585f503b6005402d83f1001a06441be80af011a06340be80e9016224842f885f500fe12cc12083e88163172434f81a109fe17c404240af9ff636f402f8158801b00541f8819100b60df404682e71d1602440068e6502fa17f4225807f032d003600a819100b60df404683f105ce024400681c3036a056484a815309de01dc18981970799024681f875902b1)))) (q (q (ReplayFast.packedGroup 5 0x40e4837700360074009822704da1a6c006809300e6001200ec3f1000e000c0008009010206d46ea821280370fc4003800300020f0c0e64017801e0012006c01505520fc40038003067a00040c89095002e1bd400682e7036a072c188801d053608ac0d1802100d61a8432f80290aea1c8400cc8390ea20aa4013400d802a04cc00382a903220fc400180170dea00fc024801b0032031c0629203012e008c1be800d003a0c2403685510c5613c40ec4023802a04cc00b83f1000e000c37a8019018a025c00d84010552064484a803f00920cf4011848d0206154411f899b13b1008e19e83b923f6041200cc015000e000403d801b08020aa40c883f10006005c37a9095067a00cc1d3843f0d42085411f92211f6605fc0a690cb1d520be492e8f2d012a00c414481d90002081c0038003003200b401180d5000e00040f2868700ea17842f18c5e805b0fc40038003181a301437d8c068037005400382a90322000c00b909500920cf402f80050066003c21c84230d0a1a8200bc0150552064400d8017005a1134002402d802a04cc00380010552064400d807b0102005c0c083f1080213e427d814d1e5a38dc0328d690262023200dd09507e20aa4003800300020b9c0da81cb0622006c010821300de003414d4021854e0a940719012803b0fc41be800d161601bc783401b8266001c00183f1036a01fc154803f067a016c02e82350752046c2d786a100e616249104017802a04cc1548191212a00fc1f88049000e0004040807b002e00140108401074e00b434d843502be492c0178e4f003a01f41888207006a032c00d403598a6496404f8b0a803b00540998007000202041548191212a00fc024800305ea2a2410d80250aa23ffc06c801d09ce3d6a017c015000e000404082a9032242541f880030fc2078c301801d040207f47ad807d1cd22a22016c3f1000e000c19e86a1034e08fc7774021802a04cc0028007067a0aa40c89095002e08ac000808100f60fc40688547084a2c2c8658013065a13f409086cd0246008470b802a80430084015c2a911f1008600f833d07120f8c01680a91179007e15480e4802f0054003800101020aa40c8837d16162bf4002400d82663972003c2a9002a0644000801f000e0cf400682f51fde0de404189210d9604fc13d908307e200ac2a38021002e0b8a010c0150081005e00a801f001a3fbc1f8802b0a8e001c00082f503220cf401f81c301062484365827b21060de409f8b070d3e001400b8425006a1152006c3f1002a06440068379000e00ac2a3802f00760b8c010804180b2021a01dc01502660034017802b0a8e001c01f81910386) (ReplayFast.packedGroup 4 0x24aa001c015003e0fc4154800700062ea400e80290aea0e1c0514013802a001c00080110102002c006801b00121e2c1f880ab09fe004c3668019002d00761f880070006034c6568707196900660738029067a0aa41158019220d005e00a82a90321004600a81330016003400d8009000a01c43c582a9007e0fc40038003067a000403f82e7036a072c02d823507520c4408d80370d4201cc29b922104fe09a4808801305320482005c015000a003400d800900e201743c583f10552001c001833d00f211344c482151cf602640424009801a002c00b80090022024c000801d03a2001409982a9007e0fc4024819300a1007600a800d001603c4006800b002e024c008801d09260014003800300e6014434d8aa0803b04cc006800b002e05f40498011055200fc1f88049000e154427d8717078201440024017802a006c0774011802a006c04d80ee8017003400d80010392005c04d800b003a004a005c133002e15342a3841d000207241bb800d019a0fc4154800700060cf4005801122be053c14083bb0782048c27e8a8314c6062436686df05ea435421185af026a1a84031865f04c2028441a8343004205ac4ea89b50ee60f8c3d2831b02e900862ba84630e39005e099800103920fc402480070042002c0088fff0782009486d80168043)) (q (ReplayFast.packedGroup 2 0xc2c8418003000e2bec28880790c9e00e402b8f8115da0814127400382660054001848d00120034154803f000e0cf40c8817d009e23f41e08a2923da1bac15991890b5a4852001c0150012003400d83f10092001c19e878b000a01c4005801100260f04200800f21621b348bc800305ea00ac00f833d0b16) (q (ReplayFast.packedGroup 1 0x4015800312420cf43d0892a80030054015800312420aa4003833d000a24ac2b88361211e20e43a89175117a01e432f8191011e385c099800104f6) (ReplayFast.packedGroup 0 0x6000401e892a80030abc38d80008007005415b40018e6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31641 : (runProg 6 (evenMask 217) (s31641,get4 s31641 0) p31641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h62 h64 h76 h78 h80 h88 h103 h104 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4113 u12 12) u62 62) u76 76) u126 126)
  have u81 := (R (R (R (R Z4114 u12 12) u62 62) u76 76) u126 126)
  have u33 := (R (R (R (R Z4115 u12 12) u62 62) u76 76) u126 126)
  have u97 := (R (R (R (R Z4116 u12 12) u62 62) u76 76) u126 126)
  have u14 := (R (R (R (R (R Z4919 u12 12) u62 62) u76 76) u78 78) u126 126)
  have u39 := (R (R (R (R (R Z5034 u12 12) u62 62) u76 76) u103 103) u126 126)
  have u60 := (R (R (R (R (R Z5054 u12 12) u62 62) u76 76) u124 124) u126 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R Z5998 u104 104),Z1023,Z1023⟩,⟨Z1848,(R (R Z7228 u24 24) u88 88),Z1848,Z1848⟩,(R u113 Z2617 113)⟩,⟨⟨Z183,(R (R Z4923 u12 12) u76 76),Z183,Z183⟩,⟨(R u93 Z1292 93),Z6378,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,(R (R Z7643 u24 24) u88 88),Z2049,Z2049⟩,(R Z2837 u103 103)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5015 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1424,Z6596,Z1424,Z1424⟩,⟨Z2240,(R Z7745 u104 104),Z2240,Z2240⟩,(R u60 Z3066 60)⟩,⟨⟨(R u80 Z757 80),Z5460,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),(R Z6859 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u109 Z2420 109),Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z6060,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7337 u24 24) u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2677⟩,⟨⟨Z247,(R (R Z4942 u12 12) u76 76),Z247,Z247⟩,⟨Z1345,(R (R Z6452 u24 24) u88 88),Z1345,Z1345⟩,⟨Z2152,(R (R (R Z7663 u24 24) u88 88) u104 104),Z2152,Z2152⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z455,(R (R (R (R Z5045 u12 12) u62 62) u76 76) u126 126),Z455,Z455⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6656,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7800 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z907 u17 17),Z5550,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1734 u33 33),(R (R (R Z6974 u24 24) u88 88) u104 104),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3543⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4737 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),Z6136,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,(R (R Z7502 u24 24) u88 88),Z1970,Z1970⟩,(R Z2755 u62 62)⟩,⟨⟨Z292,(R (R Z4967 u12 12) u76 76),Z292,Z292⟩,⟨Z1364,(R (R Z6484 u24 24) u88 88),Z1364,Z1364⟩,⟨Z2181,Z7688,Z2181,Z2181⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z529,Z5313,Z529,Z529⟩,⟨(R u93 Z1499 93),Z6793,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2319 109),Z3320⟩,⟨⟨Z941,Z5671,Z941,Z941⟩,⟨Z1799,(R (R Z7095 u24 24) u88 88),Z1799,Z1799⟩,(R u49 Z2531 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4811 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,Z6256,Z1190,Z1190⟩,⟨(R u39 Z2002 39),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u39 Z2790 39)⟩,⟨⟨Z331,(R (R Z4991 u12 12) u76 76),Z331,Z331⟩,⟨Z1402,(R Z6540 u104 104),Z1402,Z1402⟩,⟨Z2217,Z7712,Z2217,Z2217⟩,Z3042⟩,⟨⟨(R Z563 u76 76),(R (R Z5380 u62 62) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1557 29),Z6829,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2360 109),Z3393⟩,⟨⟨(R Z986 u81 81),Z5798,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1825,Z7131,Z1825,Z1825⟩,(R u49 Z2578 49),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z6006,Z1030,Z1030⟩,⟨Z1858,(R (R Z7233 u24 24) u88 88),Z1858,Z1858⟩,(R u60 Z2645 60)⟩,⟨⟨Z190,(R (R Z4927 u12 12) u76 76),Z190,Z190⟩,⟨Z1307,Z6408,Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R (R Z7648 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2841⟩,⟨⟨(R u80 Z381 80),(R (R Z5020 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1440,(R Z6606 u104 104),Z1440,Z1440⟩,⟨(R u60 Z2245 60),Z7756,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u80 Z811 80),Z5472,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6866,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2446,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z6072 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7345 u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u14 Z261 14),(R (R Z4948 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1349,(R (R Z6460 u24 24) u88 88),Z1349,Z1349⟩,⟨Z2166,(R (R Z7668 u24 24) u88 88),Z2166,Z2166⟩,(R u113 Z2927 113)⟩,⟨⟨(R u14 Z478 14),(R (R (R (R Z5052 u12 12) u62 62) u76 76) u126 126),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1487 93),Z6690,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),(R Z7806 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3246 128)⟩,⟨⟨Z923,Z5589,Z923,Z923⟩,⟨Z1750,Z6985,Z1750,Z1750⟩,(R u113 Z2511 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4741 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z6172,Z1146,Z1146⟩,⟨(R Z1974 u104 104),(R (R Z7506 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2770⟩,⟨⟨(R Z298 u78 78),(R (R Z4972 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1380,(R Z6502 u104 104),Z1380,Z1380⟩,⟨Z2185,Z7694,Z2185,Z2185⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z536 u12 12),Z5336,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6806 u24 24) u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u109 Z2323 109),Z3328⟩,⟨⟨Z967,Z5697,Z967,Z967⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z7110 u24 24) u88 88) u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2551 113),Z3639⟩⟩,⟨⟨⟨Z141,Z4839,Z141,Z141⟩,⟨Z1194,Z6268,Z1194,Z1194⟩,⟨(R u39 Z2034 39),(R (R Z7575 u24 24) u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u39 Z2795 39)⟩,⟨⟨Z343,(R (R Z4998 u12 12) u76 76),Z343,Z343⟩,⟨Z1407,Z6556,Z1407,Z1407⟩,⟨Z2224,Z7719,Z2224,Z2224⟩,(R Z3046 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5401 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z6833,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3413⟩,⟨⟨Z992,(R (R Z5845 u62 62) u126 126),Z992,Z992⟩,⟨Z1829,Z7143,Z1829,Z1829⟩,(R u49 Z2589 49),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),Z6030,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1865 u104 104),(R Z7249 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2661⟩,⟨⟨(R u1 Z195 1),(R (R Z4932 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,(R Z6420 u104 104),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R (R Z7654 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2861 u64 64)⟩,⟨⟨Z406,(R (R (R (R Z5027 u12 12) u62 62) u76 76) u126 126),Z406,Z406⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6622 u104 104),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2254 60),(R Z7774 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z5508 u62 62) u126 126),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u80 Z1638 80),(R (R Z6889 u24 24) u88 88),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R (R Z2459 u16 16) u64 64),Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6094,Z1114,Z1114⟩,⟨Z1940,(R Z7362 u104 104),Z1940,Z1940⟩,(R u113 Z2719 113)⟩,⟨⟨(R u14 Z267 14),(R (R Z4954 u12 12) u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1353,(R (R Z6468 u24 24) u88 88),Z1353,Z1353⟩,⟨Z2173,(R (R Z7673 u24 24) u88 88),Z2173,Z2173⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5206 u62 62) u126 126),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),Z6704,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z7821,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u128 Z3300 128)⟩,⟨⟨Z927,(R (R Z5615 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1759 u97 97),(R Z7009 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2522,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4747 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z6216,Z1167,Z1167⟩,⟨(R u39 Z1984 39),(R (R Z7510 u24 24) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2779⟩,⟨⟨(R u39 Z310 39),(R (R Z4979 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1384,Z6518,Z1384,Z1384⟩,⟨Z2189,Z7701,Z2189,Z2189⟩,(R u60 Z3006 60)⟩,⟨⟨Z555,Z5345,Z555,Z555⟩,⟨(R u93 Z1527 93),(R (R Z6819 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2328 109),Z3339⟩,⟨⟨Z971,(R (R Z5715 u62 62) u126 126),Z971,Z971⟩,⟨(R (R Z1817 u97 97) u103 103),Z7119,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2555 113),Z3647⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4864,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1198 u88 88),Z6280,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2038 39),(R (R Z7634 u24 24) u88 88),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2817⟩,⟨⟨(R Z350 u103 103),(R (R Z5003 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1411,(R Z6572 u104 104),Z1411,Z1411⟩,⟨Z2231,Z7730,Z2231,Z2231⟩,(R Z3050 u124 124)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5434,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z6841,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2394 45),Z3452⟩,⟨⟨Z999,(R (R Z5862 u62 62) u126 126),Z999,Z999⟩,⟨Z1833,Z7152,Z1833,Z1833⟩,(R u113 Z2603 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z6046,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z7332 u24 24) u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2670⟩,⟨⟨(R u65 Z232 65),(R (R Z4938 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,Z6436,Z1336,Z1336⟩,⟨(R Z2133 u97 97),(R (R Z7658 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2867⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5040 u12 12) u62 62) u76 76) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z6638,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,Z7783,Z2269,Z2269⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z5530 u62 62) u126 126),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z6947 u24 24) u88 88),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u128 (R u80 Z2477 80) 128),Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z6122 u24 24) u88 88),Z1128,Z1128⟩,⟨Z1960,(R (R Z7489 u24 24) u88 88),Z1960,Z1960⟩,Z2734⟩,⟨⟨Z283,(R (R Z4960 u12 12) u76 76),Z283,Z283⟩,⟨Z1357,(R (R Z6476 u24 24) u88 88),Z1357,Z1357⟩,⟨Z2177,(R (R Z7678 u24 24) u88 88),Z2177,Z2177⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5275 u62 62) u126 126),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),Z6737,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2315 109),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R Z932 u81 81),Z5666,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1763 u97 97),Z7059,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2526 49),Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),Z6244,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1996 39),Z7562,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u39 Z320 39),(R (R Z4986 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1395,Z6528,Z1395,Z1395⟩,⟨Z2205,(R Z7707 u104 104),Z2205,Z2205⟩,Z3018⟩,⟨⟨(R Z559 u76 76),Z5362,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1553,(R (R Z6823 u24 24) u88 88),Z1553,Z1553⟩,(R u45 (R u14 Z2336 14) 45),Z3357⟩,⟨⟨Z981,Z5757,Z981,Z981⟩,⟨Z1821,Z7124,Z1821,Z1821⟩,Z2574,Z3684⟩⟩,⟨⟨⟨Z174,(R (R Z4896 u62 62) u126 126),Z174,Z174⟩,⟨(R u29 Z1255 29),(R (R Z6354 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R (R Z7638 u24 24) u88 88),Z2044,Z2044⟩,Z2831⟩,⟨⟨Z354,(R (R (R (R Z5010 u12 12) u62 62) u76 76) u126 126),Z354,Z354⟩,⟨(R u60 Z1417 60),Z6580,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z7739,Z2236,Z2236⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5444,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z6850,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u45 Z2398 45),Z3458⟩,⟨⟨Z1009,(R (R Z5984 u24 24) u88 88),Z1009,Z1009⟩,⟨Z1837,Z7160,Z1837,Z1837⟩,(R u113 Z2613 113),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,(R Z6000 u104 104),Z1024,Z1024⟩,⟨Z1852,(R (R (R Z7230 u24 24) u88 88) u104 104),Z1852,Z1852⟩,Z2626⟩,⟨⟨Z186,(R (R Z4924 u12 12) u76 76),Z186,Z186⟩,⟨(R u93 Z1293 93),Z6396,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2050,Z2050⟩,(R Z2838 u103 103)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5016 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1426 60),(R Z6602 u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,(R Z7746 u104 104),Z2241,Z2241⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 Z758 80),(R (R Z5462 u62 62) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,(R Z6860 u104 104),Z1606,Z1606⟩,(R u109 Z2421 109),Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z6062,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z7339 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u14 Z255 14),(R (R Z4943 u12 12) u76 76),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1346,(R (R Z6454 u24 24) u88 88),Z1346,Z1346⟩,⟨Z2156,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2156,Z2156⟩,(R u49 Z2895 49)⟩,⟨⟨Z459,(R (R Z5046 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1484 93),Z6660,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7801 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3237⟩,⟨⟨Z920,Z5555,Z920,Z920⟩,⟨(R Z1735 u33 33),(R (R Z6975 u24 24) u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2506 113),Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4738 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R Z6140 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z7503 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2759 u62 62)⟩,⟨⟨(R Z294 u78 78),(R (R Z4968 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1368,(R (R Z6486 u24 24) u88 88),Z1368,Z1368⟩,⟨Z2182,(R Z7689 u104 104),Z2182,Z2182⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z530,Z5316,Z530,Z530⟩,⟨Z1500,(R (R Z6794 u24 24) u88 88),Z1500,Z1500⟩,(R u109 Z2320 109),Z3323⟩,⟨⟨(R Z959 u17 17),(R (R Z5691 u62 62) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1800,(R (R Z7107 u24 24) u88 88),Z1800,Z1800⟩,(R u49 Z2532 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,Z6258,Z1191,Z1191⟩,⟨(R u39 Z2003 39),(R (R Z7571 u24 24) u88 88),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2791⟩,⟨⟨Z332,(R (R Z4992 u12 12) u76 76),Z332,Z332⟩,⟨Z1403,Z6542,Z1403,Z1403⟩,⟨Z2219,Z7715,Z2219,Z2219⟩,Z3043⟩,⟨⟨Z564,Z5381,Z564,Z564⟩,⟨(R u29 Z1564 29),Z6830,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2381 u78 78) u126 126),Z3395⟩,⟨⟨(R Z988 u81 81),(R (R Z5800 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1826,(R Z7137 u104 104),Z1826,Z1826⟩,(R u49 Z2579 49),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z6008,Z1031,Z1031⟩,⟨Z1859,(R (R Z7234 u24 24) u88 88),Z1859,Z1859⟩,(R u60 Z2646 60)⟩,⟨⟨(R Z191 u76 76),(R (R Z4928 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1321,Z6414,Z1321,Z1321⟩,⟨(R Z2107 u33 33),(R (R Z7649 u24 24) u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2843⟩,⟨⟨(R u80 Z384 80),(R (R Z5022 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1441,(R Z6608 u104 104),Z1441,Z1441⟩,⟨(R u60 Z2248 60),(R Z7769 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u80 Z812 80),(R (R Z5479 u62 62) u126 126),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6867,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2456 u64 64),Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z6074,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z7346,Z1924,Z1924⟩,(R u113 Z2708 113)⟩,⟨⟨(R u14 Z262 14),(R (R (R (R Z4950 u12 12) u62 62) u76 76) u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1350,(R (R (R Z6462 u24 24) u88 88) u104 104),Z1350,Z1350⟩,⟨Z2170,(R (R Z7669 u24 24) u88 88),Z2170,Z2170⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z5056 u12 12) u62 62) u76 76) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),Z6694,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),(R Z7813 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3263⟩,⟨⟨Z924,Z5592,Z924,Z924⟩,⟨Z1751,Z6986,Z1751,Z1751⟩,(R u113 Z2512 113),Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4742 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R (R Z6186 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R (R Z7507 u24 24) u88 88),Z1975,Z1975⟩,Z2772⟩,⟨⟨(R Z299 u78 78),(R (R Z4973 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1381,(R Z6504 u104 104),Z1381,Z1381⟩,⟨Z2186,Z7695,Z2186,Z2186⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z550,(R (R Z5338 u62 62) u126 126),Z550,Z550⟩,⟨(R u29 Z1505 29),Z6807,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2324 109),Z3333⟩,⟨⟨Z968,Z5701,Z968,Z968⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7111 u24 24) u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2552 113),Z3641⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4847 u62 62) u126 126),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1195 u88 88),Z6270,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2035 39),Z7582,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2796⟩,⟨⟨Z347,(R (R (R (R Z5000 u12 12) u62 62) u76 76) u126 126),Z347,Z347⟩,⟨Z1408,Z6560,Z1408,Z1408⟩,⟨Z2225,Z7720,Z2225,Z2225⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5406 u62 62) u126 126),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),Z6837,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 Z2385 45),Z3417⟩,⟨⟨Z993,(R (R Z5852 u62 62) u126 126),Z993,Z993⟩,⟨Z1830,(R Z7145 u104 104),Z1830,Z1830⟩,(R u49 Z2590 49),Z3726⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3817,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1038 u88 88),Z6034,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1866 u104 104),Z7290,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2664⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4935 u12 12) u62 62) u76 76) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z6426,Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R (R Z7655 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R Z5028 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6624 u104 104),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u60 Z2256 60),Z7776,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z5509,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6890,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R (R Z2460 u16 16) u64 64),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),Z6096,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,(R Z7370 u104 104),Z1943,Z1943⟩,(R u113 Z2720 113)⟩,⟨⟨Z270,(R (R Z4955 u12 12) u76 76),Z270,Z270⟩,⟨Z1354,(R (R Z6470 u24 24) u88 88),Z1354,Z1354⟩,⟨Z2174,(R (R Z7674 u24 24) u88 88),Z2174,Z2174⟩,Z2942⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5220 u62 62) u126 126),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7830,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u128 Z3310 128)⟩,⟨⟨Z929,(R (R Z5645 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1760 u97 97),Z7016,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2523 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4749 u12 12) u62 62) u76 76) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),Z6220,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1987 39),Z7516,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2781 u126 126)⟩,⟨⟨(R u39 Z315 39),(R (R Z4980 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1385,Z6520,Z1385,Z1385⟩,⟨Z2197,Z7703,Z2197,Z2197⟩,(R u60 Z3007 60)⟩,⟨⟨Z556,(R (R Z5350 u62 62) u126 126),Z556,Z556⟩,⟨(R u93 Z1528 93),(R (R Z6820 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2330 45),Z3351⟩,⟨⟨Z972,(R (R Z5736 u62 62) u126 126),Z972,Z972⟩,⟨Z1818,(R Z7120 u104 104),Z1818,Z1818⟩,(R u113 Z2556 113),Z3649⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4866 u62 62) u126 126),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1199 u88 88),Z6288,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2039 39),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2820⟩,⟨⟨(R Z351 u103 103),(R (R Z5005 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1412,Z6574,Z1412,Z1412⟩,⟨Z2232,(R Z7733 u104 104),Z2232,Z2232⟩,Z3051⟩,⟨⟨Z724,Z5436,Z724,Z724⟩,⟨(R u93 Z1582 93),Z6842,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 Z2395 45),Z3454⟩,⟨⟨Z1003,Z5974,Z1003,Z1003⟩,⟨Z1834,Z7154,Z1834,Z1834⟩,(R u113 Z2604 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,Z6050,Z1042,Z1042⟩,⟨(R Z1870 u104 104),(R (R Z7334 u24 24) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2673⟩,⟨⟨(R u65 Z233 65),(R (R Z4939 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z6442,Z1341,Z1341⟩,⟨Z2136,(R (R (R Z7660 u24 24) u88 88) u104 104),Z2136,Z2136⟩,(R u128 Z2868 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5041 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z6640,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z7785,Z2270,Z2270⟩,Z3211⟩,⟨⟨Z883,Z5531,Z883,Z883⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z6971 u24 24) u88 88),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u128 (R u80 Z2480 80) 128),Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4734 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z6124 u24 24) u88 88),Z1138,Z1138⟩,⟨Z1967,Z7490,Z1967,Z1967⟩,Z2737⟩,⟨⟨Z285,(R (R Z4962 u12 12) u76 76),Z285,Z285⟩,⟨Z1358,(R (R Z6478 u24 24) u88 88),Z1358,Z1358⟩,⟨Z2178,(R (R Z7680 u24 24) u88 88),Z2178,Z2178⟩,(R u60 Z2962 60)⟩,⟨⟨Z512,(R (R Z5283 u62 62) u126 126),Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z6740 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2316 109),(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R Z933 u81 81),Z5667,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1765,Z7061,Z1765,Z1765⟩,(R u49 Z2528 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4790,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R (R Z6246 u24 24) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1998 39),(R (R Z7567 u24 24) u88 88),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2785 u126 126)⟩,⟨⟨Z321,(R (R Z4987 u12 12) u76 76),Z321,Z321⟩,⟨Z1396,Z6534,Z1396,Z1396⟩,⟨Z2209,(R Z7708 u104 104),Z2209,Z2209⟩,Z3037⟩,⟨⟨(R Z560 u76 76),Z5373,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z6824 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u14 Z2338 14) 45),Z3359⟩,⟨⟨(R Z983 u81 81),(R (R Z5759 u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1822,Z7125,Z1822,Z1822⟩,Z2575,Z3688⟩⟩,⟨⟨⟨Z177,(R (R Z4903 u62 62) u126 126),Z177,Z177⟩,⟨(R u93 Z1281 93),(R (R Z6356 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R (R Z7639 u24 24) u88 88),Z2045,Z2045⟩,(R Z2834 u103 103)⟩,⟨⟨Z357,(R (R Z5011 u12 12) u76 76),Z357,Z357⟩,⟨Z1418,Z6586,Z1418,Z1418⟩,⟨Z2237,(R Z7741 u104 104),Z2237,Z2237⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z750 u13 13),Z5450,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1592 93),Z6854,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u109 Z2409 109),Z3460⟩,⟨⟨Z1017,Z5986,Z1017,Z1017⟩,⟨Z1838,(R Z7180 u104 104),Z1838,Z1838⟩,(R u113 Z2614 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3774,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1025,Z6002,Z1025,Z1025⟩,⟨Z1853,(R (R Z7231 u24 24) u88 88),Z1853,Z1853⟩,Z2628⟩,⟨⟨(R Z188 u76 76),(R (R Z4925 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1299 93),(R (R Z6402 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2056,(R (R Z7645 u24 24) u88 88),Z2056,Z2056⟩,(R Z2839 u103 103)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5017 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1428 60),(R Z6603 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2242,Z7748,Z2242,Z2242⟩,(R u60 Z3068 60)⟩,⟨⟨(R u80 Z759 80),Z5464,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6861 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u109 Z2424 109),Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z6066,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R (R Z7341 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u14 Z256 14),(R (R Z4945 u12 12) u76 76),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1347,(R (R Z6456 u24 24) u88 88),Z1347,Z1347⟩,⟨Z2159,(R (R (R Z7665 u24 24) u88 88) u104 104),Z2159,Z2159⟩,(R u49 Z2907 49)⟩,⟨⟨(R u14 Z465 14),(R (R Z5047 u12 12) u76 76),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1485 93),Z6666,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7804 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u128 Z3242 128)⟩,⟨⟨Z921,Z5573,Z921,Z921⟩,⟨(R Z1736 u33 33),(R (R Z6978 u24 24) u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2507 113),Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4739 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z6142,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1972 u104 104),(R (R (R Z7504 u24 24) u88 88) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2763⟩,⟨⟨(R Z295 u78 78),(R (R Z4969 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1369,(R (R Z6488 u24 24) u88 88),Z1369,Z1369⟩,⟨Z2183,Z7690,Z2183,Z2183⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z531,(R (R Z5325 u62 62) u126 126),Z531,Z531⟩,⟨(R u29 Z1501 29),Z6795,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2321 109),Z3325⟩,⟨⟨(R Z960 u17 17),Z5693,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1801,(R (R Z7108 u24 24) u88 88),Z1801,Z1801⟩,(R u113 Z2549 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R Z6262 u104 104),Z1192,Z1192⟩,⟨(R u39 Z2032 39),(R (R Z7572 u24 24) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u39 Z2793 39)⟩,⟨⟨Z334,(R (R Z4996 u12 12) u76 76),Z334,Z334⟩,⟨Z1404,Z6544,Z1404,Z1404⟩,⟨Z2222,Z7716,Z2222,Z2222⟩,Z3044⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5383,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R Z6831 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2382,Z3397⟩,⟨⟨Z989,(R (R Z5812 u62 62) u126 126),Z989,Z989⟩,⟨Z1827,Z7138,Z1827,Z1827⟩,(R u49 Z2587 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1035,Z6018,Z1035,Z1035⟩,⟨Z1860,(R (R Z7236 u24 24) u88 88),Z1860,Z1860⟩,Z2651⟩,⟨⟨(R Z192 u76 76),(R (R Z4930 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1322,Z6416,Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2846⟩,⟨⟨(R u80 Z390 80),(R (R Z5023 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1444,(R Z6614 u104 104),Z1444,Z1444⟩,⟨(R u60 Z2250 60),(R Z7770 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u80 Z813 80),Z5498,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6871,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R Z2457 u16 16),Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u81 81),Z6078,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1936,Z7351,Z1936,Z1936⟩,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z264 14),(R (R Z4951 u12 12) u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1351,(R (R (R Z6464 u24 24) u88 88) u104 104),Z1351,Z1351⟩,⟨Z2171,(R (R Z7670 u24 24) u88 88),Z2171,Z2171⟩,(R u113 Z2933 113)⟩,⟨⟨Z495,Z5193,Z495,Z495⟩,⟨(R u93 Z1489 93),Z6696,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z7819,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3298 128)⟩,⟨⟨Z925,(R (R Z5606 u62 62) u126 126),Z925,Z925⟩,⟨Z1755,Z6989,Z1755,Z1755⟩,(R u113 Z2515 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4744 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R (R Z6188 u24 24) u88 88),Z1148,Z1148⟩,⟨(R Z1976 u104 104),(R (R Z7508 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2773⟩,⟨⟨Z300,(R (R (R (R Z4977 u12 12) u62 62) u76 76) u126 126),Z300,Z300⟩,⟨Z1382,Z6508,Z1382,Z1382⟩,⟨Z2187,(R Z7697 u104 104),Z2187,Z2187⟩,Z2999⟩,⟨⟨Z551,Z5342,Z551,Z551⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6812,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u109 Z2325 109),Z3335⟩,⟨⟨Z969,(R (R Z5707 u62 62) u126 126),Z969,Z969⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7112 u24 24) u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2553 113),Z3642⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4848,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1196 u88 88),Z6276,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2036 39),(R Z7608 u104 104),(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R u39 Z2797 39)⟩,⟨⟨(R Z348 u103 103),(R (R Z5001 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1409,Z6564,Z1409,Z1409⟩,⟨Z2229,Z7721,Z2229,Z2229⟩,(R Z3048 u124 124)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5414,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1569 29),Z6839,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u45 Z2386 45),Z3427⟩,⟨⟨Z997,Z5856,Z997,Z997⟩,⟨Z1831,(R Z7146 u104 104),Z1831,Z1831⟩,(R u49 Z2591 49),Z3729⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z1039,Z6036,Z1039,Z1039⟩,⟨(R Z1867 u104 104),(R (R Z7308 u24 24) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2666⟩,⟨⟨(R u65 Z226 65),(R (R Z4936 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z6432,Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R (R Z7656 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5036 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6630,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u60 Z2259 60),Z7778,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5521,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u80 Z1644 80),Z6907,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R Z2461 u16 16) u64 64),Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),Z6114,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,(R Z7373 u104 104),Z1956,Z1956⟩,(R u113 Z2726 113)⟩,⟨⟨Z276,(R (R Z4957 u12 12) u76 76),Z276,Z276⟩,⟨Z1355,(R (R Z6472 u24 24) u88 88),Z1355,Z1355⟩,⟨Z2175,(R (R Z7675 u24 24) u88 88),Z2175,Z2175⟩,Z2946⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5248,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),Z6720,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z7840,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R Z930 u81 81),(R (R Z5652 u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1761 u97 97),Z7019,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2524 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4750 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),Z6228,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1990 39),Z7546,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R Z2782 u126 126)⟩,⟨⟨Z317,(R (R Z4984 u12 12) u76 76),Z317,Z317⟩,⟨Z1392,Z6524,Z1392,Z1392⟩,⟨Z2198,(R Z7705 u104 104),Z2198,Z2198⟩,(R u60 Z3008 60)⟩,⟨⟨Z557,Z5353,Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2331 45),Z3352⟩,⟨⟨Z979,(R (R Z5752 u62 62) u126 126),Z979,Z979⟩,⟨Z1819,Z7121,Z1819,Z1819⟩,(R u113 Z2557 113),Z3651⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4867,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1200,Z6350,Z1200,Z1200⟩,⟨(R u39 Z2040 39),(R (R Z7636 u24 24) u88 88),(R u39 Z2040 39),(R u39 Z2040 39)⟩,Z2822⟩,⟨⟨(R Z352 u103 103),(R (R Z5006 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,Z6576,Z1413,Z1413⟩,⟨Z2233,Z7734,Z2233,Z2233⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5439,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),(R Z6848 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3455⟩,⟨⟨Z1004,Z5978,Z1004,Z1004⟩,⟨Z1835,Z7155,Z1835,Z1835⟩,(R u113 Z2605 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R Z6054 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R (R Z7335 u24 24) u88 88) u104 104),Z1871,Z1871⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z4940 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z6444,Z1343,Z1343⟩,⟨Z2150,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2150,Z2150⟩,(R u128 Z2871 128)⟩,⟨⟨(R u65 Z447 65),(R (R Z5042 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z6644,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,(R Z7797 u104 104),Z2273,Z2273⟩,(R Z3232 u64 64)⟩,⟨⟨Z894,Z5541,Z894,Z894⟩,⟨Z1712,(R (R Z6972 u24 24) u88 88),Z1712,Z1712⟩,(R u49 Z2490 49),Z3540⟩⟩,⟨⟨⟨Z87,(R (R Z4735 u12 12) u76 76),Z87,Z87⟩,⟨Z1139,Z6132,Z1139,Z1139⟩,⟨Z1968,Z7495,Z1968,Z1968⟩,Z2738⟩,⟨⟨Z286,(R (R (R (R Z4964 u12 12) u62 62) u76 76) u126 126),Z286,Z286⟩,⟨Z1359,(R (R Z6480 u24 24) u88 88),Z1359,Z1359⟩,⟨Z2179,(R (R Z7682 u24 24) u88 88),Z2179,Z2179⟩,Z2982⟩,⟨⟨Z524,(R (R Z5301 u62 62) u126 126),Z524,Z524⟩,⟨(R u93 Z1497 93),Z6746,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2317 109),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨(R Z934 u81 81),Z5668,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u39 Z1770 39),Z7066,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2529 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R (R Z6248 u24 24) u88 88),Z1186,Z1186⟩,⟨(R u39 Z1999 39),(R (R Z7568 u24 24) u88 88),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z2786 u126 126)⟩,⟨⟨Z328,(R (R (R (R Z4989 u12 12) u62 62) u76 76) u126 126),Z328,Z328⟩,⟨Z1400,Z6536,Z1400,Z1400⟩,⟨Z2210,(R Z7709 u104 104),Z2210,Z2210⟩,Z3038⟩,⟨⟨(R Z561 u76 76),Z5377,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z6825 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2356 109),Z3375⟩,⟨⟨(R Z984 u81 81),Z5774,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1823,Z7128,Z1823,Z1823⟩,(R u49 Z2576 49),Z3691⟩⟩,⟨⟨⟨Z179,(R (R Z4921 u12 12) u76 76),Z179,Z179⟩,⟨(R u93 Z1286 93),Z6368,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2046,(R (R Z7640 u24 24) u88 88),Z2046,Z2046⟩,Z2835⟩,⟨⟨Z360,(R (R Z5012 u12 12) u76 76),Z360,Z360⟩,⟨(R u60 Z1420 60),Z6588,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,(R Z7742 u104 104),Z2238,Z2238⟩,(R u60 Z3061 60)⟩,⟨⟨(R u80 Z755 80),(R (R Z5452 u62 62) u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),(R Z6856 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u109 Z2411 109),Z3463⟩,⟨⟨Z1018,Z5992,Z1018,Z1018⟩,⟨Z1846,(R (R Z7203 u24 24) u88 88),Z1846,Z1846⟩,(R u113 Z2615 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z6004,Z1029,Z1029⟩,⟨Z1854,(R (R Z7232 u24 24) u88 88),Z1854,Z1854⟩,(R u60 Z2633 60)⟩,⟨⟨(R Z189 u76 76),(R (R Z4926 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1304 u81 81),(R (R Z6404 u24 24) u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,(R (R Z7646 u24 24) u88 88),Z2083,Z2083⟩,Z2840⟩,⟨⟨Z380,(R (R (R (R Z5019 u12 12) u62 62) u76 76) u126 126),Z380,Z380⟩,⟨(R u60 Z1431 60),(R Z6604 u104 104),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2243,Z7751,Z2243,Z2243⟩,(R u60 Z3072 60)⟩,⟨⟨Z776,(R (R Z5471 u62 62) u126 126),Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),Z6863,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2435,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z6070 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z7344,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u14 Z258 14),(R (R Z4946 u12 12) u76 76),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1348,(R (R Z6458 u24 24) u88 88),Z1348,Z1348⟩,⟨Z2165,(R (R Z7667 u24 24) u88 88),Z2165,Z2165⟩,(R u113 Z2921 113)⟩,⟨⟨(R u14 Z476 14),(R (R (R (R Z5049 u12 12) u62 62) u76 76) u126 126),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1486 93),Z6680,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7805 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u128 Z3245 128)⟩,⟨⟨Z922,Z5576,Z922,Z922⟩,⟨Z1749,(R Z6984 u104 104),Z1749,Z1749⟩,(R u113 Z2508 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4740 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z6156,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z7505 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2764⟩,⟨⟨(R Z297 u78 78),(R (R Z4970 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,Z6500,Z1370,Z1370⟩,⟨Z2184,Z7691,Z2184,Z2184⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z534 u12 12),Z5330,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1502 29),Z6800,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2322 109),Z3327⟩,⟨⟨(R Z962 u17 17),Z5694,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1811,(R (R Z7109 u24 24) u88 88),Z1811,Z1811⟩,(R u113 Z2550 113),Z3637⟩⟩,⟨⟨⟨Z139,(R (R Z4836 u62 62) u126 126),Z139,Z139⟩,⟨Z1193,(R Z6264 u104 104),Z1193,Z1193⟩,⟨(R u39 Z2033 39),(R (R Z7574 u24 24) u88 88),(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2794⟩,⟨⟨Z340,(R (R Z4997 u12 12) u76 76),Z340,Z340⟩,⟨Z1406,Z6546,Z1406,Z1406⟩,⟨Z2223,Z7718,Z2223,Z2223⟩,Z3045⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5389,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z6832,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u45 Z2383 45),Z3399⟩,⟨⟨Z991,Z5813,Z991,Z991⟩,⟨Z1828,Z7139,Z1828,Z1828⟩,(R u49 Z2588 49),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),Z6024,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,Z7245,Z1864,Z1864⟩,Z2660⟩,⟨⟨(R Z193 u76 76),(R (R Z4931 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1327,(R Z6418 u104 104),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R (R Z7653 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2852⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5025 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1450,(R Z6618 u104 104),Z1450,Z1450⟩,⟨Z2253,(R Z7772 u104 104),Z2253,Z2253⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u80 Z823 80),(R (R Z5501 u62 62) u126 126),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6872,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R (R Z2458 u16 16) u64 64),Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z6080,Z1095,Z1095⟩,⟨Z1937,(R Z7354 u104 104),Z1937,Z1937⟩,(R u113 Z2714 113)⟩,⟨⟨(R u14 Z265 14),(R (R Z4952 u12 12) u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1352,(R (R Z6466 u24 24) u88 88),Z1352,Z1352⟩,⟨Z2172,(R (R Z7671 u24 24) u88 88),Z2172,Z2172⟩,(R u113 Z2934 113)⟩,⟨⟨Z505,Z5198,Z505,Z505⟩,⟨(R u93 Z1490 93),Z6702,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z7820,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 Z3299 128)⟩,⟨⟨Z926,Z5610,Z926,Z926⟩,⟨Z1756,Z6990,Z1756,Z1756⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4745 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1161,Z6208,Z1161,Z1161⟩,⟨(R u39 Z1983 39),(R (R Z7509 u24 24) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2776⟩,⟨⟨(R u39 Z309 39),(R (R Z4978 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1383,Z6516,Z1383,Z1383⟩,⟨Z2188,Z7698,Z2188,Z2188⟩,(R u60 Z3005 60)⟩,⟨⟨Z554,Z5343,Z554,Z554⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6818 u24 24) u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u109 Z2326 109),Z3337⟩,⟨⟨Z970,Z5712,Z970,Z970⟩,⟨(R Z1815 u97 97),(R (R Z7114 u24 24) u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2554 113),Z3644⟩⟩,⟨⟨⟨Z164,Z4862,Z164,Z164⟩,⟨(R Z1197 u88 88),Z6278,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2037 39),(R (R Z7633 u24 24) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z349 u103 103),(R (R Z5002 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1410,(R Z6570 u104 104),Z1410,Z1410⟩,⟨Z2230,Z7723,Z2230,Z2230⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5427,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),(R Z6840 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3451⟩,⟨⟨Z998,Z5859,Z998,Z998⟩,⟨Z1832,(R Z7150 u104 104),Z1832,Z1832⟩,(R u113 Z2602 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z6038,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1868,Z7318,Z1868,Z1868⟩,Z2667⟩,⟨⟨(R u65 Z227 65),(R (R Z4937 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z6434,Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R (R Z7657 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5037 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),Z6636,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2264 u12 12),Z7780,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z5526,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u128 Z1645 128),(R (R Z6920 u24 24) u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u128 (R u80 Z2471 80) 128),Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z6118,Z1127,Z1127⟩,⟨Z1957,(R Z7375 u104 104),Z1957,Z1957⟩,Z2731⟩,⟨⟨Z277,(R (R Z4959 u12 12) u76 76),Z277,Z277⟩,⟨Z1356,(R (R Z6474 u24 24) u88 88),Z1356,Z1356⟩,⟨Z2176,(R (R Z7676 u24 24) u88 88),Z2176,Z2176⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z509 u76 76),(R (R Z5256 u62 62) u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2314 109),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨(R Z931 u81 81),Z5662,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1762 u97 97),Z7024,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2525 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4783,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1171 u24 24),Z6240,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1993 39),Z7553,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2783⟩,⟨⟨(R u39 Z318 39),(R (R Z4985 u12 12) u76 76),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1394,Z6526,Z1394,Z1394⟩,⟨Z2199,(R Z7706 u104 104),Z2199,Z2199⟩,(R u60 Z3009 60)⟩,⟨⟨Z558,(R (R Z5361 u62 62) u126 126),Z558,Z558⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R Z6822 u24 24) u88 88),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,(R u45 (R u14 Z2333 14) 45),Z3355⟩,⟨⟨Z980,Z5754,Z980,Z980⟩,⟨Z1820,Z7122,Z1820,Z1820⟩,(R u113 Z2558 113),Z3680⟩⟩,⟨⟨⟨Z173,(R (R Z4887 u62 62) u126 126),Z173,Z173⟩,⟨Z1254,Z6352,Z1254,Z1254⟩,⟨Z2041,(R (R Z7637 u24 24) u88 88),Z2041,Z2041⟩,Z2828⟩,⟨⟨Z353,(R (R Z5008 u12 12) u76 76),Z353,Z353⟩,⟨Z1414,Z6578,Z1414,Z1414⟩,⟨Z2235,Z7735,Z2235,Z2235⟩,(R u60 Z3055 60)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5441 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z6849,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3456⟩,⟨⟨Z1005,(R (R Z5982 u24 24) u88 88),Z1005,Z1005⟩,⟨Z1836,Z7156,Z1836,Z1836⟩,(R u113 Z2612 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),(R (R Z6056 u24 24) u88 88),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7336 u24 24) u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2676 u124 124)⟩,⟨⟨Z244,(R (R Z4941 u12 12) u76 76),Z244,Z244⟩,⟨Z1344,(R (R Z6450 u24 24) u88 88),Z1344,Z1344⟩,⟨Z2151,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2151,Z2151⟩,(R u128 Z2877 128)⟩,⟨⟨(R u65 Z452 65),(R (R Z5043 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1477 29),Z6648,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,(R Z7799 u104 104),Z2279,Z2279⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z906 u17 17),Z5547,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1733 u33 33),(R (R Z6973 u24 24) u88 88),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2495 49),Z3542⟩⟩,⟨⟨⟨Z88,(R (R Z4736 u12 12) u76 76),Z88,Z88⟩,⟨Z1140,Z6134,Z1140,Z1140⟩,⟨Z1969,(R (R Z7501 u24 24) u88 88),Z1969,Z1969⟩,Z2750⟩,⟨⟨Z289,(R (R Z4965 u12 12) u76 76),Z289,Z289⟩,⟨Z1360,(R (R Z6482 u24 24) u88 88),Z1360,Z1360⟩,⟨Z2180,(R (R Z7683 u24 24) u88 88),Z2180,Z2180⟩,Z2992⟩,⟨⟨Z525,(R (R Z5312 u62 62) u126 126),Z525,Z525⟩,⟨(R u93 Z1498 93),(R (R Z6767 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2318 109),Z3319⟩,⟨⟨Z936,(R (R Z5670 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1789 u33 33),(R (R Z7083 u24 24) u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2530 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4797 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,Z6252,Z1187,Z1187⟩,⟨(R u39 Z2001 39),(R (R Z7569 u24 24) u88 88),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2787⟩,⟨⟨Z329,(R (R Z4990 u12 12) u76 76),Z329,Z329⟩,⟨Z1401,(R Z6538 u104 104),Z1401,Z1401⟩,⟨Z2212,(R Z7710 u104 104),Z2212,Z2212⟩,Z3041⟩,⟨⟨(R Z562 u76 76),Z5378,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z6826 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2357 109),Z3382⟩,⟨⟨(R Z985 u81 81),Z5785,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1824,(R Z7129 u104 104),Z1824,Z1824⟩,(R u49 Z2577 49),Z3706⟩⟩,⟨⟨⟨Z180,(R (R Z4922 u12 12) u76 76),Z180,Z180⟩,⟨(R u93 Z1287 93),Z6376,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R (R Z7641 u24 24) u88 88),Z2048,Z2048⟩,(R Z2836 u103 103)⟩,⟨⟨Z366,(R (R Z5014 u12 12) u76 76),Z366,Z366⟩,⟨(R u60 Z1422 60),Z6594,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2239,(R Z7744 u104 104),Z2239,Z2239⟩,(R u60 Z3062 60)⟩,⟨⟨(R u80 Z756 80),Z5458,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1594 93),(R Z6857 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 Z2412 109),Z3464⟩,⟨⟨Z1019,Z5996,Z1019,Z1019⟩,⟨Z1847,(R (R Z7227 u24 24) u88 88),Z1847,Z1847⟩,(R u113 Z2616 113),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31641 ok31641)
