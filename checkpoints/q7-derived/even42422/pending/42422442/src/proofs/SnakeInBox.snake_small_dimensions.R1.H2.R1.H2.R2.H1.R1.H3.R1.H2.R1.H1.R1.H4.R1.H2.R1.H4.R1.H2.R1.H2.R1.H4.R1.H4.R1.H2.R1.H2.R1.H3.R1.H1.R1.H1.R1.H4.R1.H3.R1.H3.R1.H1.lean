import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s29554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 1315106070263537668) (lf 9371909869724328706120) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 125358554284164) (lf 6051171644292049518604) (lf 125358554284164) (lf 125358554284164)) (lf 15906676901)) (node (node (lf 13490069641) (lf 6420178585559972954128) (lf 13490069641) (lf 13490069641)) (node (lf 103915460010125) (lf 1071941932861472780) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 8560226089090658467876) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605)) (node (node (lf 6420178585566483398790) (lf 138550143057966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 936838887815544859) (lf 101716973625493) (lf 101716973625493)) (lf 65426780905495) (lf 69826975031351)) (node (node (lf 10256632915856606773254) (lf 7379481342685233922078) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564843) (lf 1130537660848177232) (lf 1564843) (lf 1564843)) (lf 8389369885) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 1324114369164140550) (lf 1130481580922486792) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933703852103) (lf 6051207674188580175886) (lf 48933703852103) (lf 48933703852103)) (lf 16577798375)) (node (node (lf 42333143965709) (lf 7896107262643771342864) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810447) (lf 936833944174329870) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223437) (lf 7969885253729721565240) (lf 6510223437) (lf 6510223437)) (lf 17114718383)) (node (node (lf 5435957257) (lf 139650191573046) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508519) (lf 1130512369261789222) (lf 65424767508519) (lf 65424767508519)) (lf 8191327264458147414166) (lf 1024123)) (node (node (lf 7896026205551422750854) (lf 8265042159511796252716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 1130537662458789992) (lf 4094074909) (lf 4094074909)) (lf 8523604055) (lf 3162407))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 15637880999) (lf 1044920334828765192) (lf 15637880999) (lf 15637880999)) (node (lf 114912455614601) (lf 8560181040999756775438) (lf 114912455614601) (lf 114912455614601)) (lf 197919140249672)) (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485265) (lf 1130494775867523092) (lf 3154485265) (lf 3154485265)) (node (lf 5839167571) (lf 8560262136579375169606) (lf 5839167571) (lf 5839167571)) (lf 7986913395)) (node (node (lf 10134659219) (lf 1671244) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1130522266074546232) (lf 135802102669463) (lf 135802102669463)) (lf 123709622509769) (lf 2089213)) (node (node (lf 14832345229) (lf 7896107279136445759534) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 6124958618387998687240) (lf 8523358271) (lf 8523358271)) (lf 1585320401457315920) (lf 3178809))) (node (node (node (lf 11208417415) (lf 94567664025616) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 738675560435449868) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 9076536757075279380502) (lf 13758980235) (lf 13758980235)) (lf 68726792429645)) (node (node (lf 25840603766799) (lf 105564659515436) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 1130512368188047382) (lf 16308920467) (lf 16308920467)) (lf 16443416787) (lf 139104664576213)) (node (node (lf 99516339626117) (lf 9297933718055750565916) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937331252) (lf 1130533262130511942) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 2056415) (lf 3482023)) (node (node (lf 15100797073) (lf 139650057355316) (lf 15100797073) (lf 15100797073)) (node (lf 4362592313) (lf 9076626821371245559816) (lf 4362592313) (lf 4362592313)) (lf 1925351) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 9298113888429124780108) (lf 12148056197) (lf 12148056197)) (node (lf 6912925767) (lf 7305649320498383061004) (lf 6912925767) (lf 6912925767)) (lf 1892455)) (node (node (lf 2885804043) (lf 6715389541134645952528) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674276) (lf 1107970729880502284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 9076734923155465437220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298226494919463764140)) (node (node (lf 783713206245908614) (lf 116560312827956) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859460773) (lf 1130522264732368932) (lf 134702859460773) (lf 134702859460773)) (lf 135804653084887) (lf 140204310421687)) (node (node (lf 100615985488019) (lf 9298077834343338311710) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 1130531064315183192) (lf 1466523) (lf 1466523)) (lf 14832804045) (lf 3375389))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 738675560167014408) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 7674584203072756809742) (lf 48933166964745) (lf 48933166964745)) (lf 16040911047)) (node (node (lf 80999653353768227677749252) (lf 94568469331996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 1044920335231418382) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 7969930289725995352120) (lf 53331750395977) (lf 53331750395977)) (lf 16040960233)) (node (node (lf 9731956873) (lf 117660629778496) (lf 9731956873) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 1130522264866586662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 9076798001593970114710) (lf 2056435)) (node (node (lf 1286299) (lf 8265060173910305767468) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 1099008061853302892) (lf 8389107741) (lf 8389107741)) (lf 8523603999) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 15637717129) (lf 1071941932593037320) (lf 15637717129) (lf 15637717129)) (node (lf 14564335817) (lf 8560226076996030562318) (lf 14564335817) (lf 14564335817)) (lf 1908965)) (node (node (lf 112711552868493) (lf 100066161770526) (lf 112711552868493) (lf 112711552868493)) (node (lf 167128854790160) (lf 1130522263658627092) (lf 167128854790160) (lf 167128854790160)) (node (lf 14430150867) (lf 9076843028238220197958) (lf 14430150867) (lf 14430150867)) (lf 16443662547)) (node (node (lf 14161207443) (lf 1736788) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1130533261190987832) (lf 105015642742935) (lf 105015642742935)) (lf 123159866671304) (lf 2072769)) (node (node (lf 10551960982613777399830) (lf 117659421818926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 8559928836122088685576) (lf 8523341871) (lf 8523341871)) (lf 15101305041) (lf 3359035))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 828747552983023628) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7969930271034297679894) (lf 59928820162573) (lf 59928820162573)) (lf 16980484331)) (node (node (lf 2080497675) (lf 117659287601196) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864371) (lf 1044920335768289302) (lf 64325255864371) (lf 64325255864371)) (lf 14564368533) (lf 139104664461493)) (node (node (lf 810733704834072708) (lf 112160655638556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 1130538759688732742) (lf 12416639157) (lf 12416639157)) (lf 1728667) (lf 3178761)) (node (node (lf 15101075613) (lf 116560447045686) (lf 15101075613) (lf 15101075613)) (node (lf 1581245) (lf 8707754990291166740488) (lf 1581245) (lf 1581245)) (lf 1876069) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 7969822179145682452492) (lf 118210990497927) (lf 118210990497927)) (lf 7047274535)) (node (node (lf 11476787339) (lf 6715398548333900709904) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763625100) (lf 1130485979371716622) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747471) (lf 9076861023945032040484) (lf 7449747471) (lf 7449747471)) (lf 8523735143)) (node (node (lf 1140973581) (lf 139650057355316) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 1130533259848810532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 135804250415255) (lf 140204310192311)) (node (node (lf 118208171532423) (lf 7527055302971760164908) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 1130534362850115672) (lf 2056347) (lf 2056347)) (lf 14832738461) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3342709) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 828747552714588168) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9002749776382260445198) (lf 57729796874249) (lf 57729796874249)) (lf 15503777959)) (node (node (lf 81000834017453136398098436) (lf 105563585773596) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 1071941932995690510) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 9076734934150581715000) (lf 14027432137) (lf 14027432137)) (lf 16040927441)) (node (node (lf 114908697043081) (lf 112163608428616) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730988573316399126) (lf 1130533259983028262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 53332287348809) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 139649520484396) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1130537662861443182) (lf 12685058205) (lf 12685058205)) (lf 17114587351) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 127554490237064) (lf 1107970729612066824) (lf 127554490237064) (lf 127554490237064)) (node (lf 14564270217) (lf 9076861011850404134926) (lf 14564270217) (lf 14564270217)) (lf 15906726091)) (node (node (lf 112711552966797) (lf 116558836432926) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 1130534358286712852) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8781623070961850581072) (lf 14430134419) (lf 14430134419)) (lf 16309182643)) (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 1130538758749208632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584825608356753915930) (lf 3187075)) (node (node (lf 14966579351) (lf 7896026217641687826484) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 7674584199774221926408) (lf 12819292335) (lf 12819292335)) (lf 1843417) (lf 3350935))) (node (node (node (lf 1188989884648439812) (lf 117657408552976) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926403964941) (lf 936833944040112140) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 7674674287159932289060) (lf 114912724082829) (lf 114912724082829)) (lf 139104127639725)) (node (node (lf 81604190059559036492267526) (lf 98967723868206) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 1130534358420930582) (lf 64325255864341) (lf 64325255864341)) (lf 16443416725) (lf 1135041812513980596)) (node (node (lf 7822230220957683957892) (lf 6420241643651337650206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 1130522267685158992) (lf 516147) (lf 516147)) (lf 6510321749) (lf 3293449)) (node (node (lf 123158188507292) (lf 139650191573046) (lf 123158188507292) (lf 123158188507292)) (node (lf 13758963845) (lf 8560226073697495678984) (lf 13758963845) (lf 13758963845)) (lf 7852630117) (lf 3195219)))) (node (node (node (node (lf 80273610948740) (lf 3178857) (lf 80273610948740) (lf 80273610948740)) (node (lf 30239724199943) (lf 129752774959212) (lf 30239724199943) (lf 30239724199943)) (node (lf 126457260597382) (lf 8707800028486463782924) (lf 126457260597382) (lf 126457260597382)) (lf 7986798663)) (node (node (lf 1155085) (lf 7379517363785671557136) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 1130494775464869902) (lf 3154436111) (lf 3154436111)) (node (lf 12322920488879407054918) (lf 7969930279830390702118) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 17114718443)) (node (node (lf 5435957263) (lf 116560447045686) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 1130537657895387172) (lf 1499191) (lf 1499191)) (lf 135804653068487) (lf 1144050111280234678)) (node (node (lf 963857191810515078) (lf 8264952087519248678956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 1130533264412213352) (lf 4362575917) (lf 4362575917)) (lf 794719) (lf 3195173))) (node (node (node (lf 1220741) (lf 3277175) (lf 1220741) (lf 1220741)) (node (lf 12416508069) (lf 936833943771676680) (lf 12416508069) (lf 12416508069)) (node (lf 15638012103) (lf 7969822180245194080270) (lf 15638012103) (lf 15638012103)) (lf 197919140266084)) (node (node (lf 95118293049483) (lf 117658213859356) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 1130538755930636302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027399313) (lf 8560226107782356140102) (lf 14027399313) (lf 14027399313)) (lf 1941713)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1107976778201088038) (lf 105015777091735) (lf 105015777091735)) (lf 1549287205854937160) (lf 14093884496544902398014)) (node (node (lf 10478164998020038606860) (lf 100067235512366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 5239505895649074839560) (lf 16980091037) (lf 16980091037)) (lf 12986944728738600517712) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783114616842) (lf 698139315498287116) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8560262142083443769480) (lf 9076897043945958047764) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187)) (node (node (lf 7527046286980976582794) (lf 139648580960286) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 1130493676490096662) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 9076861061328427384936) (lf 64327135158293) (lf 64327135158293)) (lf 68727329415221)) (node (node (lf 10182981059645083369476) (lf 2080894) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 1130522267014070342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056413) (lf 3285391)) (node (node (lf 10671595665) (lf 109963242962996) (lf 10671595665) (lf 10671595665)) (node (lf 17114325167) (lf 7305739390291907379208) (lf 17114325167) (lf 17114325167)) (lf 1594336947366314084) (lf 3506497))) (node (node (node (lf 110510650499207) (lf 139647641436176) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 1044920335097200652) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771277) (lf 8707755005684329529380) (lf 14832771277) (lf 14832771277)) (lf 15906676909)) (node (node (lf 96216999387271) (lf 112161863598126) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025331) (lf 1130494776941264932) (lf 134702591025331) (lf 134702591025331)) (lf 65426915254343) (lf 1135041811574325428)) (node (node (lf 47830836371475) (lf 7527046288075924013086) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 1130533262801600592) (lf 1548459) (lf 1548459)) (lf 8389369941) (lf 3162383)) (node (node (lf 1351717) (lf 138551351017536) (lf 1351717) (lf 1351717)) (node (lf 14295867525) (lf 8707836055084459556872) (lf 14295867525) (lf 14295867525)) (lf 16443580645) (lf 3211609))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 123158724870216) (lf 12148121765) (lf 12148121765)) (node (lf 125358554316932) (lf 6789041407241773760524) (lf 125358554316932) (lf 125358554316932)) (lf 2007269)) (node (node (lf 900799099506311300) (lf 7084261372214724771856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304812884133) (lf 1130534357749841932) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611405) (lf 8707800041680603316260) (lf 15906611405) (lf 15906611405)) (lf 139104127590573)) (node (node (lf 711647915559436422) (lf 139649654702126) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 936838892849070116) (lf 134702591025317) (lf 134702591025317)) (lf 119311441748167) (lf 13798732086116386390070)) (node (node (lf 10256777031044682629126) (lf 7379517371482252951582) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 1107999867945271376) (lf 1564827) (lf 1564827)) (lf 15101305045) (lf 3211543))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 698139315229851656) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874311) (lf 6125057700878335901710) (lf 57729796874311) (lf 57729796874311)) (lf 15638257863)) (node (node (lf 42334217707533) (lf 109960827043856) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 1130517865209397262) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 8560181064089500958776) (lf 5436448785) (lf 5436448785)) (lf 140203773485231)) (node (node (lf 79724190736521) (lf 109964048269376) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 936839992360697894) (lf 65424767508503) (lf 65424767508503)) (lf 9076798002144061571222) (lf 1040507)) (node (node (lf 1269787) (lf 9298059827641410191404) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1108013062084804712) (lf 8389107765) (lf 8389107765)) (lf 6376054815) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 1130531058946473992) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 8781541969884674048014) (lf 128107668906183) (lf 128107668906183)) (lf 15638257865)) (node (node (lf 112709673787525) (lf 94568603549726) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461201) (lf 1130504671472320532) (lf 4362461201) (lf 4362461201)) (node (lf 7718232147) (lf 8707836089169320017990) (lf 7718232147) (lf 7718232147)) (lf 7852679219)) (node (node (lf 12013707411) (lf 138552156323916) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1044936279022436408) (lf 100617327796375) (lf 100617327796375)) (lf 123159866687700) (lf 2089185)) (node (node (lf 121506572181645) (lf 109962840309806) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 6789041405042750504968) (lf 4228309023) (lf 4228309023)) (lf 1585320401323098192) (lf 3211577))) (node (node (node (lf 13355901063) (lf 95667175669776) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 1130493675819008012) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 7969741119849947774998) (lf 15772246155) (lf 15772246155)) (lf 68726792429613)) (node (node (lf 2080514063) (lf 109962706092076) (lf 2080514063) (lf 2080514063)) (node (lf 1089971177462849682) (lf 936833944711200790) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14295916693) (lf 139104664576181)) (node (node (lf 117108525670533) (lf 7379481341585722294300) (lf 117108525670533) (lf 117108525670533)) (node (lf 171527639580724) (lf 1071965573368102982) (lf 171527639580724) (lf 171527639580724)) (lf 1826971) (lf 3514795)) (node (node (lf 15101075615) (lf 109963377180726) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702584) (lf 7674737322161552801800) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990887) (lf 3293511)))) (node (node (node (node (lf 1161938600137375748) (lf 3490145) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15369412773) (lf 138552156323916) (lf 15369412773) (lf 15369412773)) (node (lf 5839052807) (lf 7674584201973245181964) (lf 5839052807) (lf 5839052807)) (lf 7449944167)) (node (node (lf 9597722763) (lf 7527046280379342618640) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 1130538755796418572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747531) (lf 8560262117887677497380) (lf 7449747531) (lf 7449747531)) (lf 1957999)) (node (node (lf 783713206178758790) (lf 117659824472116) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 1044925283906158628) (lf 134702322458773) (lf 134702322458773)) (lf 122610110881943) (lf 135805995245751)) (node (node (lf 118208171532435) (lf 9371909846634584522782) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 1062968269717995608) (lf 2056371) (lf 2056371)) (lf 16980353237) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 1130493675550572552) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 7969732108252646506510) (lf 57729259986953) (lf 57729259986953)) (lf 16040911015)) (node (node (lf 81000833945388945089052676) (lf 95667980976156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 1130531059349127182) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 8560226100085774745656) (lf 53331750395921) (lf 53331750395921)) (lf 1958125)) (node (node (lf 114908697059465) (lf 1572928) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 1044926383417786406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1777753) (lf 2056427)) (node (node (lf 1302683) (lf 9371864818334892130348) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 1130537662727225452) (lf 12953559221) (lf 12953559221)) (lf 15101321431) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 15637880969) (lf 1130534357481406472) (lf 15637880969) (lf 15637880969)) (node (lf 15638077641) (lf 9076734911060837531662) (lf 15638077641) (lf 15638077641)) (lf 1908937)) (node (node (lf 95118293049477) (lf 105563719991326) (lf 95118293049477) (lf 95118293049477)) (node (lf 167130062766096) (lf 1044920335634071572) (lf 167130062766096) (lf 167130062766096)) (node (lf 16309199059) (lf 9076861042636729712710) (lf 16309199059) (lf 16309199059)) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1071957876786708536) (lf 135802505322663) (lf 135802505322663)) (lf 778333) (lf 1843393)) (node (node (lf 10551960982613777399822) (lf 123156980039726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 9076437670186895654920) (lf 8523341855) (lf 8523341855)) (lf 1843421) (lf 3391803))) (node (node (node (lf 1188959098322862084) (lf 109960827043856) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3020251173) (lf 1130504670935449612) (lf 3020251173) (lf 3020251173)) (node (lf 12249052440094493458444) (lf 9076861016248450646038) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 15906726093)) (node (node (lf 25840603750407) (lf 1409068) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412501) (lf 1130531059885998102) (lf 64324987412501) (lf 64324987412501)) (lf 134704738771093) (lf 139104664330421)) (node (node (lf 954848892909928580) (lf 9298077833243826683932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 972891874627551259) (lf 12953526455) (lf 12953526455)) (lf 2056395) (lf 3211529)) (node (node (lf 15101075601) (lf 9298122883533751631926) (lf 15101075601) (lf 15101075601)) (node (lf 1581241) (lf 8781541966586139164680) (lf 1581241) (lf 1581241)) (lf 7315726437) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 138553498501216) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 7969885229540465754124) (lf 127008023044231) (lf 127008023044231)) (lf 7986864231)) (node (node (lf 13624270987) (lf 7379481334988652527632) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 738675560569667598) (lf 1433647) (lf 1433647)) (node (lf 5033746447) (lf 9076626837863919976486) (lf 5033746447) (lf 5033746447)) (lf 69826438291503)) (node (node (lf 44531361898509) (lf 105565330604086) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 1071946881670430756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804116164807) (lf 135805189939383)) (node (node (lf 118209782210711) (lf 9297942734051098345516) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 1130537661385048152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16980353181) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3162487) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 1130504670667014152) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9076536752677232869390) (lf 57730333745161) (lf 57730333745161)) (lf 9076870068535266164902)) (node (node (lf 86321394720907) (lf 109961632350236) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 1130534357884059662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724066449) (lf 9076843020541638803512) (lf 114912724066449) (lf 114912724066449)) (lf 1958097)) (node (node (lf 14026940557) (lf 116561655005256) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 1071947981182058534) (lf 101717107957927) (lf 101717107957927)) (lf 53332287332425) (lf 16980549869)) (node (node (lf 33537050976269) (lf 98967723868206) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091061) (lf 1108016360619688046) (lf 16980091061) (lf 16980091061)) (lf 14967038111) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 127555698213000) (lf 1130538755527983112) (lf 127555698213000) (lf 127555698213000)) (node (lf 15638012041) (lf 7674584206371291693076) (lf 15638012041) (lf 15638012041)) (lf 15906726059)) (node (node (lf 6346382602072256233604) (lf 117658348077086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691405331) (lf 1130537656821645332) (lf 3691405331) (lf 3691405331)) (node (lf 16309182611) (lf 9076770976141740277840) (lf 16309182611) (lf 16309182611)) (lf 9224480056519836713138)) (node (node (lf 29139004465157) (lf 139652339056726) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 936857584546742342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827037) (lf 3195139)) (node (node (lf 12819095695) (lf 100067638165556) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 7969732104954111623176) (lf 12819292319) (lf 12819292319)) (lf 1843409) (lf 3375425))) (node (node (node (lf 1188989885118226438) (lf 123154966773776) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3020201997) (lf 1130517865075179532) (lf 3020201997) (lf 3020201997)) (node (lf 15906480331) (lf 7674737337554715590692) (lf 15906480331) (lf 15906480331)) (lf 130307900154029)) (node (node (lf 87420906365067) (lf 100067235512366) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 1130537656955863062) (lf 64324987297813) (lf 64324987297813)) (lf 9003002018649834406036) (lf 1135041812513849524)) (node (node (lf 954862087519248516) (lf 6641602572536254922782) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 94905178124558540946620442) (lf 1044949473161969744) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510321741) (lf 3326217)) (node (node (lf 1008911880251736208) (lf 112163071557696) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15369674953) (lf 8707800026287440527368) (lf 15369674953) (lf 15369674953)) (lf 7315693605) (lf 3293523)))) (node (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 1324087980348203014) (lf 698134917183275016) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1035945575462789254) (lf 8707836057283482812428) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7986798631)) (node (node (lf 24740957888523) (lf 100065222246416) (lf 24740957888523) (lf 24740957888523)) (node (lf 7449468967) (lf 1130504671069667342) (lf 7449468967) (lf 7449468967)) (node (lf 12322848423588385046542) (lf 9076770953051996094502) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16040943791)) (node (node (lf 1140957193) (lf 117659958689846) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796951) (lf 1130538757407031332) (lf 31339772796951) (lf 31339772796951)) (lf 122609976533143) (lf 1112522164304265398)) (node (node (lf 963870386419851410) (lf 9371756731943835041836) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575901) (lf 1071984265065775208) (lf 4362575901) (lf 4362575901)) (lf 8523620447) (lf 3227941))) (node (node (node (lf 1351813) (lf 3342711) (lf 1351813) (lf 1351813)) (node (lf 11208532105) (lf 1130517864806744072) (lf 11208532105) (lf 11208532105)) (node (lf 13490512009) (lf 8781478919489890746382) (lf 13490512009) (lf 13490512009)) (lf 1621353597059760200)) (node (node (lf 112710479093899) (lf 123155772080156) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 1130485979774369812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 8707800060372300988486) (lf 15101206673) (lf 15101206673)) (lf 1908945)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 1130538757541249062) (lf 135802505339063) (lf 135802505339063)) (lf 1549291054346977352) (lf 14093884496544365527102)) (node (node (lf 10537312397) (lf 7379562416274619760686) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 6789032397843495747592) (lf 4362592311) (lf 4362592311)) (lf 12986944728738600517712) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 1130484879725854732) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 7305649325995941199894) (lf 1663051) (lf 1663051)) (lf 9224444023324234301610)) (node (node (lf 7527046286980775231620) (lf 95669054717996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 747682760361295894) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 9076870070726705397868) (lf 64327403610133) (lf 64327403610133)) (lf 68727329300533)) (node (node (lf 99516339626131) (lf 139654889193596) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1044943975603830854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810587) (lf 3293443)) (node (node (lf 12953313437) (lf 9371846808334429126708) (lf 12953313437) (lf 12953313437)) (node (lf 17114325151) (lf 7674674271766769500168) (lf 17114325151) (lf 17114325151)) (lf 1892581) (lf 3522881))) (node (node (node (lf 13490004103) (lf 5829873768000938803216) (lf 13490004103) (lf 13490004103)) (node (lf 95119232770189) (lf 1130531059214909452) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906513101) (lf 8781541981979301953572) (lf 15906513101) (lf 15906513101)) (lf 16980484301)) (node (node (lf 96217938927759) (lf 116559910174766) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 1130504672546062372) (lf 99517816152213) (lf 99517816152213)) (lf 48934106488855) (lf 2023543)) (node (node (lf 47832446984211) (lf 7895981169550786134046) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548443) (lf 1071971070926241872) (lf 1548443) (lf 1548443)) (lf 6241820701) (lf 3244303)) (node (node (lf 1315079681447600132) (lf 139650862661696) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 125358554317000) (lf 8781623031379431981064) (lf 125358554317000) (lf 125358554317000)) (lf 1908965) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 139651399532616) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 7674485122781442850828) (lf 1630279) (lf 1630279)) (lf 16443547813)) (node (node (lf 1138699) (lf 7379409277394614468624) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1098963530625744908) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 8781587017975575740452) (lf 14832738445) (lf 14832738445)) (lf 130307497500845)) (node (node (lf 783705509597364358) (lf 105565196386356) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 1130517866685792292) (lf 134702591025301) (lf 134702591025301)) (lf 119311441748119) (lf 13798700558169410289718)) (node (node (lf 10256777044238822162438) (lf 7896107270340352737310) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 1130538760359821392) (lf 2056383) (lf 2056383)) (lf 15101305037) (lf 3277079))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 698140414741495816) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 6789140487533087719438) (lf 44535120453641) (lf 44535120453641)) (lf 15638257831)) (node (node (lf 42333143932933) (lf 139647641436176) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 972862741193359374) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 8781541992974418231352) (lf 6510223433) (lf 6510223433)) (lf 140203773452463)) (node (node (lf 9731956877) (lf 112163071557696) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258007) (lf 1130517866820010022) (lf 65424633258007) (lf 65424633258007)) (lf 9076770979996205891734) (lf 2072827)) (node (node (lf 237595) (lf 9371846803936382615596) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 1130538761970434152) (lf 4094009373) (lf 4094009373)) (lf 1040479) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 12416491657) (lf 1062934733338279944) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 9076689875064563744782) (lf 119310502125705) (lf 119310502125705)) (lf 1908967)) (node (node (lf 95118293082253) (lf 95668115193886) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362444817) (lf 1130512368053829652) (lf 4362444817) (lf 4362444817)) (node (lf 5839151123) (lf 8781623065464292442182) (lf 5839151123) (lf 5839151123)) (lf 7986896979)) (node (node (lf 14161191059) (lf 139651667968076) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 1130531062167699512) (lf 135801968418983) (lf 135801968418983)) (lf 119311374647496) (lf 2089153)) (node (node (lf 8117414155484147122316) (lf 9298059828740921819182) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 7674485120582419595272) (lf 8523341879) (lf 8523341879)) (lf 15101321433) (lf 3277113))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 747682759690207244) (lf 15771984011) (lf 15771984011)) (node (lf 128656552321162) (lf 7305739397988488773654) (lf 128656552321162) (lf 128656552321162)) (lf 68726792233005)) (node (node (lf 3154255887) (lf 112161729380396) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 1130517865746268182) (lf 1482805) (lf 1482805)) (lf 14832836821) (lf 134706483601589)) (node (node (lf 117110136348821) (lf 9298023790048298139676) (lf 117110136348821) (lf 117110136348821)) (node (lf 171528109367350) (lf 1130534361642156102) (lf 171528109367350) (lf 171528109367350)) (lf 1728715) (lf 3547567)) (node (node (lf 12953297041) (lf 9371846809433940754486) (lf 12953297041) (lf 12953297041)) (node (lf 1581247) (lf 7969885227341442498568) (lf 1581247) (lf 1581247)) (lf 1990891) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 123159530176596) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504451858438) (lf 7969732107153134878732) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7986815079)) (node (node (lf 11476770955) (lf 9297933711458680799248) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 1130484879860072462) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747527) (lf 8707836070477622345764) (lf 7449747527) (lf 7449747527)) (lf 8523735147)) (node (node (lf 1187857) (lf 1474612) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 1130531060825522212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804250415303) (lf 140204310323415)) (node (node (lf 118209782145171) (lf 6641611587432091074604) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 1130533263338471512) (lf 1400987) (lf 1400987)) (lf 14832803997) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 747682759421771784) (lf 15503646887) (lf 15503646887)) (node (lf 57730333810761) (lf 8560027918612425900046) (lf 57730333810761) (lf 57730333810761)) (lf 16577781959)) (node (node (lf 81000834017446539126980612) (lf 98966515908636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 1062934733740933134) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750363153) (lf 8781587028970692018232) (lf 53331750363153) (lf 53331750363153)) (lf 16040960209)) (node (node (lf 14026940559) (lf 138551351017536) (lf 14026940559) (lf 14026940559)) (node (lf 93696104703966975552176150) (lf 1130531060959739942) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 53332287348821) (lf 2072701)) (node (node (lf 1269907) (lf 123156845821996) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 1108015261108060268) (lf 12953559213) (lf 12953559213)) (lf 17114603743) (lf 3326251))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 101166211170440) (lf 1098963530357309448) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027399305) (lf 8560262105793049591822) (lf 14027399305) (lf 14027399305)) (lf 7449976939)) (node (node (lf 112710479093893) (lf 109961766567966) (lf 112710479093893) (lf 112710479093893)) (node (lf 167130062749712) (lf 1130531059751780372) (lf 167130062749712) (lf 167130062749712)) (node (lf 14295916691) (lf 8560262142076933308496) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1130534360702631992) (lf 135802505322647) (lf 135802505322647)) (lf 761931) (lf 139654889996480)) (node (node (lf 10671546511) (lf 139649654702126) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 7969669054559328321544) (lf 12953575607) (lf 12953575607)) (lf 15101272273) (lf 3506491))) (node (node (node (lf 9740205138888510980100) (lf 112159850332176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020251149) (lf 891797947766325260) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114947084) (lf 7305658340891777351716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726061)) (node (node (lf 2080497671) (lf 138550008840236) (lf 2080497671) (lf 2080497671)) (node (lf 31339638464533) (lf 1062934734277804054) (lf 31339638464533) (lf 31339638464533)) (lf 16443482325) (lf 134705544077493)) (node (node (lf 954862087519248530) (lf 9298113862040845713436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526453) (lf 972891879123910736) (lf 12953526453) (lf 12953526453)) (lf 1663131) (lf 3227913)) (node (node (lf 105563720745104) (lf 123157516910646) (lf 105563720745104) (lf 105563720745104)) (node (lf 14295867593) (lf 9076689871766028861448) (lf 14295867593) (lf 14295867593)) (lf 7852597349) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 139653010145376) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200129735) (lf 8707754992490189996044) (lf 126458200129735) (lf 126458200129735)) (lf 7449927751)) (node (node (lf 13624500363) (lf 7895990169053459496976) (lf 13624500363) (lf 13624500363)) (node (lf 3154468879) (lf 1130493675953225742) (lf 3154468879) (lf 3154468879)) (node (lf 7449698319) (lf 7674737338654227218470) (lf 7449698319) (lf 7449698319)) (lf 8523735087)) (node (node (lf 1140973577) (lf 109963377180726) (lf 1140973577) (lf 1140973577)) (node (lf 9002857884217955877012) (lf 1130534359360454692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 118211661586583) (lf 1144050111280365782)) (node (node (lf 118209782145159) (lf 9371729710346070769708) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 1130538760896692312) (lf 1548349) (lf 1548349)) (lf 9298167940976408625308) (lf 3490079))) (node (node (node (lf 1155205) (lf 3211639) (lf 1155205) (lf 1155205)) (node (lf 127005338427527) (lf 891797947497889800) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027399367) (lf 7305739393590442262542) (lf 14027399367) (lf 14027399367)) (lf 1908841)) (node (node (lf 95117487743115) (lf 112160655638556) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 1098963530759962638) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206733) (lf 9076861034940148318264) (lf 15101206733) (lf 15101206733)) (lf 1941737)) (node (node (lf 14026940553) (lf 117661166649416) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 1130534359494672422) (lf 101717107957911) (lf 101717107957911)) (lf 12691792317210438565960) (lf 9335178535360133824700)) (node (node (lf 51129237020685) (lf 7379517380278345973806) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 1130538762373087342) (lf 12684992669) (lf 12684992669)) (lf 17114587295) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 127555698196616) (lf 698136016963354636) (lf 127555698196616) (lf 127555698196616)) (node (lf 119311039013001) (lf 9002839851673342902292) (lf 119311039013001) (lf 119311039013001)) (lf 16040943819)) (node (node (lf 7526974222789667537028) (lf 1294366) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11289920813158069854226) (lf 1130538756333289492) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089988771796639890) (lf 9076861048134287851600) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2007157)) (node (node (lf 46732801187861) (lf 1835104) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1130517868967493702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810643) (lf 3219847)) (node (node (lf 14966579343) (lf 105565196386356) (lf 14966579343) (lf 14966579343)) (node (lf 17114325175) (lf 7305658325498614562824) (lf 17114325175) (lf 17114325175)) (lf 843877) (lf 3408193))) (node (node (node (lf 1188989885118226436) (lf 1179664) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7315234853) (lf 972862741059141644) (lf 7315234853) (lf 7315234853)) (node (lf 13758980237) (lf 7969885242734605287460) (lf 13758980237) (lf 13758980237)) (lf 16980484325)) (node (node (lf 96216999387275) (lf 105564793733166) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 1130538756467507222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1761367) (lf 1103514964915290292)) (node (node (lf 1237015) (lf 7084324430306089467934) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1130531063778312272) (lf 1564861) (lf 1564861)) (lf 8389402717) (lf 3195149)) (node (node (lf 123158188507280) (lf 116561118134336) (lf 123158188507280) (lf 123158188507280)) (node (lf 14295834757) (lf 8781587002582412951560) (lf 14295834757) (lf 14295834757)) (lf 7852564517) (lf 3342675)))) (node (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 1324114369164197927) (lf 1130480481410842632) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 126458200121478) (lf 9076861010750892507148) (lf 126458200121478) (lf 126458200121478)) (lf 6912794663)) (node (node (lf 42333143932939) (lf 9297978747454954586128) (lf 42333143932939) (lf 42333143932939)) (node (lf 7449468943) (lf 891797947900542990) (lf 7449468943) (lf 7449468943)) (node (lf 12322920488879407054862) (lf 9076861025044543668262) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17114718439)) (node (node (lf 44531361882121) (lf 1490998) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 1130504672680280102) (lf 65424767508531) (lf 65424767508531)) (lf 135804116066455) (lf 1144050110474928310)) (node (node (lf 963870385950048390) (lf 9371810775139363586092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 1130534363923857512) (lf 8389140541) (lf 8389140541)) (lf 6510338079) (lf 3260709))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 15637733541) (lf 972862740790706184) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013063) (lf 7674737325460087685134) (lf 119311039013063) (lf 119311039013063)) (lf 1621353597059760200)) (node (node (lf 112711552835723) (lf 1277980) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 738675560972320788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 8781587036667273412678) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 130857723298000)) (node (node (lf 5570207763) (lf 116561923440716) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1130512370469748792) (lf 101717107859607) (lf 101717107859607)) (lf 123709622509781) (lf 17114783983)) (node (node (lf 12684861589) (lf 105564793733166) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 7674476113383164837896) (lf 4362592303) (lf 4362592303)) (lf 1585320401457348696) (lf 3424567))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 698140415009931276) (lf 11611234443) (lf 11611234443)) (node (lf 630859) (lf 7674584207470803320854) (lf 630859) (lf 630859)) (lf 1941613)) (node (node (lf 7527046286980976582788) (lf 98967589650476) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12282388627) (lf 1130494776001740822) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230546) (lf 9076897092324469669996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 68727329169461)) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 1130531063107223622) (lf 1515577) (lf 1515577)) (lf 1827027) (lf 3326211)) (node (node (lf 15100797085) (lf 112162266251316) (lf 15100797085) (lf 15100797085)) (node (lf 9371810785588483047582) (lf 7969822176946659196936) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1925349) (lf 3547567))) (node (node (node (lf 9731907717) (lf 85771570872336) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125925) (lf 1062934733606715404) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432077) (lf 9076689887159191650340) (lf 14027432077) (lf 14027432077)) (lf 16980484269)) (node (node (lf 96217938911371) (lf 117659421818926) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 891802896575283236) (lf 103916265447589) (lf 103916265447589)) (lf 65426915254295) (lf 69826975260759)) (node (node (lf 47830836371463) (lf 9297933719155262193694) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 1130534362313244752) (lf 2056381) (lf 2056381)) (lf 8389369933) (lf 3195157)) (node (node (lf 1315106070263595045) (lf 117661166649416) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 116561924391044) (lf 9076770936559321677832) (lf 116561924391044) (lf 116561924391044)) (lf 15638241445) (lf 3342681))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (node (lf 15369347237) (lf 116561923440716) (lf 15369347237) (lf 15369347237)) (node (lf 5839069255) (lf 9002650696090946486284) (lf 5839069255) (lf 5839069255)) (lf 1876133)) (node (node (lf 1006739467) (lf 6420241635954756255760) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 1130537656284774412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906480269) (lf 9002947946860493013028) (lf 15906480269) (lf 15906480269)) (lf 139104127393965)) (node (node (lf 783713206245908618) (lf 109963242962996) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915996881045) (lf 972867689868099620) (lf 103915996881045) (lf 103915996881045)) (lf 122610110881991) (lf 140204310421719)) (node (node (lf 10256777044239291965446) (lf 112160789856286) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466539) (lf 1044953871208480856) (lf 1466539) (lf 1466539)) (lf 15101304989) (lf 3326231))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 11745419399) (lf 1130485978969063432) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 7305649321597894688782) (lf 57730333745223) (lf 57730333745223)) (lf 16577847527)) (node (node (lf 42334217805837) (lf 86871887822876) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 1130522263255973902) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 9076689898154307928120) (lf 6510223377) (lf 6510223377)) (lf 1144045712696983726)) (node (node (lf 114908697059469) (lf 116561118134336) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 972868789379727398) (lf 65424633159703) (lf 65424633159703)) (lf 9076798002144061472918) (lf 2089211)) (node (node (lf 253979) (lf 7822338316140471222316) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 1130534364192292972) (lf 8389107757) (lf 8389107757)) (lf 778271) (lf 3260711))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 15637880997) (lf 1130533257969762312) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 7969930266636251168782) (lf 128106595147913) (lf 128106595147913)) (lf 15638241481)) (node (node (lf 112710479126669) (lf 98966650126366) (lf 112710479126669) (lf 112710479126669)) (node (lf 167130062766124) (lf 936833944576983060) (lf 167130062766124) (lf 167130062766124)) (node (lf 12470512451469814947858) (lf 9076770970644182138950) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577896691)) (node (node (lf 12013723795) (lf 117661971955796) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 1062950677531951160) (lf 135801968418967) (lf 135801968418967)) (lf 123159866687688) (lf 2072801)) (node (node (lf 1302559) (lf 9371846805035894243374) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 7969633025762309292040) (lf 4228243487) (lf 4228243487)) (lf 1843423) (lf 3309881))) (node (node (node (lf 7305658333200028598407) (lf 100065222246416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981860438154) (lf 1130494775330652172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 7969822184643240591382) (lf 1679437) (lf 1679437)) (lf 13429720636300764741676)) (node (node (lf 25840603750411) (lf 116559775957036) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579221) (lf 1130522263792844822) (lf 31339638579221) (lf 31339638579221)) (lf 16443449557) (lf 139104664461525)) (node (node (lf 117110136283269) (lf 7822338307344378200092) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 1130537660177088582) (lf 106115288719541) (lf 106115288719541)) (lf 2056403) (lf 3383707)) (node (node (lf 15100780689) (lf 112162400469046) (lf 15100780689) (lf 15100780689)) (node (lf 12953559225) (lf 8560181037701221892104) (lf 12953559225) (lf 12953559225)) (lf 133056612319460) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 139652204838996) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 7674674273965792755724) (lf 127008023060679) (lf 127008023060679)) (lf 7047274567)) (node (node (lf 13624254603) (lf 9371720687753653223440) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 698140415144149006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436399631) (lf 9076770951952484466724) (lf 5436399631) (lf 5436399631)) (lf 69826438324271)) (node (node (lf 9346855575561) (lf 138550545711156) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 1062939682415673380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311441649815) (lf 140204310323383)) (node (node (lf 100615985488007) (lf 7379481350381815316524) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 1071975468972752984) (lf 2056363) (lf 2056363)) (lf 16980353229) (lf 3522845))) (node (node (node (lf 1122437) (lf 3195253) (lf 1122437) (lf 1122437)) (node (lf 15503515783) (lf 1130494775062216712) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852041) (lf 8781388847497343172622) (lf 48933703852041) (lf 48933703852041)) (lf 16577781927)) (node (node (lf 81000834017453136196747268) (lf 100066027552796) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131404458746023) (lf 1130533258372415502) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396644407632368042000) (lf 9002947957855609290808) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1958121)) (node (node (lf 9731940489) (lf 139650862661696) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 1062940781927301158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 48934106603593) (lf 14020088513050675216444)) (node (node (lf 1269899) (lf 138550008840236) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 1130538762238869612) (lf 12685058221) (lf 12685058221)) (lf 15101321375) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 127555698213028) (lf 1130537656016338952) (lf 127555698213028) (lf 127555698213028)) (node (lf 15638143177) (lf 8781623034677966864398) (lf 15638143177) (lf 15638143177)) (lf 16040960235)) (node (node (lf 112711552835717) (lf 112160789856286) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 1062934734143586324) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8707836094666878156880) (lf 16309215443) (lf 16309215443)) (lf 16577880243)) (node (node (lf 29139004465171) (lf 1753174) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 1130537659237564472) (lf 135801968320663) (lf 135801968320663)) (lf 761883) (lf 3162371)) (node (node (lf 12819095703) (lf 7379517383576880857140) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 7305649318299359805448) (lf 12953575599) (lf 12953575599)) (lf 15101272273) (lf 3522875))) (node (node (node (lf 9740205138888510980100) (lf 116557896908816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234859) (lf 1130512367516958732) (lf 7315234859) (lf 7315234859)) (node (lf 14027432139) (lf 7674593222366639472676) (lf 14027432139) (lf 14027432139)) (lf 139104127639757)) (node (node (lf 3154370575) (lf 139649520484396) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864357) (lf 1071941933532561430) (lf 64325255864357) (lf 64325255864357)) (lf 14832803989) (lf 1135041812513980628)) (node (node (lf 954862087049461892) (lf 138548935098396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 972891876976427088) (lf 105565532897460) (lf 105565532897460)) (lf 9224371956932425629850) (lf 3260681)) (node (node (lf 123155906789520) (lf 138550679928886) (lf 123155906789520) (lf 123155906789520)) (node (lf 15369609417) (lf 7969930263337716285448) (lf 15369609417) (lf 15369609417)) (lf 7047258149) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (node (lf 117661167575174) (lf 7969930265536739541004) (lf 117661167575174) (lf 117661167575174)) (lf 7449927719)) (node (node (lf 7453250302387237781643) (lf 9371729694952907980816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468971) (lf 747682759824424974) (lf 7449468971) (lf 7449468971)) (node (lf 7449665551) (lf 7969885243834116915238) (lf 7449665551) (lf 7449665551)) (lf 13503584176538450182190)) (node (node (lf 44531361898505) (lf 112162400469046) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 1098968479434702884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804116164759) (lf 1144050111280365750)) (node (node (lf 819742003734659206) (lf 7379508371979579588652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 1062977065811017832) (lf 4362575925) (lf 4362575925)) (lf 6510338135) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 1130512367248523272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270279) (lf 7674674275065304383502) (lf 14564270279) (lf 14564270279)) (lf 1621353597059760200)) (node (node (lf 112709673787531) (lf 116558702215196) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 1107970730014720014) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432081) (lf 7969930297422576746566) (lf 14027432081) (lf 14027432081)) (lf 15906709713)) (node (node (lf 936828446616682632) (lf 1638472) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669491) (lf 1130537658029604902) (lf 135802102669491) (lf 135802102669491)) (lf 1549291054346977364) (lf 2089087)) (node (node (lf 10478164998020038606868) (lf 7896026214343152943150) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 1130538762775740532) (lf 16980091053) (lf 16980091053)) (lf 1843297) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 1130481581190922252) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 9076861015148939018260) (lf 128107668906121) (lf 128107668906121)) (lf 16040943787)) (node (node (lf 7527046280383705464964) (lf 138549069316126) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 738675561106538518) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 9076861052532334362712) (lf 1744981) (lf 1744981)) (lf 68727329415253)) (node (node (lf 10182981059645553156114) (lf 2064508) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076626847213796245654) (lf 972886381565771846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 3260675)) (node (node (lf 8191210140077751713934) (lf 7896107282434980642868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7674593206973476683784) (lf 12819226783) (lf 12819226783)) (lf 942181) (lf 3440961))) (node (node (node (lf 9731907719) (lf 138548129792016) (lf 9731907719) (lf 9731907719)) (node (lf 7315234829) (lf 1130522263121756172) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871693) (lf 8560181053094384680996) (lf 130305886871693) (lf 130305886871693)) (lf 15906676941)) (node (node (lf 87420906365063) (lf 109962840309806) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 747687708499165220) (lf 101716973740197) (lf 101716973740197)) (lf 48934106587207) (lf 9298262528114529304756)) (node (node (lf 30238650327059) (lf 7379472335485979164702) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 1062963871671484496) (lf 1548467) (lf 1548467)) (lf 6510321693) (lf 3244301)) (node (node (lf 123158188490896) (lf 123158187999296) (lf 123158188490896) (lf 123158188490896)) (node (lf 15369674957) (lf 8560262102494514708488) (lf 15369674957) (lf 15369674957)) (lf 15906709733) (lf 3391829)))) (node (node (node (node (lf 1409359877) (lf 3260777) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368627269638) (lf 698136016694919176) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1646665) (lf 6051198666989325418510) (lf 1646665) (lf 1646665)) (lf 16040927463)) (node (node (lf 24740957921293) (lf 9371810759746200797200) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 1130512367651176462) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 7674737348549831868472) (lf 1712209) (lf 1712209)) (lf 16040911023)) (node (node (lf 5435957261) (lf 138550679928886) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 891803996086911014) (lf 31339772698647) (lf 31339772698647)) (lf 9076798002144061571270) (lf 9372058511608756486326)) (node (node (lf 963870386419851398) (lf 7527172396562072010796) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 1099005862830047336) (lf 4094074925) (lf 4094074925)) (lf 778327) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 12416508041) (lf 1130522262853320712) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035271) (lf 7969885230639977381902) (lf 128107132035271) (lf 128107132035271)) (lf 197919140266056)) (node (node (lf 86321394720901) (lf 138548935098396) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461229) (lf 1130493676355878932) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 9076734941847163109446) (lf 1728595) (lf 1728595)) (lf 1990771)) (node (node (lf 3422740499) (lf 117661435084876) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 1130517868027969592) (lf 135802102669479) (lf 135802102669479)) (lf 119311441764553) (lf 9408965512754617893054)) (node (node (lf 12684861581) (lf 9371810776238875213870) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 7969624018563054534664) (lf 4362592287) (lf 4362592287)) (lf 1585320401457348688) (lf 3506487))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 1130485979237498892) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 7969732112650693017622) (lf 15772262603) (lf 15772262603)) (lf 68726792478797)) (node (node (lf 1171471) (lf 100067101294636) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 1130504671606538262) (lf 16308953267) (lf 16308953267)) (lf 14564368595) (lf 13724904574675183108148)) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 1062958374113345606) (lf 35737953558581) (lf 35737953558581)) (lf 1827019) (lf 3416479)) (node (node (lf 12953313425) (lf 123157382692916) (lf 12953313425) (lf 12953313425)) (node (lf 1581121) (lf 8560117987306438590472) (lf 1581121) (lf 1581121)) (lf 1990885) (lf 3162439))) (node (node (node (lf 13490004101) (lf 6346391609265000529936) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125901) (lf 1130533258238197772) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 7969930278730879074340) (lf 121510062301325) (lf 121510062301325)) (lf 15906480301)) (node (node (lf 96217938911367) (lf 1425454) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859493557) (lf 1130512369127571492) (lf 134702859493557) (lf 134702859493557)) (lf 65426781003799) (lf 69826975162423)) (node (node (lf 47832447049751) (lf 7084333437505344225310) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 1098992668690514000) (lf 1564851) (lf 1564851)) (lf 6241755165) (lf 3277077)) (node (node (lf 1315106069726666756) (lf 9298122893429356281928) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125358017413252) (lf 9076861008551869251592) (lf 125358017413252) (lf 125358017413252)) (lf 1941733) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p29554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e043b888050f6a1f1c3fe862500d238d461483e118ba0d3c11b82931c9e0494164827718150f86614861919122c0427d840d0a7214ec30a85990ae232141588dd506320d940c383e10ece072a71acc73008a31fc03987730fa21f9430c8c890ffa01a406f8e4d18ba38d47278137069e18942fd803508020ffc26b8589016e14e400c84f5028205246a584f28c33186427c840c9c9f38d44514e4d81be31cc0228c7f00e61dcc3e887fd00d213ec29c84d70bf6393409b80351c6a1002726c64b10d5392e31a824e9c9304ec0c04e1b9c361eaa6c7c31f05e2363c6fe4e47801a180c27384009c8b13a40b54e438ba2151a720c8050f5138fe2f5863c9c7b189c38f850b8bca1a9a282c50b0a0a15ba71dcd991031000e0308c6f00c631cc30e805b1852000c00082990ef6087c0e387ab0fa21f9420684f509f2066c71cc341191138de14d821e9c6b192c22c4e2d822a30a40e68e2c9c6707340cd4e3185e20562717c73d0e3138b608681151b8230a2293c43b1b351496292855d0a4d38ae0328d329c5313242914e278d8e180c2f34e258c06139c6ce4e238082061400280709c4300c470fc1bb1b9138761938dfc9c371f4441186389c33008400e8c0a9c2f10340c187030fc1385627d89349c271864280840c9c2337dc02288211c1f01c4706c8050ee10d66316805908350d5e1ab837f06b1382e01481231bb1382602380870015381e19082211c0b36a431f477b8532087c07887a5106e1dea701c50f08353806008800d032d37fe10f8db300e137f6308804d044137ee09d831f044237e60c287a70e0720a43c2431780be1062189c20902ce067e18b83770625066e0cf8015033518de30685ed0d8218dc40c883f10661c0a37cc14102d11bce37c85df0de537de307863c9beb1e84072821e9be7181c10a4df1869e0d041274def89c615ba6f6c08b01a537ae36386f09bd31b1c30186f09bcf0f4c1eb82369bcb181c10a815b02ca006405d84029bc70f441a84de1828206626efc7d1104509e6012827903fd37760a0816e9bb705941884dd98116035a6ebc1410116006238ec7270e4a1d3238cc7190bc61c726eac62f046d374e1e78d289ba3041412e808b051d373e2c1858508051f3e1b987dd0f9d20f642a87bd907a1ef26e6c6270e7a1c5a6e5c7170e2a0d3c2904dc9811603526e3c1af035203526e2c4cb0da5370e420882e9b83022c0814dbf84ba00626dec321044136ee028840c9b730b5c1c94db7807205aa6dac62b0bcd36ce08487689b6301bc3ccc79910821daa6d7c81d0f6720dc3d94dad8c7636ae10f8da9821220626d3c83f0f5d36963ef883f0ed135be00a8d6e9b4710c42118a369b43096c1594d9f969e0bb45694d9d88a2366e0178400908b179c39486cd0add1d7e422875f101216f26ccc83f0fbd365e02a80828d931ca43644d958eee1e6a364c6c90add364e17685ef1b23009c1004d8f86c61e8441f87c088d705040b540dd88ba15cc23540d981b2003c06e4d8d834e0f1c07781ca8dcf1b9c37085e69b170e9c33287309b13202c40687d882e706942de84db036d05b60b6801102e5361e01c83fc9b0b005c00a85b302051d5600587550ea5360e32a84649a4f018c6934d818b7e1cec6bfc84f100d349e28e8d269afb0f6439f4d7b8bf60fea6bcc60b0c7d35de2f781fe89db13ac2a144e189c213b42b74d7581220a9c0804d73839a35c60cc8d6f802e040a6b6c2df072535ae2c484889ad30b5c1a94d67807205ba6b2c50f08391fee00b81988eb31d643fd85389a7b06a469e4d638282067239fc7270e7d358601d80189abf13242b745c98b9211e425e4d5d8872351a6adc25b050d35665598ab10add355e6a7881a9aab181c01d83fe9aa718a420e4d51839a065c00b81009a9f21043cc4d4d839a041a6a5c6c70e353526287843d082d351e31184189a8b143c21e841a9a8700dc185816e905b07344164097835e025a6a0c8290ff534fe04981029a7b15bc1be81c49a7718a431882b49a5b081400c47919a5a1e4269cc68b057134de15383928ecf1d9c3c8482d8206005c0cb47ed905a1fb269ac727046e18ac317873e9a6718c420c4d31828e065a697c141032d34b642888069a57058c0ae80189a53096c15c4d278c5a1072692c6310839348e31882369a43096c33e828c8eef20dc3bb47eb90a21faa3bfc8290efd209e41b88269a3f1b1c3774d1d8f1620223b0c7610fd91d9e3b388070b7d346e67588089a330eb46844849835606bc08147b98f7220f44244d1784b60ad268ac25b0d0a344e10382889a23176c38b47638ec6212a687c0990cba3422686c6270e2d342e1ad83870579342612d828c9a0f11842b74d058e4a0edc343873490231c844084d0399e60f8a680c7d50f17211c3c54cff84060ebc143447188e215ba67ec14d0daa13ca67dc063083133e616b8cf784b60ebc1c94cf5834a16040db4cf399d61f52678c0ef110920462c0872e8fb7180c2004109907e1e82083c107002604223b2c7650fb51d463a888110bb120b6416885699df050400c4ced899213ca675c847108933a63e98ce790a21e42672c8590f2b20343ca484f90a2213a671c3af05111e3642788510fa51d8e3b1878c99c316642df45c3834a15dc1cd81b68b83069c2ce83bf0391152e2e1854b0b81337e32d838d0add) (q (ReplayFast.packedGroup 6 0xf472b806100ba088c62e453798e6000c64087530a6e31fc214824b17a137e641f87788a6f320412585368ef7011409d8df88a6f2f4429b8e2d17a214dc6408003083e17ec1208c6f0c3a39640228e6d002200d46058e31185204dc14c8e51010e3a743d1877b07be21040e381f50eea06640f6853d036235ec23380aa9c63003c63781cd1c020c6472e87a1107e1ebc718810a9cdb18740228b0516060ffc200858909be171423a84731816320c13b8e6d18520a647288ebd9b4e0b22736c1cd1cda1e8441f87af01263aee0858eb985260b222e2c5050b8a15ba736c61d1cba087c18c8293032e394e00b810a8a6f32041208c6f1d56314c0228b051606317409d8df9191239b429b4df9864e14046fc8e5c8a6f0114640824118de187472c8e5300d5002626b8051063e13ec1f087a30f561e843d388410fa220fc41487750ffa1f043c28185030e001400481c70a6e0d942db83df03ea07c4086812f036202ac60547538ea631ca2a2c4e70a893aae2fd8eaa9d67098415948318f561b7c3e888309d0b07340cc47538ea6395c5e88c6f0c3a0144001841f1d0a30a414c821f0f4220fc3d78eb29d6f04a40414eb39d6e04447594eb78006107c64086b50592320c13b8eb39cd6302a742c003083e1d4c72b8bd102523ab272bc06904991d4e3a98e8518fd1d4e0018c8108521d4a704c6af05711d4e1218bd0844730a46408c710006107c72c811500d617ec3b588410ea61df411184011cae00d46298c0b02763822755c4e91cad3a16001841f1d0a3a8e2e885488f9321443e483729d0b31c427484e718a6397e0cf8c871c9b0bc4486476f8f0a20a43b74e3185261ad474f82c88447135c27484e718a6321c09d8e3080073204111800300be30a402c8bd100ca31bc01e811500e61dc440287a91cbe3942001c2231902393412580029c2f17a42748d9c800732041118e1700b630a46398e8518de18745e88e4d007a3a8c63f805b185200f408a80031bfd3a8e7558c729c2f3a1462e8c7318de18745e88e4d007a003400a8ea318fe13ec20687df107e1da40388073000a007c70c810d1c2e314c0e381bb1d2a05a2751c03d18e62f447428c6f18ba3acc7514eb58d8e1c52759cb0516063a1c6448e6d823639b46054ea397a2396401e806d0ee61dc43e888050fca1ea401e8c5d18e63a14637861d081a019c72e817f0c9621ac07b88cc9d0b0904726cc731c9a015c637861d18e2015462e803d1d4631fc27d8e849d47015c029805508ae31bc6388c5d063e30a448a82991d4623da726ce4d04993ac61f689369d5f0fb406a4e4d98e6017461484971c993aae72c861d1bff0a646ff43e1863e3972111cc8107c22f4475582229c8300ac041422387c22f446408e41049631cc6388eaf18ba04341218c6f044635c6325808284471874028810d001e00440148c0b022230a40e68101032e35c4149831904461f8a757c04f021a090c637861d063e39743d587d10fca103427d8c7f08ae3ab601780829c830f845e88c811c823aae311844708313aa60cf82f110c93a0e0288e829d0b0c7c7424ea5875a0a1a483cc5318e2321c0cf82f1120d390664083e117a2092c7204e3989ea13e471c819c9d3f09dc6414e9989d21512720cc731d323a7c7528c5c844739041114ea78aca157c28f4ea5848631bc2298c0b10d63a940948c289d4b18740288299010e087c3bd87a30f56071c42087d10ea61f9420684f51bc2066462981390046002a74fce9f18e53a16742840c9d47378c1e8838705653a8613b82c89d3f013c638824318de187418f82210f561f443f2840d09ea13ec63f84571c853a7610f82cb1b4f369c3d04e9988a63a6274dc37905653a66097886a9cd700a409780828f0320fc3c043e1990239ac1f04e97863e088273dc0351cf53a561b681ec9d07186474180749ce304347384e2d823638b46054e938c9a199a748c1bb01a93a3e27a87189d1b04ec0c24e8b838e3702701c1bb03d9110e31184431c053a260e681029ae3103427a8d709d0f0c9c7098e859cba3a0e72087e29d0301140384e7f839a370273ec5f7006a10e473dc48707fd39e608d8c0b003e314c2438e1e9cef121423a856e9ceb144c2b74e739b0a15ba738c08b020939be10f8293020939b62fd844f006a0ffc200848508ea137c2b785090b8b17142a34e1f8062043408a8e1f185139ae0868b051606045408d8c2918161924325808b006a0ffc2008019090a11d4266856f03aa040a734cda500e5399e022861886970d141a583929ccb1f4441d4dbd9082204c2ec4833907e20ca182c4f1060a1bd203ac61b1b7901ce039800100e9398e18c819c87c3320435a83e09cc31b1c39986ee87c332046ae83e09cbf185c7264e4f84c60e4a1f0cc8118e60f846408e4f008a320472c806f0ee61f443f2840d09ea174422785469caf00e472b4e5d8c3a088272dc73d1909396600d801f18a613a42fd8e57889e100271ac31f1c6939560e68c289c6b088471a87a09ca71dc440287a9043e0a6c7264e518532087a727c6151c9b1abc6424e35907e1da40394b018fc6390410f43e198e6320c1f08c6f0c3a31fc02280730ee61dc43e888050fca1ea430c840d0442087c64484f506320a4c14d8c850f8f1cf471e43e1848231cc0228c7f18e201cc3b987d10fca18646448769107e) (ReplayFast.packedGroup 6 0x109c3078e65100a1f8c20684f50e32396c6d5cd79053636aa734c7e3100a3996410863e8f0f1b0428083270f0d314e001800518fe31cc6298e25190e17b420f8c0b18de183c73280051cbf00bc0298e5f0105399661482991c36087a72fc12900093956007810497a3189c5e84e1f853636b2629cc7f000a114449b4c0b905e241e11f8004905f31cc72a8c7f0006392c00184270c1e20bc62e84fb081a1f8c40288211c3d20be72b8c890c5e000c213860f030e0d3c70f881b1032210441f882f0fbe103427a819b120e302c6424907800631c46298e59190e067c2f682f109b6242436f869b0d7e179c1f989069cb31b1c71386a30e3d395e00184270c321f8c40288210006183c70f4787830a1c1473287869cab314c63880051c4a397a6b9c055025235ca3fbce25190d137626e8809108e1fda6f7c4ef1bdd38c601c80030c7a38fc2f485ed1906321c36384f11c4e100c33786ee9c5b184474b4c0b892e39525e8c73d0e291f06087806e830f01841a78dd4800b2f44002818709ea302c63980030c6a09443e08c5d0a3a000c644860d181631cc03284331c621f443b98e2d00e538c600188230c7d1f060018433008238c403988a30f82314a718c00308661dcc3e888231c3e17543204e1f8c7e000a3b7c04111461dbc7464c0b800610cc3078045181538560dd81689bbf17b46fb4187830e000c31a881304a1228e00f8070830f000c5e880050a5618d463984591bbe094402280030c1e10cc70a8c53003e01c40c387730c321f4464488231145385600184331c2a3174030833d1ac537ee27d840c9bbf000c31a82549b7b18a420d4d818c2239426b2c08f0add33ee02f841c800b001463f4c81823601ba182c6c70c060c12605c1870819228e317833f1a9618ec2f68c86838719442b74005800618d4128800518ba01840e187798c6235920e1c0030c6a09540028c5d04a201845e88b05160631cc307842b008a228c3bc84f50a7e10343ef883f0ed23204629814100721f04235801900de38640e1808f0a091de64518045067a01845828b03033a066c00b80110282051c0e38c5319021da40e781cd107e30a43bc8115092e3214315823705260aa40788393010e0f9c605836f037e33dc06980db03c20fb42a148a3808a000c215860f067a228c27a840d0fbe20fc3b48c810012314a640c045000610ac19e8061160a2c0c00f806f021a045408d8c29181607346a88d311aea0ab41c981bf07ce07b2451c547033607840e68c29022a228a409c0651a491f0601c8b051606043408a811b1852302c02e808b1c3e00642428475028a39ca004c4e91d4500160028437000a107c5e88041000618d412a825118e6183c0c38e13081a322427a862f067e1c6c6a587190bbe1b3464385ed0f82000c3078187081a13d45828b0309d200e42a184030b5a373c2b784751c321e12002cbd1000618d412a8251000a0c644098008906b377c3b948138082000c307842b030e384c2068c8909ea18bc6a58c870bda3a643e0cc53003e1e1603887718ee61f44411863a830f000c215860f0fc61f7c402883f10421da403880731cf238fc6414005800a00267158c72800b0104001842b122a0cfc1b582251912248c47b8e13058639a2001cc810012188c001841f000a1d4c5e84005990200243118003083e00140c345379b6601aa002c0050f82010c64080090c46000c20f8b0516060c9c64485fb0a6e003402f840107fe30a42c4811505321dc420a85198a3239d23b8c47508e6302c70c8c8300d609dc3b882c9100a1ed2221c0630885001664080090c46000c20f8813191220d463f8005030f33ec62e40058f82010c30d82210f4e20a43c287a1107e1da400484fd030e06140e3800500d6043408a811b1852302c02f8dc0906b1f0402188131912186c11087a1107e1da464080091cb214dc02f8c291057045403548138006107c64080090c461f04021882518ba14dc02f8c290532086c3d087a7107e20a43b4878510252096031851d0835204e00187c1008632040048623083e14dc02f8c29022a01ac002818509ea10523e0cc810012188c001841f0a1231ba3d7c04d1bf51df62c484f28ea7016420c45c5883e106229bc0090006107c6a38c808a13019420c43618b363602111c5331291055e309864d0e0a36f441a400984462f44004824b190100261118bd118e200240ab8c7e801314dc02b8c6f00aa31740068c730006107c64085fb07fe1004233800882af14dc01e8c7304462f4402a8c5d00ae31bc638831f07c21e9c41487850f4220fc3e087a310821df464080770bf638946ce8eab190e135c629813b05e206040ab8361038e06c426fc3df03d9088e29b8c73000632042148c7f1d56314c11186250c3e18846378c8519121dec62e805b092e30a2111cc73000610a463f8537001a32042fd841f0802137c1ff85891d56314c01e8b051606088c1208c6f0c3a1424644877b18ba016c6148299022a39443d0883f0f5e0b242e2847508e63a7c60545098a6e00f40018c73085231fc640841f0bf6088c1208c6f0c3a003420084df07fe16247238509190d1a5e42088248a13119c2fd8b050d5e1ad46428c83053619342f8821f0f461eac42087d1104a204c41586670bb21a5c13b86bf0e6e302c38a85e708ea142466f4223800631cc2148c7f0a6e))) (q (q (ReplayFast.packedGroup 6 0x9fc3298c5a9ccb16f43db880890e313e44384e6185ae0c3272fc8410006020408c88749cbb098c2f34e5b89e2100a72cc7c700ae349272bc65718b7023413346418c82316a71cc5b703e131de1ea839298db129c29d4c238bfe100a40ac04d1c591f1e420864b1082000c3e38c2d091e10ec63b47fd89f621c23e3c8410006107c21d8c6d1846309c30887fd0c7e205440c81091b3231c410f82930f8e30be2288c2a8f8f0c6461786190f8e30ca636ccf9091e31b2718c1790ea9387e1918e1789fa246a708c64f1c4d210642089369c0f057c0a54e058bda18f2691c4e9080133e63088e051a9131ee01788478bf60ffa420ce43000621046918c2b1b5610846134841800621046e2824b108d21060018841108e1abc63d484180b2210467c4c8f9c7618fa630c501191d317e62f84f918c137d616c814a98fb188475a464189f613f463e463f8c82175431f4ddf8276008c043875498f712442478c7a9b9713c43ed4dc580b2105a6d5c059108136362da81d69b17118404b4d8195fa2bfc2b74d0b87a2342a6bac38706b5354604784751b0535260248d809a8b184410f4d23985610b46164bd18d8e2f42136c26d05ce0dca682c5ff07fd33e6127841b108d337e059801899170a645804c89891e12346174847908e31d42118c8a990b1e8410f4c7f8632066a428c77f0015211e216842118ed106e318841a9083188c20d483f81ce1d520b9c57702e520e63178dca906f189c72c482d8c22381a414c42b1c21205e3088e1e902b18446d5480d80b63542405c05b105920163958cde86cb01841b24801884e377a3ffc03f1b011fd60218e508fe7014474343e180a20f823eec7211b15037625080dc836f06940db41cb834e072a0dcc1a5037107260d381c88e731c8c39c472f8e421cba398c7210e611cee391873a8f1f1f743c747e9901a202a3e8c80d0fd109663e882588ebb1f443ae47738fa21dca3abc8050ead1d6e402875a8fc720143f147b7908e1eda1b9c84706e51f9e42387e68aa321442a847bb90a21eea3f8c82910711fbe41b87ee8f5b21043d642d590820b523bac8410ee91d3e41f874e8bb3205c2ec47cb902a17622a8c7ff0aa11ede4008550898f1fd426347ad8fe2131a3abc7f3098d0dce3e5837285ab1edc16a42598f5a0962005c75700151d3e3a7800a8eb71d6c005475d8eba002a639c629082931c60288e5c98df10a47334c5d8e52371213cc5f304f130a62d38d8c960b018c6a44b0380c63512483c05d1ae9052e0d6814a8da71ca436941c58352071232dc72b0cb5075e0d581d68e6b1c9439a481187522042412c62d104920ee0328d229007163c68247fd80960144611429188fa0ffa004c38707020d4a001c00318e600240288c6f009630a4002829100aa1ff44018081105a208e0c98225020d200e002800318e600240258e5f18511ff6002800318e600240258c291ae60a423fbc4c90a3d1f360948d4c800733e4002829100aa105c20c85150a36176c314800519f2000c31a8b03160a00bc29383ff0b1215bc1acc4730d790a46002835900ae3174148804f18e618c420c800518ba0a44027843b18e50a463e6800506b2015c00487fd0c621712145c28b06f20a423e6c90706b11eae21d841886b33174637804d0012001421d83588baf15441b987cd10050d66002804d001201641ac8327191218b420c4359809a00243fb8c7f06b2001402c80030c2237f43d587d1104620ec20c80030c5a322438285d70c711fde0028003009a00246438c890c220c9c6fe87ab0fa2208c3fb863900050d661ac80048ffb321463f8c5d001200140018c711bea31bc308831f1bfa1eac3e887fd104618f42f4843b0a4e135c29c835989ea13f41ac8c889beb0024318800500b210640048cf988760012642c0050012000c3fb8c87191218346fa8c8519f2387c6374df5888a016469bc629083133e622280591a65321e222850d06b10d361a681cf032d320e2ff8e7a98170f4467c47cd901a1f321b2c14106c920be0e681008fef001400185ed0fed1e863e887aa8013000c639800918fe109c417860f181639943d08003084e00143078055028238e472d47a18006109c49b860f000a31c4741807b0102322443a8c83103220fc3d08df51c5a08846148c5d063220b2641c003084e183c6fb8ddf1c7e17a46438c8309e23982605c009000631cc63f842718de20bc3078c0b18ba13ec206894f0fc61494402862f104238c2605c00918e631fc637882f0282302c3f188051042000c213860f0c7d302e00280570006109c307840d0c3213d46448365869e0672004c82f18e60d9420f80088fbf05042358019018e16443e2c46109110d96605836518de24dc001860f000a18f403d8081103221d441f8df50f4230a410f829305820b0c08288eb125602440458ea486cb00141b2823f18e10d9670b8c5d000a015c49b8c0b0006183c5828b030c7a020440c881f10ea20fc41487df0f8a10347098c8906ca18bc27a8dd5123a1c6438d817f07b21b3c46a85b50e8a1d0c0eb81f7037a34da70bc0051816000c0a08057126e183c31e80811032207c43a883f10521f7c3e2840d09ea06741b2c319044a0d94629c2c311fd302e70b8004905f000c6398c53084e302c637882f0c1e395c732cc5d09f6396e734840c9caf395c64483410006) (ReplayFast.packedGroup 6 0x1946ae443f887e336a745c6170fe938b61778e2c9d0f04c45ff8cdb003a10fe24884971d0e10fc66a4e8782622ffc08a803f19b6125c6658d4700ca01ac64e87690c2e39be08487f49cdb38340354e6980c6351a610c623184138b62fa82009a9b04246cc821f10e20a4c6a68c6a9b23117c32d4c6185ae0d5221fc43f1995316e02d8c248eff1dfc0ac4457806a115a417c05b105d309e0378db3043d308621f831690cf10e41ff445782622ffc20f84251cdd04c64338c210262332c02c84451cd504c622b8cb50262183c613413188ae32d40988c2784963362098cc210052219c22b8cb518c2309c009805700a632746288d490f4604246a788191866335422a8131048a324423e83fd01ae13a41348c57004e35da613cc21005238b473480829843115c65a8867183a30846358245049608fc6488cd9193a09cc0128611009a35dc3cb81091ca231440298c5b083e11140408c271995316e22b8cb5047e32746108c6b009a092c66c8611048a324460e802504e635dc3cb81091ca23144029821f0536336c1498d4f1036318469b8ccb186633540958e55010530ce211863a9843307422b8cb510ce0914125823f1922336464e85ef04e6184473d87970f36353c08487b3103635246288c2119aa047c31d82c9083e108c14d8ccb19b6143c6394c2190ce11540958c21160a332a580c1230105115e4338b01193a316c66c84571b2218746194d919cda364273dc02504e607fa736c8671cf632442fa8e6c9cf7316c1248cd89b23316c66c8b01193a39ec6358c5f0f46353c6c84e7b98b633645808c9d10ce110c66580511cf6314472887a31a9e316c66c8d9190ce38947558cdd18ae09241788d91192139ee62d8cd910ce110c6658457160232740948c2180a20154041800f003600b40148c91183a09cc0ff8c210f2d317e0268e9698b72c0464e88670c22316c6658059088a318431c88190212317c0268c6b1cf3143c6e24c6190ce17b47364c5f8c22087c14d8c5e98b72c0464e861110ce0144712845119ba17b462d842319aa04d470d8c6098b7219c7128cdd0bda11445808c9d00a2184431e88190212316c6304b0190ce114411d8c911602219c1778e6d9c4a3372580c24319b208ec64885ef00ae39b45808c569cdb08ec648824319b217bc02b8d931a9e206c73c86390c1e39b273cc6090c712c065808d3319952c0602b8c91048633647168e411cf2108c5804e799bee206c6a78201004a3074734c1230262314472fc48f19a938b622888669b5f0b246d7863e9ae3154c2914c2b875e3422433cc2b1922219c66b824919b235c42168b009ae3219c6158c910492336411d8c9d0c7e20640848c5b9a9204a46284c2b90ce2c044338cd7093e04bc0408c1d04e607e41458cd518b6238a580c13519a9219e0178cd710ce2c046658e2d185635c466c4e3b80a2187471b4d7180aa35c2615cc9100aa183c21385ef005e30ac65a863d1036353c6c98c570282020c226801919aa38ec17282ef02de13c466e4e3b83fa09cc60e808b1cd130ae2f784270c1e0154041823f193a01442268cd5091e30ac31d4e2d9602332c4338cd704923364716823b193938b6016842700aa020c028860f00aa113466a848f0c7e30ae62888191b3230ac27a840c960300bc433843b1b2d219e5808ccb00b2219c60e80290876020a645c47d19a92c066358e2d18a2011c4338c1d19ae13ec72f8b01193a090c66c823b0c1e109c648840d0bde38ea580c4fb008e00a414c861d160233646458e591cdf33542fd8290960318742138b010819397e72f8e69891e3142716c867183a31ac66b8e2d192239e420f8e69193a090c66c85ef0876332c02784fb0c1e103471dce3b1bed39a620f8e69009a022c02984fb0c3a10343f287a11cdd39e64338c1d00a639d601480829cdb10646654e5989f610842064e2d8116014c122823b049232d464e8cd9009a38b418f87a70e06358409c8e8b0301219e72c8c5110ce39b2739c02d010539b60298eac9cd310ec665486790ce047c72fc44d19a9219e20f8c6b1cbe32744338cb5048a092c6488cd91ccf009413985ef0c2235dc731cd4f103618ea433c35d063e0d5c4334e5f813208ec72f4e599cb204446358cd70876332c29287fc9cb3044472c4e5f99220a2c13988609cb3335c72c8c6b1b8a1ff46654e598a4a37ee02c8eac99130e041464c6d8eb21f82630cead1c5a01546354c5f9a6e336a62dc42d08423364619cccb00b2351a3cec05301051dfe3bf879c985f005c0b74c2d8086228a615c109184a31c400b8e62984f187402881091b323094638840d010a05ec3a74c258c3a0144610c1091cdd307e33f86bc98030ac431582369213317c27d8c6090830f4c1aa47c789a61b3c0a546538f8e015c72f86531a4a309a41bc2e502d9194e3298e5f0f8e015c420841f0006090c11f807f185a183c31f8819103e36646a08c2f185621c46108837191121c60278dfa906f30ac08f8c01021a107c41b8c3309f231b241bcc25152a2a4c1b2834f030e307c0ce8837055e0aa400b81471862067c1c984db05e206fc75789088ca7397c72c8c270ca621c44204c2f88a22102438cc2101021ff461746539cbe39643e38841047e02046178c270ca6316c4388c3298b730941b2834f030e307c41b8ea91861194e644800284ff)) (q (ReplayFast.packedGroup 6 0x7e466c80ab0306022c12882b1020a04345814e9983f202ac0c1813100be3b4c60e808b04a20ac474c4ed399b2060c31480ab00be17140988bff004207e408d8e9104aa09443cf8c011c1a0cf4037804118d53b3e3cf8e0d0a053b160458e99824a0412737c5ef0c75361e02f8d369a9b07340d04c8b82622ffc215861d00860c041818c5719ba007c2f6807118a338344108c32906f04c45ff8e0d0fc601c4438801d19ae3074237c60708923a8a055cecf1a9a32740988bff18a200fc0558c1d08de335c75584e919b220dc64880211cbe39bc037841f0862322c6c34e6f826204545ff4e5f8ed2372e08487fe906f3b3c01c846f19ae13a40558c1d18a2181c73f8d2308fa397c665446f815630747678c5102622ffc41b8cd908ae335408b8e9908dd20de0988bff18a210cc08a846f88de3b023b8ccdd061613c410a840309df03440b6446f9a9a32740988bff18a21da40848ecb0ffe3362055cecf0072353464e8c5102622ffc2378cd90c2213bc6e58cdd0bda02ac66b843303631dc421f40ab88de3364767803909de372c66e85ed1a9a3274308813117fe3144087808709d210041fe860708ce324405587a30fe902ae0988bff003a1dd46a780ab040206c441b44ef883e353464e813117fe31442378cd90c22138e21f8e6f0ed111be628846f08963b1466a446f9d9e17ec0c18099007210041ff84ef1da617ec767803907fe138c6658c5108de397a271c5fb1d9e3aac0c1861f007210e420084e31daa157c6a3841500c6148a76acecf0bf600e421c840109de219c0c180991da71ac4244483f8ed21e04084876b063e04ec10d883f1c913b4617681fa9d9f315c7658ecf19b1139630384e49d9f353464e813117fe007c628803f022a14dc6a44ecd87be0dba765c6af03053b0e2fa82f31d853b2636582e29d8b10e42478cca8a13060c31581310a122ffa761c2011cdb39b43cf4d23886e348a6a6c13117fe314408a8d4d1d8a332c2158ec29d8f146c20e4ec5830618ac03285c51d87336c760c13100e62ffa748c5ef1cf539fe303803b0805360e0478d829a9b060c3578cd89a4b01cc66dce0d160b208431f4b038c1e10ac01087c18bde11e23c2c65704cd142620f842b0a12332a2e4c5e50bba1bd2283c5ef0c16398c73d443f803a00fc3e042a5808638da0c1c1831c1a20841528cdb087e35e466c4183854a060c60e813117fe140e08d807289cb00ec20044798ee201ba152c43f19b2141c63582a5192217bc27242a582622ffc2838c6b0082060c60e841f087e33642188cd50856332c2198cd70b9200745d78bad1aaa11bc23c850300d6105c3b481090549141e21f8cd902622ffc2188cd50856332c2198b0519ad13960c18c1d083e10fc66c813117fe10c466a842b199610cc66b85c9003a0104035813117fe10fc66c843319ae10ac665843119aa107c0c18c1d003a2ebc5d6876b0ed2353c0848201054a141c272850308de10642ed85e107fe003c23244e588f213941fd8d870c06315c1798cdc854b10fc66c8cdb00ca017c152450782622ffc21f8cd90856332c20f8416854b32741528c508a07141c281856e8b9304c45ff8baf175a04340878c5100be173c20b85c9097a141c281846f0add060e21f8cd902622ffc0c1841f086210ac2198cd51996335c01a847d1d5e35541fe85e90bb6180c64884d709d22c0c66e802118ae31ac179813b0eff1dfc100418399b610fc66c860b02622ffc0c18c910bde1e1401e8041007e31ac628808b0c762084706807302423a7c66a4785887e33640c18c910bde3b0466d860b02621e145ff4615824a39fa0c1cec102622ffc0c18c51007e01c40c18c510c2a332c66d843f19b2182c70688210c7617a4757849119a9060e0198ec10c2a332c21f8cd902622ffc045805f003204e40928dc1038e3494038876902121e046a684f50316060c6354d2582622ffc020804318d632740c58d249a9b017c082841d052618c46a6447f8066017c0458019028a2ebc5d6810d1d7e33546e0808b1d22075423f8470854b0a946a24ec18c2a332c21f813117fe008464886071d5e1af275fc13102422ffa757c4351d453aa64108e0d00e53a2618081688c2b336c30a8497091a31440938cd48c2b00d430a4d4d9a8a327230accdb0c2a125c6284615811604c45ff804519b610fc66c860b1d52335423e86151d22335c62b88a30ed236646a68871193a31ac02e8e889d53123466d46158892173c23e84bc887f04c45ff843f0242046c66a8c1d08af17ec2258ea2887f336c0988bff087e332c022861508ae10a460e8cd7003a3aac62b8ea90ed61da46a781091c6e327411e8c9104e607ec176824119693aa60988bff183a0074035461599b610fc665861502622ffc02285fb1d52327414d848d043e33543d4844b1c1a3a8c037801d18393aa666d843f199604c45ff8045047a3aa42468cd49d5317ec2258ea3183a04c45ff8c91004201bc3b58d4f04e639ec0fd85f50482337465a82ed18ae3a9601c8dca9d4700d41484e9f825a3a2274cc13117fe10bc7558cd6887f10fc02f8d5c9c6f185c71b443f887e314274bc1851d1713d420e4e878ed201aa21fc13117fe045466d8e87183a10fc00d8021003e324462b85fd1d56335c745876900e6107c217829119a93a2e0988bff02123a2c24b8c9d1996) (ReplayFast.packedGroup 6 0x189457e8b0b008a17ac21584788977042c54941f38be6184c79a8f1d1e5a3cc43268f1b035e06ac13c879b104e1ecc3338f3308d207cc51c86bf143d07ce3098f1d1e5a3cc43268f1b0be609e43cd88270cce11a43d98f3302360b340d781ab03e6042c55041f387be06a40d584bb0ba607ca25dc1a9035612ec0f846bf825a0402309cf3506f60e341468f1d1e5a3cc478d855b0ac615b42b488050036298450d85f303fe1e5c0848613054a2992309c64d14c217cc00d81ff1a9e206c3cb87811d1a29e43128241046e29a4530837b071200e42fd8a59061a179c17686bf131a1d44309869315121c244cd4e8d8c1618ec20f842b086629b453a80390ef2106c41d8a5914ba13d418c80411d193cd60178f1c9e670a7408882c89e632c4c540801b04f21e7c706802f149215b42b1855b0ad206bc0d584ef1e5f042c6ac4f2d835a06bc6b04f2b8536185c0218da78592369c10f4f1b9e563c6c53e4f2b84e609dc5874f299e520a7414c8b329e5315b42b1855b0ad22a5c793c29b1ab1309e0d781ab021521260d781ab02162124149810d184d3c961df83e29e4704b44244f21887610e41284f1f8d6229c278ec1ad035e006278dc27514c13c6608688489e2f20847068f15835e06ac03984ef021a040c52a4c6d89f231b430c4f13814e06e2788c66b0cee179a787c5751a061cc2786c2290c650ca61dd832907c61f5e3de87d69e171cac32a856e9e13062c0c880188f6f166c39181a50aee1eda783c5250a5213242a4467584c20ae2334c6750cd2179a782c6e30dd2179a781c5e30bb61bd204fc577013d3c062bb809f1a3a16f277fc4a70b3215dc04f8d1d0b7d3bf607184a703961e442a54efb9d4a071277cc0cd03893bde2b2855f0a453bd60e58ef38f2216f204fc3a5013e06e2778c225056d3bbe32884649b07360c2b74eed80be14a215dc60504290ade15d8381056d3bae11283569dd3002415a4ee789a2052a772c3cb0b521cea66bc14d19ad3b8e367817a9a73037c69c4ee1844a0ad276fc6050c021cd23eec57d0fb90bd636e82f488db11742364edd8b5a1cfa76bc2311bc53b3633c866d0bcd3b2e1e087389d830e8c36e872e9d33030474c4ebf84060c3274cc0b500313a1616b83109c93157c2444e318bfe1002711c22b06a1383e2b28488907b20f439c42f587460bd43974dab8c060ffa6d2c6a107b20ad402e82b899df213c39d4cdd84060c3a66cc4c90a41335e36a831099ab117424e4ccb80ba006265ac84b0fd216e264ec67f192303241464c8b87961ce4635cce50395315e2d2845d18391ee634a873a85eb1ee417a4c1d8e761fb424e4bff879e0ae25d7c7010e712c1607d82b8906f18b43a947d18fa2212a415c4650add208e01c8d048f4305d437d83548f0b0894159477180c6105a2e2c043085218740388da50819142643180ef10bd111e2238daa89df00fc41540859d96021223fc05b19dd0bf6090807285ef05046b041838c3a087a098ce7b023636c2055c293063213d476d40858156060c0988bff19b2021401e8041008601146358c9d199618ac158850910761074411810d1a49071e76682cc810b02146658cd9030618a4055805f0b8a04c45ff81c718ae007c66d8ed6838f021466581830c5202ac02f85c502622ffc0e38c1d003a383c66c80851996060c31480ab00be171458241c79d32324466c81830c5202ac02f85c502622ffc23f8d2482f7050c171408582622ffc042801b003e007462b8c1d038e3364307813117fe10ac042801d183a05ec14980ab01163a6464888211c1a01cc0868ebf020a335402d883718d5071e0988bff19b210ac3078e991922181c66c8e050ee105ee055813117fe021400e8c1d0116007c62b801b19b210ac307818302f610343f087e50e061e843b98d45193a01746008019063205047118c6a82f702ac0988bff010a007460e808b1d323244303801f18ae006c66c842b0c1e05ec00c814118d613ec66b84e9080239fc2248cd5024206041858ec119ba38344108e04830313bc10a417b82622ffc042801f18ae3364215860f1d323244055801500ba016c64e8c6b1a8a13ec0848cd7103213a46a18e0519b902160988bff19b210ac3078e99192202ac0c18ed70ed61da470681091b321e04410840d1d0a21c466b817b1a8a327402e82b118020c647028cdd015602140e38180810b042c46280851c6105ee74c8c9102622ffc66c842b1dae1da46cc860f1d0a042420680ab03060a4c724831902f6300464e83e10e9e32d404282f7020e04b466a8c8b1db90bde74c8c91030602ac1498baf175a074c76e820305ee0bf43c283929dbb0fac1b74c0180ba3002724ce99192204c45ff8cd908563b5c3b48d990c1e3a144388cd70212103470688210f021dac0558c71193a01747028cdd1dba0606724818118ae04e42758d429dbb0a4c0e38179021602143aa4e8599b2183c0988bff08563b5c3b48d99081a13d408480ab18d63a1464e8c711a8a0c641498edb839a394e02d8e5303413a16055805b02622ffc66c842b1dae1da43078d99081a13d40c18c0105623a1400b818902153a16055805b1d093b661da81709daf04c40388bfe9d3302ac09881f91d323b4e02e82509d3304c45ff8cd91d32332c21580451da6307476ac021023636c47484ed382622ffc74c8ccb008a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba45d184fd0edd02c621b88e280db119c0d781ad003200e45658d6116160dec1c4841f085e12a420d83fb170e139c29e8b9f062a0bcc4cc404194f206bc0d68d61161609cc00c8039159630845b9801b00da10bc5c3877915d201040fc8ec30ed62e7c3ba8d4f09ce02c40fd815511cd01b653c81af035a35845858273003200e45658c21003606ac0368ae9134e1dac6a78ed10c262d0a036c63100da07e418c876d046e1ecc75c406d808204ec03687690f023a5a6aec6b500d534ce0378db31c6d14de02185371c6d29866ae8ece8dc31b846de81ad035e10d46b08d328dc30b346de86e1071a0e0c5ad8a61059a36f43708b9b035e06ac24b810b15513b3e0d681af1c3335841284dbd8d6e01aa5d9cb33163e125c54b4a619e460ae24d4cd9501591b86356806a89df008400e8a60859b01ac16686ad00d60b3432789a9083e0e340d6837b071215a40d785ff1ac20a1c2778a1b145228e413980251d22108c216879b146a28f43bb86291b0e36f450f850d12ba119c2f383fb0d121b8436944ef835e06b44d48d61059a107c218842b14e238640018b531d22361c3cf8aa11c1a13ba166c1ad035e35845d989a9035206ac7678a1b145228e41398e91085a047c3cd8a3d0f660b341ef85d103e13b3e2198431085630845b68a711c322dec0018b5304e63a443cd879f0f663834164829b16461de40fc8ae29d3f15b42b1855b0ad236045b185ef1d22182c746cd4f103618e2699cd3304a1398e1f582549843048408d8a7097671ae40354b03808a2c0a1fac1a9035604b41fa4b39825a28e24d5c051102d26a603581ad035e26a450d8d611452141c3558a48935306b40d78d61135229840108f170c7d26a666d8502934f01cc281812114e1266e4cd862b0c4e2ce24cdcbb30c5e2cca4c8c045081905c6185817092f3193c6da4805826a020a3a8c5ff03e5199e10782868c9b17fc22481f388f60ffa0d8c5d107d607c2054c5e10d1101ae78e80a914fa006c01d802f00723c6c5878a45159e046c0d881f3171607e4576864d172e140c035842b00862d7c3bc8b2e8c9b006c0fc8aed088619345af41f9808201aa0f9c50309de10a42178433155a2d7c5bb8c21172d06c653e811b0ed61da43b68d4f02121ecc0ff8e911da217545cb8b4704822cbc16480431ca20a4c6138aac81533c7401780a91e3a07cc0d88805147a07e43a88d37146a199c2f982791a9e206c3588a410c1e109c31d495d810e044405647519e3a06c440281f9083e199c2f9844b086a290451a860f1cc609e20fcc27706f60e34146856d0ab612243a88a3881530dec1c6828d1e3a07cc0d8880504ee15b42ad802f0152122451c8469023e222c09b866703f2267c6c38a3508461abc52041f98be6113c21b8a41146a183c6198d5704f102a61bd838d051a3c740f981b1005e201413b801b0cce07e401c8279089234dc51a895d1e46287c0438111015125760d7804b009e287c74f8a248d7f1ac452040a994460dec1c487970f361d3c3bb80a902a2053c47388dd09ce0c5225dc1a9035604d41fac5cf03dd06c60f98f1d003606c41fa8a6d0c5212ec53c85eb1e5a1afc3cf84191c1a107c78a43f5836207cc78e801b07ea295408a847914f225742128f1e92bb006c08a804500de1dac6a78f2d14c217cc35f43f580363c8c538842507e91afe78d81ff14c10fd602281af0356042c1588a650c3a21220d8c1f31e3a006c08d84bb07ea1afc02281b108f22aa4613829305622cac30e821f0f46353c13c803b161511e602285eb0856183c23c41b1808a046c00d81b100762c2c7368278836317ac215860f03611afe00d86bf023609dc4ae876b0f620b241498c2709de2a724aec56d035a158c2ad8569035e353c13c8d611b011afe314843508310fd625d811b04ee3c7400d83f508d22dcc01d80031d221e6c3cf87b31c1a0b241498c2709de2a821fac3f50ada156c24484bb023609dc03481f31e3a006c1bd838d051a06bc0d5888b026e1afc5b98b531b0e107c08582b11646010c30888488d7f09dc35f841f0862361c5ad46bf807606bc0d5899f0d7e042c1588f208d7f2bf45ad8ecf1d210fd62b6855b091212ec08d827700d207cc78e837b071a0a340d481ab080a1afc4ae8979111604dc06f899b084a267c1fa84590ba2269c29589a90af6167477a83c70796264435089aa933701140d681af16e62c0c6b080028d7f011408d846916e600ec58180028c9b011403544bb8d5e07ce1c6838303e60ae41498f1d035e06ac25d864d0d7e20160178a1a8f6b353c3d846bf84ee0b243d88d4f04f2199e01d802f145112ee1c6838303e60ad415c82931e3a006c7968f1b097617cc0ff879b0f660b241c683831e320ae2326c10d0205184e19e8e008977006c2b685630ab615a478d8a610236193416487b51c1a140c035841f008a199a0f9cf1d1e5a3c6c7988f350c2607cc514811b09763cac57b44bb9e5a3cd40f986131452046c1bd838d051a3c747988f1b003606bc0d5864d046e1afc402876d0f663ccc25d48278b3a3bd2402c11b1e36006c2b685630ab615a4277806b152601146c08c210912000c3a8c46911c91afe00d8a290236193412a8b0b067a2b5c020806b0c1617ac2b685630ab615a43b68e0d0f662084799863b1526107c2158667862e3602326c6090c62) (ReplayFast.packedGroup 6 0x36c2338b0f08862ab401f8117004228640d1838300de1dac3b4876d1a9e04243d987ef089e2d7c257883f165e0acc6a48e5105322e5c2ea821b05960b2421c820105a20e641dd826b12c61f242bb8789037120fe0d681af00ca0062227c443089d06c60d481ab03611d3e6d881fe888704740898a7d071a0dec144812503f306a40d7803501a504760d681af1ac2110c5af844f00a6291408e8b2f08862d7c30e803d03f2044c53e81ab024201cc3b48109043e0a4c2e7c125020d113e2478aac8887018c02f8059148a00f4556811715da07e408e8b2f022629f40198443172e184471a8b4705321ffc3d287a90f663834164806f04d2007c6f98301159d110e5768aad165e0e341c183890872091c1598b4706a20a6418f89b483f304745978f2d007a113c5228425086210bc2218b5f172e2e2c576805f1d562ab45678117003e091c0fc883f168d113e796805916be108c1248b96823b3cb402e806515962ab2089c09902262ab43a78867089e2934522811d02262ab424f809916722e5c0358043042e017c02d82470b9d2ce65268a45023a0074021806f0ed23664084844f02262ab40d681af035618441108d6100be016c5af8aed081a05fc46a444f949a2914587844f172e10c459c8b2f00863b5259cc113155a026402e806a889f044c5568099089e219e597805d0081113e227874f949a291404c8866889f293452280430bf6007408e8113155a127c2b6855b01321224037876902123664227874f07fd113e0d58439089e2d7c5c5861d18e23964206821f06322bb427a82931ca529360898aad01322932089c099022629142478b5f00b201aa089c099022601040328acb891e2d7a089c0990226219e24f856d0ab61224212843116be2e5c2fd88670e9f00340354113810e044c01f8b2f0e9e2bb400e843f14c31da414c80f08e9f2cbc01f8443087e1da42478b5f14c2042411083190e9d2986308861b172e2eb421c882488871094218842f16be2e5c2218b8a8e9f06b40d5848f16be018c0cb40f19bf2042410d80f102ee1d3a528c5a903952936029806a9463017c6134a2980ba042a512cb6315de2ccc2e28b8e944716041d48730943733a41f149b78922123c5b148e98b021cc2428c56d0ac6156c2b48aa11ab2123454e47b5835206ac0f646bf9d221ade3da82c88b9f2cbc5768b5f168e2ddc30e84251c69137e4cc8041007a286c26f8a1f00ba173c35b8a4504ee1abc51686b114911ade35a85ce8d630a6c75e8e368b9f010426f8a1f00be28d402e8a2d0c3a016c5128a1b133200f452086b1053629242e78a3908461fcc52886270d6e193c7138a4d0bda30cc40c81091b3231c4206831909ea38ba35bc04109be287c02f8a351482173c51c842300ba286c2b6838d06f606a42ad81ab051a2914244827708d2267c12981b108b1173e02084df143e266450d86b10526173a358ca1f00ba28b4520805f146a187402d803d043e1e9408487b310323a8452282530d6203e435b8b390c3a30cc24685ed1492293432786271c4d1ade5128a2d146a158c1c183890ad229441ad85290a020c9c4db46b1943e0174516803d00be28d430e821f0f4a1ecc7508a450f46353c7488a290c0200340d481ab0d6209a474a82148d63287c02e8a2d007a017c51a861d1b4d173e0d5812d020d0566428815889bf01042e78a3500ca28b414c838301be0e341598a1b13320dec26f86b1051a291413b88870d7604da358c4df0d521adc52484911471137e02085cf146a01945168299133200f40d481ab1482184426f8e9d07be174c0f844df8082173c51a8065145a2904308829901be266401e81a9035604dc26f8e9c8b9f1afc2e786b1147a286c0438041001a0e341bd838911d208e4303864d08921004723828d09d20c4410a48e9808201845128a1b007a003451488e9144625ee0d681a91c8923a6012827302761d3c3cb8e911da229041208a308b9f1ac451e80df1332010401e81a9035628b430e829911d204dc2e781f107be3a72474c1a9035607bc2e786be8d631ac435fc48f14711ac602086bf145a018451284fb0a56158c2b484050a42286c1c6837b03561ac414e8a490d5a0a34522827701de25ea358c0410d7e28b40308a250a56158c2b484050a421ac453084fb14360e341bd828d148a09dc4744a61871a037c1c186ad05711ac6358849714911ac60208061144a13ec29585630ad210142908999112a1ac452084270972270235fc0410c3a00f472887a90212123c24b87e3103228e452486bf081a186427a8a510d6229044008bd114991afe21386be8b8b13ec2e249a7835a06a400f84ef1d1229624ccc1a9021a06ac0f787818e9607b23bcccf111251dd62918dc483e717fc017844d03e51dbe1f581ec8dc310ec6c346138ada158c2ad856914da09cc6c044a995520a64595441b95ee352458540419e6a0102166c48f152502b603e8f1c80db1dd4056404180820b343708d5d00d902c62b6838d0ac60e0c2ad8569035e06ac15a8f2e80db29e45208b7316b630840228425003a06b40d781ab1ac22c2c139806f0eda1ecc2478ebb1551010637082cd00d60e340d6837b035e298400c801b1aba29e45208b73184217fc6b08039050e2c2c5658273008201b40588b87134e1dac3b68d4f0f663b441648b43052620ec18c833d067e)) (q (ReplayFast.packedGroup 6 0x1bc59187691b3221c43268b2683630104098805d036a01ac078829f0546016c01e89990c2206c400e801f14da29740fc8a8114b226ac71a85ed14d20c1454241b1808200f44cc806f0ed204246a2829b008200f4308899900ba016c5778a251c6a06c45a542a3808200f44cc8a7916562e6c00e8d32853f010400682d3053e0a8c5ad429f88560b320fcca7914ba2994544842b0fe504c6078813103f22d6c0da829e859b10c41668b52853f29b454e806b136e2d4c14f82cd883e068a14fccdb087d07e6035813101e2010401e800d13320a7c215860f059a018421c801d00de1da47068d991042112c5478871154a07e4326885083f300f40308a8f1c262adc307806b0c021a2c32784431b6a07e4619444b80820184035848f092e110c57186ad15dd110e307803d00d6384c438844b08861ab45c7444b842e266c307806b16f62e0c3278e271c0a2dfa221c00d0c9a01aa21cc60f085601ac52a8a5d00e61da46cc8871091e29d43268a70859b01ac166801d14aa125c2478a810d5a29c2166c0690082019c307842b007a26640d5806f0ed204246cc840d09ea0b3421c8a96859b10ac020803d133201bc3b48109059910e663f8c70859b123c0358d4917661ab4591429f80d62aa424b86ab173504c60788041007a266403584ef05a601bc3b58d4f02622d6c3098d7715f904c64cc8131059a2c0c14f42cd80d201ac3568b03059a0012098c04100d209441178061133200f4277806b01e20b4c03787691b322c2c53c8aa915d204c424b8e130bea2e6c5d183f59c222e7a169c041001a0b4c21582a3854610945b942d396b629b42188b530d5a3a7a151c42b085219345c3429f9526125c58942918d5a01aa078c04100d20194078825084d710d43a840f180d603c40d9c435034503c6034804100ca094c02f8063007a26640d980f1155210c455040f181e210c45718a711646007422140f194f22ba459584a9003a021c07841b380be018c032803d036629e45748aa9165612a41fa41b3801a00f4032806300be09ac0da81b3152e2ac452a801d0a6d06ce0d984910ed2372c599426b95422b8c5388b23036600740438a6083f317b43638ab4836b1aac03541b380de10fc4d341a388f635520bbcb2305322a820b8c5ff160e10cc2b681ad0ac6156c2b481af007220fc00c8d8100c2183c56b84fb10e21f846a081711c62100c23d845882e3135c29c4133835206bc0208dc70cfe034a08ec4811b8d044e0068029008101ae0898b7700d629f4099811680d7044c5bb806b089a29142248b8b02e22b3c08e8b0f035e06b46b0801d086a2d7c022844b172e183c20f8a19034606a40d580710ed61da40848d99132221c42cf84f715da016c0308aad165e043c043849318e2087c3aa82d305460a7c077843910f606d40d985d682e30474587803b02262ddc035844d148a007421a8b5f008a11245c5844b172e107c0d681a900e238344108801175213c40b8411d82262ddc035844d148a00740898b7700d61134522844b172e17bc21a882916bd01ae0898b7700d6003408e8177155a017c029805b16be2914576842b08522e5c5c584570bf63aac7238a7d08022b3c5d4826b003a135c09d8b0f0bea0bcc3bf417782ee2cbc08e806b001a044c5bb838d06f60e0c1c480df03f22bb402a8063148a2d7c2158429172e2e2c22b8eab1c8e2b3c5d4826b161e0a3c18a82f305660a6478d898c84d73aac22b838d06f60e24123828d062237ca0fcc06b001a044c5bb81f904d62914010801d161e29f4303829084d701ac03b806b00b22d7c0fc899902ea00340898b770ac615a408b8a7d00462b3c4bd844e83f326640fc817500d6044c5bb85630ad209ac02c84bb16be113e5c585210ff909ae522811316ee07e408b8a7d010e05dc597806b007a09aa0fcc177165e01ac01e800d02262ddc03b8a4503f229f4221c08704d70a6407841f988ae0a44303825081e303c47434177823a01ac01e811316ee01740328057155a2d7c522842b08522e5c5c584571d56391c53e8acf17520074087823d1d862c3a08ec06b02262ddc0d581f9148a047402e8061155a2bb4135813314fa007421f80870ed6233401e822b044e1d540bb80ef136909ae035811d00c22bb402e8aad03f2291401e811316ee06ac08b8a7d003a043c21f8087110a1dac115875502ee226208ec1f9148a01ac0898b7704d62ab4096805f00b6045c5768a7d003a0472135cb2f03f229140d5806b007a044c5bb826b15da018c5af861d0872045c53e810f087e22143b480ef0212087a21cc11316ee04cc2718a7c84d72cbc0fc8a4500d600f40898b7704d604340998a7d05320fd600e843f010e03c43b4426b83f22914035803d02262ddc0d5811714fa0074087843f010e1da467880f083f306ac035803d02262ddc2b1856900a6015c02c8055026a12ec5568b2f16be2bb45c585210c3a13ec438898511421f940708c84823b044c5bb8b2f148a2d7c08e8b8b02ea0fd4033411d807a18742e28aed00b637fc556406b80d6044c5bb813302262ddc08bc03508fa371a089c117022629f408e838d06f60a2409781f8822f29141358443155a00fc08b811d161e00840898a7d006a107c2128431085e2d7c5cb8b8b0bf6348c2008acf09ce3b0c5d4426b835e044c53e803503520e3408e837b0512) (ReplayFast.packedGroup 6 0x13be01c8d2289c7013c70941778c0205da08bc603022d137e2298c7a897700ec6f944af8afe3c4a254c57f07c6340478944939aaa320c143422b8456014c128416382c60712240c5a91086339c42781cb08af0a74772444f87961ce2226c3a90b021e2c67581b719ae2042225c2251bc5110e2d08bae887f16a4673884f03920c8c39c41f98afe07e221cc59b0b79106e1fa85e70e520b6c67b43f584521a7c68b4371875e06a40628c0b0ab20712197ca7714ea15ba0acc08700460562196c5bd060b35fc39c42d387a21e12166c38706ee080c14442a3856a0ae40458cca852316040dc426b8b6e07d20fcc0a1037106d60ad8dbe83630f6c6c6417780660a1410a417188e6120c2b74133824a3882098c32f06e20cb208ec0431a89045e01c8e5a822701546b140f18a1a1c62058c60d0c7902b6006841880d7016c0d0403f80b6042a002c06b000a00fc26f80ad016239f451a40b1807e00140588170815b00fc00280b101e2137c03580ad08b2320a056c005007e02c451c8a41015a287c08c84df00d606a40d78113107e28b414c8d490f4a121c3d980db04d20b22089c03509bd02c6002803f015a287c03580b1146a125c3568a48816306d426f40ad800a00fc26f806b015a00340588127023902c6002803f015a017c0d840ad800a00fc26f81ab1b82001401f812509bd00fe01f8077015900fe0358113026601ec078803f008226641c18057071a014c15988630162016403584a910d607cc0bb8423085a2d5a058c03f008201642b1856901e20154290806b0d520924020805900a60e0c02b838d0566266479480b1112622542038612807f044c01f40f1822e03c402c844503f1045e08b843701e1045e0028130807f00fc03540f181e2001408b813180d6320c26f40f1822e07e425d811301e2045c035837b0712015c0298131163e2d4c54e8d49053204643d287b3059217fc7128d9d190609a430984e9042a091418841318976014c2b1856d00d6156c2b48131154212343558d588263045c07884bb0706015c1c680530566015401e81ab04d62664098426b80d6108c5918ae30bfe36746418d4909d229c43d18ddf158d04c603b877881e303c40028a41097603c45ad80051482045c5b9813103f339ac020413180a6123c5544117800a04c426f8117000a04c40d8ca3502e3137c0358a39006a123c01f8125143d04c6098807b008104c60358029025e00fa08bc4b9022d03c635a806a816326641c6837b110e0924143403f835206bc166400580d61ad403580f1000a107c641400581e2001401f40698066006201fc06b035a06a40d785ff006a121c641840301b6371c1348285021a2c2c010803f165620fc00c8b5b007a0174030806f15522ba43b587691a9e36640ff84971c2617d45cd8ba313360fd201fc021021a01a4021806f0ed61da46a7810903fe17542fa87f5043e2e7c554829309ce049c5188458800b03c4034806b035206bc058803f0262006c010848701b606d41428004826300fc05880f100d605c409881f9036104c607880b1026207e601a883e826303c4058803f02e201ac0d681af1ac206d40018b7b164617bc09841b58bfe3aba0b8c06b001a00f4032805f04d605c459141b18d5a2c8c0218611052221240b8caa1022a07e2098c043102d00fe078803501e201ac24380b1107e05c407881a9035e036c6e38269021a04c46bb879f1c1a01bc021803f024a2a5a098cdc7021a01ac0d781a901b60a1441f8af7008601bc3b481090ffe04c46a24171816203c403581a9035e006c010883f0242121c06d8269050a2bdc67c8daf026306c41498a30816303c4034806b016206d400d8021003e04c40b8849f090e06a40d780db050a2af42ff8c83080613a422c417180d201ac0d481af090e0a8c06d8285000a2af42ff84030c9a13c45838171162e106c6d48800836b01ac0d481af006a06d408682cd890e03520dac1b5006a01ac1668487008a01bc3b58d4f00d606a40d780db04d20a146bb86ad00050b3603581a9035e2d4c240811d024e036c54e8269050a00fc57e806f0f3235da0dac03502420b343b5806f007a011401f81b5024a2a72166cd4f0242127c034806b0ada06a42b1855b0ad206bc2ff84871906100c06d845909ce09a41428d771b022c5c022860f0bda3144037429f82422c0a0dac1af03560114021803f163e2a741588100816303c4058810d00d6121c01a8dc6816303c4058829f036a2d8c305806b035a06bc01a8019026200f43e041b580d606a40d7804500de1dac6a782cd006a06d42438d7704d2036a166c06b092e123458180350547121c0d481af0362035406d8127050a000a14fc06b035a06bc00d8021036a04c424b8ccb036104c62b681a90ac6156c2b481af026236020dac1a9035e04c458941b1835206bc5498131890e0a1406d40b18262010c1c68383056a03c40d881b5001a006c0378e5f016106d60d8804300d606a40d781b50902047406d8127050a2ac4589802103f3397c03741b583622d8c2b685630ab615a40d58b7b091e173c6ac41b1808601ac0d481af1c6e1ac43d482691c1a01bc00d848701b504c6078806b035206bc58f8b3316062bdc142803301b612042468b2281e301ac0208999001a00f4078813100ba016c0da829f054606c45328b1f15b62ccc00e860f091a))) (q (q (ReplayFast.packedGroup 6 0x391636782e2893b1694072849c948b0ed452241638b1a0ed406581629c6b16cc7144d0f87a2343a15ec1cd057938be1ce87309c47133c2b74e2189a2052c1c5856e908b18b44224d8d8bb63632709c67f1081127634a849c9a17178c2854c2f801e30ba567c0df1a1516a61e88225079616a42258acf06a51f5e16883bb19ea1f5c1954e11876e0e4a5abc64916ad37fe04984649bf3005c00a81049be7197414546cb8d961bc26f2c6d109a20b8a58bc22507a22c5a6efc2251bb70f4468b4ad787822b5a6e5c4d30da50ca616883289b7b216c39d4db386de093a194c35f065136c639482e1072536be00b801101a936a600b80d49b4f08141284ac799ce213c5634d9d99ee1d8c2b1485b8752214c42d888593da22126c6c5dd0d4d127622e84a30939360e10280cf0515358e08281d69abf00a406a427184e21f2215dc24f0576094a685c1750df61a2c6854d5d8d8e1c5a576c3d515d92e5e1e98b969a8b0f44112836b1a8a1e5442c844f1dca1bec3458ee89a8b0dac1e585a914a2072406f81751a730b4c1c3844a93db0ea44f642bb805a0aea004c22500123bac0e682d29a6b053c0a9875c9a670b741c94d0f99ce213c3d08387158d33de1d0857b02aa06da17ac58102aa0bd267ac3bb07c528561d485810f1633ac50a4ac787962b1a3ffc3c30ffd28561488d0f0e6128463c581b693db1e2c6758cf505e2204244cc9ed142a1c0450846a38d462262593ccf7164e035a691c00d02d533e61888037061d0936015824c99ef004c00680d6887f0f1421f878899e716a41e581c88b170ecc375858b0e6933c61e5843e94a30f2c5284ce9881e116266ec2610176362a66bc68b01be0ada665c5e50bc21c6a645c18f1dad084e109819e990b18bc38d4c7f80c20ada56bcad70e7531ee30186ee98d73b941e585a918d5315e15c82b500ba3702628c229056d30ce3958e4e930b0f2c7728ce513092dde4278b770e460f0c0d38ce7109e294419280df0f92095c15c4c2d831e062400c4325878a16a42278325039128b63948a2c984f16246af4c219336020a54bc59107622a5a60ec6c71a221bba3e8c3db03261f42534c4d10add05861d8816114d12c2e16b83d31615302e37586648f4316a41e58ce7109e1e825d9c30d0c0a0c425d7c06303392c4e1e98b12902f0b5c40b4bad9e12075a5d4c58f0cf61cd25d1c0351bd92e7e2d981d6973733cc4084b978b66064c0eb4b8f8c5a1c5a574c69915d12d4e33e87348c3f187c5a94b8b9a020f8a321c6430d792e0e2518c5696ff169460e4b0f875e083c5874acf8df605d45674b7b875207e25bbc68b1dc92d8e1d48cf495970f2c2d48acb1dc92c5e1e58b1696bf0b5c1a8499b80aa266a55ec3a90b022af25adc055032d2d5e32285e696a7188439f47ef8b1a1fba5a5c3930ad6025a5a3c00f02012d0e3ca8859089d168e2d183cb088605fc5654b3985f60e4a599c3af041e05841864b2f80aa0672595c7bd02612c5e12d82b31a2e037c3458b1714a12c9e008819c964708cc15a4b1f84aa093c02b8dd4962f33947724b13831e388a26dc4db0e5d1dfe33c877e961f032c1434b0b83260d52450c58d11412c1e21d852095fb15f423487308d530f4412d83af04060da411282891a2e1aa41274a658b6a0f6c5324af785b205041864aef873a1cba576c7110e7d1ce62d2873895d319ac6c84ae384060a2a56dc67f051529a6104830c8d4b0f6435282b50c5e25ea532ca6914ca25ea3dcc5a50f712b5e442885a959f113c565cce503911e8622787a103912ac61e08ab0958f3b9469c8a50957b1cc43b18290956f154c7244ab58e56097c1c94ab190862134556c43f110929160688a44955310ac6554aa5813235aa550c3c703952a760d682d919ed2a262c083a9151206da52ec0ff14b91f46388835488db1f743e8846c952f058477c4a9381c20f1c4284a8f80ba0412544c76310212a162588c1e950319e450c4a498cb60a3c2ab8a4894fb07040688d8294f31bbc1884a7582b6058400c46658762376a236c57d0cca11b2538c3af070e0bec1434a6d82ca07da534c1871a6a01740d84a65980234d403081d694c30e1c1bc830e94bb03f400c4a5985b61b4a52ac4490911293616c801894930bec0e24a458b220712387c22701fe0ada384c3d90e4e1c3c3848e5d072528d60198dec9463080c128441b8cf219b420d4a2d85b60e4a512c5df0bb61c6a3d1c7a30629287e1c9825f0bcd2866108828a936f00d420149a7802e0672366c6cd0bcd266e02981b0930b038c2d381ca92f716d41ed873e914305940e248998d4a179a236c0a3094611b244ac25f1b21224e1dd8d02910b1d941f1487b8d42219e32586bc90a3168c0e54849877e072a420c3b501a20a32414c6a31b21205e1e983928fff05fc2d181c88ffb0ebc10182cd06291fbe1d7816501a207123f0c20b04a91f0612d8ce28f470e1c147479f85f60a3a3ccc2d710811e1610182548eff0ebc108876d84b60a223b5c69b0d3e179a3aac5911df50606018818086c31c8c1b047518c2238fa309c39d1e1d17d62cc8efc8baf10a474045d58c1e30ca2e7c0391bc902c62f680b08b8b16a4645459f875e33722bcc433185915b60248e50895f0e94257444f8b52113a221c3c508850a461d48290830701440c145638af23b022adc6291d8d) (ReplayFast.packedGroup 6 0xd4c08945278e560e3c1c287270c4e3d3c35344519e7635cc54c41138476044c5608b21048a2c747a6863f1036370c6cc8b3b0c322ca422884e51c4a135c59b85ed0d820bc436f4219847618fc40f8d411e92176c21d852709ae1dc427a850f0a722ca2025c21900961f363168f488097086411d8f4d02121cac393804b00a223dc3e6889105363d2c5b24891843a0c6440647cd871e0e143e6404b847608641c7838500961f367a982b480972c8402587cd1531086611d82451e9a042410c889111ee2c840258a9891ef35240288a9e91230e2c1c283530252202a419cb3d00a22c7210cc38b070a08ec1228353071e086441982b5101b04a4406483387160e1411d824506a6361c040880a843320cc11d82451e9a0424016838f070a0acc10c88911a922ae41908a9a91232a644488b2508823cca448c11911ee0204431421984323d42419c38b070a08ec12283531e9a0424395838f0e4e20cc15988911ea2352414d8f5515653d46395872715320a747aa8b34912308744da8a99088202045928119112120ce1c58385047609141a9838f10663d4437082b49ea33d444da483384761cac393829310662cec14d8bb51eab18a4353483385260e2c1c2823b048a0d4c39388331ea2361c4f2869516693d46040880c906708ec1228f4d05360a4c1c5838506a601544198f5101021cac3948727020a269c27a840f0e0a179c35386c10c0a2ec27a8c23b048a0e2c1c2835313c539e62228e789e9b2064122823b049200b41c2838b0c7e2d145968f4316ba01447a686fb1d061fcc03a835317122bac3d487e31b7613d40cd81cd1556123c5ba84551e653d36124823b048a206431f8f4316ba2e947a68f511ea7189c7a44f51965a1874028821f0f521f8c6dd8b45071e0e141c582b5173a125c2468aab16ea04ac08381cd06a22bac27d831f171211544da4f4f9ae60aca7a6c249174a08ec596872b0e4e0a4c14d8b9d1e97189c3534f498e561ca430385e69e87092411d82451e853d1e14986a69e8b0a6c4794f43965a2d14395838f0ad61ca41c88561070a15641c58607087621142f38ba506a618a419082b5173a0a6c4da4e3f9c7e38145d54f418c1e18445904f3f96c207cc5aa4f3d971a07cc5b849ab9e762a7c54c89ab15653cee0848d49166a125c5904dad80a236b20ffc27503fd012602482991b59303613a8c0c85f7180c676417b85f605ea6d6c6111b593ce63c58ceb0fd23cde0b988109e67015440247a58ada25743bb87a480d704b40e6806a990300746404f31808601ba6ddc61d1b753cbe13a81fc92ff166c4bf8eca9e5316ac66c43058b360c12691c0151a4516ee68e85ba9e47161c0e24ced8b0614f467647a3875e080c3d141c38e56070a78fc40509353c7631184149e3719bc6c84f19874206da78bc3c906590dae1b580088baf00842eb482984c620a23dcc3c90f71372e1708dca8ab7018c2ad437b871a001432e837b05191e1e02887869e2b0ec453a8a4d06292e2e1cd8b8a9b6306b46d84481877a1202677c59b19de16f2789c3a70e5d3c3e1d281b897172e2c0dc4ed38bf63b4a4c5c59b0b3a165c4c547638ec61f7277ec78b052202641d7828d070e1132550c29d14a103860708aa0977b0454088811917793bee40485be9773048408f8bb89df318c42f34ef589e61bb401a83fe936f121c4db4bc784ca196a4bac9751de604845e34ef392ea311a2abc5650aae13ca4bfc97f10b10c1618285be99df33bc403499d858226724cac59b1d9505ae16182c51329035e00b801101ad05160a2816a9dd7164c39a4ed787de179a76ac3c106c122861d888a09c0f133470341a1899a068275dc2db1d75205e0d5881689530e942544e9d85363a72769c03508013b461cd81b89d2b05d42924df3876229d45268df285f30ecc39281a90b260e4c17c8734983309d41398c1894ef2d6453b8a3f171a39245c449319d2a1af2256c4ad126117f62fc85fd061d3a7630b8e9c9d9f17ec200497d86da1d3241ec39d073225f2198c83d0661227e1cd839912bd225e4a5852d12a1223e4478897057e227a763c3cd079e20ea4b3c5770ae615c44b34ec387663c1439a432d8b360cb2760c3b1149a29d418840c381860062703c2d91c0d02a62ed80a89d7b1bb4187496b8aea15dc2b9896a9d771b9462e4eb98dda0c52750c5ff0d79287e1d78a1e92db15d42bb857112d93a7e3c584ae9d2f32dc666842b17dd3a562ff83fa936f17fc4db4e8986fe0dd418a4e8780560c524b0c39b07320e744b04e818b3a3bcc0e44c778e4e0b5c63b4e7d839a052a441c94f0a5a252243fc87f1105397e1c383790629396e2db81f6931315d42b989889cb30ec40d48e53949a0e4a4bfc7e90b7d25d608a811917dd220e4ba897f0582220a728c5e30bb61bba440c0531da521fe4408971058621fa440c2bf058a2202727c59d077e072e2df87910395392600e811b08f10cae1dd832a941315d42b985711411391e06281f49be7071400c8555029530e62ce83bf1de92ece4a78531126d29e65d98a7898230e641ce888c97bb0b0c16288da821f30e45ee810f1821269e00989a6820306ac08081d691d30ea43c58ceb052223a404c8df28de318143784b4780a62d1c0414101868e0e4a035c10100d50d1e1a38e468203005c00a81008d9b1b342b74e47828e)) (q (ReplayFast.packedGroup 6 0x2004518821f8de22ec210dc751008638dc7a4821f0c52086a10fcf490c6606cc5d3421b9e921acc31940ab809e091c0258a43165a0c9c05584ef00763d2430486290c4e2d745d287f315d6087c3d487f51556147410d421f808638343f18c8118de29ec2378b888437010c395872704362e9430d821f04420a4c18c86a70c522d7429387e50ee61b7c79845278ef636ea10dc72b0e521c9c3138d0d0d4e0c64149821a89df02ac193804f048e012c5218b2d00862e7471b87a91c1a320453d80330fc6185c303846f1d5e2e245ae849710e22aac575851d0a4d02ae193804f048e012c5218b2d00862dd409080ab173a38dc3d486b11c1a09a4037801f159a0d4e18084ba8157013c1238b75064e2cb42778353015518761f5871c81573d241238b5d0c3a012c5218b750242010c3138ba50fe62bac01d851d1e6202ac3b4477b89ea1dd618c8e328a3b016c00e801f14f6375c56644ef8e560e3c1c2872705662aac353848f0c522d72222c72b071e0e1439386291b0e0acc3534327883e013c123804b14862cb41c7837d0c0e3d242728d550c12119c19384ef16ba10a42128b8916ea13a475181a314f611145cc828d04ee1e9425d8aab06d204b6096880a89df13940278247165a012c52185590ace13bc25d83030602147427943279e92181c0278247165a1cac1c7856b072215841c2855907162bac3ba8b5d108a18a41ad8ba5056a2e741938f448eeb107c272803b048e012c521838f0e520df43938429084a2e245ba846f0c9a13a453d828d159a111408d84bb0ef60da429b8ba51a1a2e72382c46f0c9a0a3236fc10d1015149e5968043071e0e1415a8b9d1c6e125c3d48aab1c1a016c640806f1ce229ea277c2691e92181c0218629173a13bc53d8eaf16ea048435844ef9e9218a45ce82690086046c358445180b605046a64445803a007c52d40ab82123664638821f015610321f0cb5917220d4e3148f48864317ac31c4075971210ac51f404f8096094c3228f48809708ec122804b083e013c1a98075106e0c841c5838506a2158439385670a421c62191cb41084e2cf2190c41f190e3d242728e2509d20c8459e8b210a4e2b82190cc8709d2389421184450c4e3d0470d837d07160c4419183211582393459b4323963a2d344198e36864301441f08e3715e101d61a9804f0096107c122823b08a201d42b085670a52139471284d709d20c845a88b3b15ea2b546c78bb686430df41c583111e820e141a88321163a2b7c59e8ac3169e04ec3c343219e820c8456e8b2115822cdc191850105e22742190c32109de2bcc55d8ae10bda0bc4360883118e113be40a87a70fe213bc280852796ce363c56244ef86421c943d789eb13a21c1436c8ad280eb15842b385291e820e2c1c2835100ea2d6459e8b2115c22da418f8e1688a30d4c025841f0ac2159c3ba83530096016420f802d071e15ac1c585671cd6020c09480970032052c30384ee86a7012c20f845106a61476287877086a70e2c1c2823b048a012c20f8451104a0d4c1c78f490c520ad42938b2916822e5428e8b908a4f08ec2288f490c52012c20f802d048a2094027842d1e66149a2b6c4b50e39149e1c78385056a0e2c1a98b85164a2cfc5be851d86423d12228c04f00960914016851d0a4e11445ac842d16a9149e016804b083e3cca28ec41f005a13946cb84e9083e00b41c7837d0716181c1ff8e250622327410a4075884e108c5948b41172a3cf402880750bd6386a228c41f084e108c7998b70888b17ac2f68249970207cc5d5404f809609240278445083e00b42284455891a2dd2228c05516ba3ccc0418b750252123c5554445849208ec5968245168a2bac18f8385071e00b4025841f07160d4410c82b315560a644dc421980a63ada027c2490476012c02c841f005a3adc1c28059083e00b41c782b302562014027412b8e561c9c7aa404f96ea2aac2488b9c80970924025804f02562d72027c04b04923d340848245168a08ec596804f15d6366439380510c3a060c6388dbb1c6e15b41498319043213d471e8b9c8257012c7a1404f8e561c9c0268c5f063e38dc304821b1e8e2e72025cf4d1b320424122823b0e560e14393838b00960d4402786111a92111409587290ac21c9c2b38adf1522014c2288af50f9a2b8429080510e3e38dc3138af088a32b9c2b085670df60c847418523043a2b8414d8d5315e111166a4861108a22b7c548845515ea0c84638821d15c20a6c2228d8715e111563938c8715c201440c18dbb1c6e0a4c27a8e3d15e11146308872b0e4e04ae0268c5f1c3a087c71b8b4d16a20a4c7a5404f84760e2c1c2824500960d447a68d99005a1ca43938add08a23d045908871009e138c594840d167613d438f86271e762cd454c848d00a62c94095845501051146025823b15ba091458e838b070a0d44016838f0ac2159c7a4862d0c522cec15a8b350646114459485231c3d114602c8445136a0a7475b8a988097012c089c6091e91012e7a681090e521c9c02581131a92087c110829306320864228862d0a3a1c7a228cd99021238dc1108319043e0a4c6a4856b0e5215842ac87270ace114438f8627101a3562228c4f5081a203454f42198632091410c880d153508667a6810900ea203455c4113809608ec1228f4d1b320e141c582191642103427a84510a4e) (ReplayFast.packedGroup 6 0x28dc5ae843108662d540388b5880d702a4058801f008608f42b0838b0ace181c7a48127045208b4117862f16ba2d54038851f0c7e208470680730a0604545378a9f08fa04cc045806b02963582054c0b1003e010c11e80a90c0a049c5ae81211a4902a602180ab023a197408980b1003e010c11e80a916b9047608980b1003e010c08e8607024e2d9c0908ea91c0902a60548e3e824f1cac3948ef8823b007c021823d0e561ca45ae8b990c6218042f340b1803e010c0258a37015718c47a4401f808608f4025872b0e5215842b38405003e290c30780ab016228fc31f88191b3221c451386071e9236d4114822d0c5e292c28f84971db62882078c62b0e561c9c24786a705622882058c0430096007c39587290c0e36d45258071091a28ea038c04304720df41c5844900e102ae021823d0096007c521840504720df41c5841f1b46109c51d8a3f00e302ac272401f808608e411e837d0716007c038841f085210942728b8916ea02ae27384e90622071a038c043047a007c022872b0e52181c7a48db50c5e2e745d280ab0fca1dcc038801d14f602c45c48c6d00e6135c0908e7f08fa2dd2058c46f08a902ae00f8043047a3d243178ba50e561ca43038db5173a08b411486091322125c27184f515563b6c575401f885618fc0218f490c5e08bc11682290856183c02288191b32264427a88211c1a02ac00f8c6f1146140c0398ad5170a2a2c08a847d02662ae2055c42b0153208470682fc803f0114038801d003e02ac039810d022a02a2055c0ab1516138c52f40ab8156138c5ca846f170902ae573846f15c902a64d3819d020a0504546406f8e521c9c317834f0e3d014639487270c5e1c52027c7290e4e0472021c04b008628bc02780ab071e0df43038051164201bc59281b3086a3abc6aa828d09760db42b6406f824210c47a48629166a3aa46bc40519e92012c0218a2f009e02ac2158051165201bc592848d166a189c59d8c8f18dd01be021804f0156012c5178051165210ac2028f490c120e3c1c2806f003a007c5338ac108fa045c59b85ed100220646cc899118de21c427a8b3b15ba189c1a082b500d626aa037c043009e02ac0258a2f00a200ec12387290ab21c942b3806f021a046c08a8a67153211f46ec81331cfe28c437884f280df010c02780ab009628bc0288b29085601147a482470e521c9403784791c1a2cc4410847b100202a459b8a310de101463038051164a112475181a314ce39245984051824e2cdc2f6842b008a3d2401d848d0baa048459a88191042189c6cc8e0d1676138c0378add003e2b0418084e91bb9010e02580ab0c22010c02781771032042409583191b32049c0788a3f00a228dc10d841f085a28ec0d180b084373d2418c812d14a60e3c1c28629056a292c10d829b081e270a096c7290e4e2e3a028c72700a2109c30c8dbb1d1e294a078c0ab0096010c027861102ee20640848d49144204ac18c8d9901e2294c70e8a27043e28dc028877509ea10346d1812d1475087e02d850f1aa6086e1c783850e4e0ad4525829b139a1c044e4412b843a31c4149829b146e04ac52540f181e20c641a08dfd144d03c6394872701e2343451b8e3b149505de021804b009e02ac30886390bda049c527411d8c5a143438a40438156010c0848819023a10ac31f80aa823b010c08488190156184402787290e4a0bdc31c8177086218fa058c607071e0df42ac856709ca3a8c279828d06a5010e02180ab009e02c420f8431086610ac08e821f06da010c1108d491c6e086a110c56d1aa9087e6a48e370436071e0e384ba84372df45aa8d871545071e01d838f06fa1c120bbc5eb0bda2eac5c081b316cd049e394872505ed047671b83e08163010c0558611009e091c71b8127023a2df409080b106060c045d88ad10bda007c31d88351e6102c60218e370c0e184411083190e5615ac1c885610ab21c9c0588bb5108a2d9403987691b323a3c6dd40b1808638dc6a48ab31e921ca439286fb1c3a18cc578805f02ee2a0c6408e0d104202c410f4177808605dc0458ba71ac21d440a0882115a2383400f806e823b049c0558f490086013c39487250c4e336c6408327023a1d4405881c7043605dc3788a8684371ca439286f11755071e303872b0e4a0c0c1018bab150e121c344411d8156013c3088043044235240938f490c4e086c08e829319b60c9c70e83190e4e206440e8d990f6636ec27a8701038e080c1b689b1057e27ea0e3c04f097609a42288edb038e2a8a228cae5038f04840e3432785fa2e1210dcf490c4e18a46a487290e4a2a7c5b48b551c3a0484570821b1c1a20840588b6705ef0c0c378421b80b6010c640806f14de007c04582f71589049e0218e37015635247a4811d0526184410d88191042383464083270c52189c2288a9f16d229bc70e8127011620bc57044519e9202ac3088d49008638dc10d88191042383464083270c4e18a46cc82210632013c123804b0e4e36ec356845109de11242378a8b0e022812277cd49172a29dc5538e1d024e022c62d8ae688a336ec27a861110e215e46378af515aa114455c43279b32181c5598a8308de3abc093808b17222d94612887100b62bc210dc0431c6e3d24303803b0156013c123804b0e5615ac39483910ac2156439287510436189c4228ba716ca193423d8b910d12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac39486031d4a179c56486091d1a364a179c43308562e4c3d78b58853f28fc52784270f5e28da14ec007003e392c036429b8eca08761af8cf483470574213813282bb2d041778b9282672d9c1778b3c80db1f3403640f1803e03c457d8b1905e22afa078cd9f05de0bcc56140af8d6a1222055c01f16360bb456a406d800e007c1be838b0092093c02b806d01560c34735801f161a0e3c1be8a7b050e09cc46e40ab80da012400f824f00ae00ac00f8b0d010604a40978135155629ec5ba8133004a09cc5cc81fb0f361ddc4ae8467104501b65a2801f161a0bbc1768ba11d4a2b32024c01f04a9001e0248006809f007c58482751e7901261f585d30e39010e0218b75148610945ae40078f9a2004078802f009219746418e311a0a119c355804f047e007c1c7856b06fa15841c285590716159c15a800714f6298c5338a7315060a6c216832f1c4a13a418a8a8714b60bcc4d94007871e0e1415a801f02ba001c0018b0d085a1fc2003c02504e602ac5ba8b2d023e0a6c35882c9000e01b43d840ab86ba1c940558e910f361ecc3bb87970212182c1398025053638dc4c9821d058e001c1dd80b1015d057600f8b9d162a2cd42f78e910c223a32091ca7b14e6108c537404f80921cac40085ff0d56320c07887cd071e1ca42b083850e4e08fc15a804f02ba016402a80530bce18cc0eb829f02461bec4c0898f138e1714139849114e505763e680491906200435580f1005e08fc027838f070a0ad4718856b0ac215642b380830252025c14f8123131e09cc00c81a302ba34f20d1c3eb13761c9c4e38725138a0d740d1898112c60f2c2c08b8a82470a740918a98853f007c001849115290a6669783690df1068e1f581e10e39013e00f8b9d162a2a0c7338b34809303c40d18049005e2004041812f0fca238a024c1a30f9a03c40278801071e15841c2872700ae016402a805303ae0acc03b829f00922abc54f8a9107d609d43f9887f0b8a2692024c29900910a7e1c7838505662a64592829982321de2024cb75164a17bc02441a38f9a03c40278801071e15841c281a300ae016402a8053053e075c159807708d20a642ea861704ea123c5b045d5910e038c4b8446988d22aaa0d1c7cd034603c2234caa308462a7a14fcb2d1642108c59241a3847e00bc395838f0ad60e142ac8727010604bc094848905660ffc2ed86a70d7902ae592842d01562ca2091c56b0ac215642b382991e4d013e400801f0ad615842ac856700062c3458885eb024636040d1842d1612013c58d823f0c1a2be431c88190212387473c8ad88347159c2b5801f0ac2156458681231b022c442f5823f1029048e00f800308462c442f585d51032123c54a805303461f94091808b047e309457c41a380a6007c58880030ad615643fa848914c611a44cf40f18f9a007c406829f103a03c40018aff0d7a09442478825152903c600f81a30086094431f881b1a9e35dc0108a3b146e12340788a4a83472dd45cc8a4316ba04842f984250345207614f88010e561c942ff8c830d121aac40e8b7516ba12345ce481d903a007c39487270086269478882510c1208a4737898f10361a546a78e911505207600f882e853f007c40e8c830d560a7c417c00315fe123458a429f84e629ec5398a1d053e29ba40ec01f0c2e2074090882f16222e645818b60905f2074090801f04ea2c3457f84310bd63aa42ea48258e561c9c315c62b05621a9a40ec01f145609d4523480d8f9a203240acaf900921af46c38a948c2f185c5bc480d803e38ac12847e5803e20343f28b10901b09d41398a7e9003007c1c7837d050e320c2bc47f580522c023f8c0ab16111f9613b8a628fc709d435847cd8e561ca45ab47af8c06049a3d4c5db0e291e9e2538ce08f4b0ee42c98ea508e61cd23c3c28d0512022c696477b870e0de418646bf84e61afa061c0b7018502fe05f8cde816702cc0b4477597b22f7c2118bda8c0318044bc47738d6604da3b4c7b919ca30a23b1c35d1a1d1d7e16a87c88ea315dc21c8d890dbd1d3e07d871f87ae34a2382c3d716091bc661c829d19dd1b7e1cd821a86630b44198463b879a18ea356c3671ad11a5e1e78d168c9b031414344458b36111231dc36718c118761e4869501ca2dfa30dc75f0e61185e00f8275000515e61c78578815302a45be8497154501ce5b2807316a916e607d8b968b3f0f141b04579803e0a222b6c3cb19dd149e1d282770371147600f838f06fa0a22281c3b50a05139e1ec84e68a1f36241f1450d894216fa281c0c51a1113be06388a089cf1a8415c44e38cfa1db223dc41f0a9111e62c880c7038911be1dc81c4859b0b342cf44559a0206da1a8c2d706ce0f341a8445187820cb2224c80919d6158a222c4ab0b7d10f66bf85b8881b328427e8c6487c316ac28f43918b5614821a9c3cf1b4107fe2f981fe868309cc60d43278d2e1ec217ec5b10add0bde4d48e7a845f16cc0f842218ec612ba10fc0e314a1086e1e083e2838f1b540a68a888367197404c8abc83470114010874e82ef00bc3ed413384e6009423482791b2a2572095c2770d6104766d584f2822717bc2ea40b18752340c51140ab8ba21872054c48f091a2aca039c491153d01c621e84bc80d738ac222404b8c561a9a021cda3147610ac5aa401f808601ac20f8e2b00d6007c021823d0096) (ReplayFast.packedGroup 6 0x1b6e2d5841c804b021c01246b78aea32d42b146b1899214f429146ad87ae175a326c2070ed91906129802d049d18f61a48343072518e616e8ee68c6b07fc13a86b68c470ee4775461b850209ec1a54619802200340ce437b835a3a641bd46178782166c6de415d87a2096c15982310e4a0edc0ae8e99035a34ca0aec3b70e4a0f4412d837b1ada0572305c3970c1504d600f81348c2317ac74940758a7a01d20fec5b303f90cc61ec833088ef0f34356406d88ee01b2307c673112918360d48a7c8c170d7c3eb4609934e2c9a194c3970651180616f86d28be7096c709450f8a1e16f22f7c3b70d0e32422f6c0c915b5175e3928e108ab30ed432644578ab23c9217bc45714a1009601282f68b9b15fc5c544e3876e138a0fcc3a103f115e61cd857f036d15b636d86d90bb1158642789948ab31f4c673884f08dd14d61af8507873a224c39744fb8aea2bba274cb9b07c511be5288cd71dc911a62ba85bc88ab0ec4791442b8b2611ba14bc84f0f920a5c39d42f585a20bd21c4c9090c8231d2198c6a10e7d0cbe3118cfa85e72ef45dc8bc502363012177c3ab05e60bbc1c48ebe85df0bbc1e78a9d04b60eac516832f0662338c10880330ed60a8a198c32f079e0bbc12d8a9d0d5600d4151432f84b633fa179c25b05de0eac1e782f314e20dec1c942f384b60bcc191c20319c50bce1e782ef04b600c454e82f2861f297415c42ef87560e2c00f830d061e13c41774321803e0e3c2bc828705e71aac15142ef87560bbc1c5801f061e1ca439286ee85df0e2c00f8603061d0bb6009800d01a90b5650d81c8853f15fc0508b8a853b1a1c420427d84c63c6a13cc5f91a3d092610f87910f4d02ce2cb80b283fb13440c5852283e71c3438385e683472cbc0088d9681c31674070415d84b634a41598d090c020a1a0acc39b08aa1b7a09fc78b19d62d8c67e872e826b09f414183928247017c20b41138d92138437b40f1827e0c6c16a8783030902ce2b885bc81572d8c0ac829080eb16ac3fb406f806a26dc20186030e6901b6328806b811e1192027c4190bc21192025c04b189e123c662404b891a124461f404980b21eaa000c0010539001e2ba859b0c3500060368635000e007c12a8057009201ac03680011c5615ac2b083850ab2159c027804b1cd6174403785d5026a34f404181ef001e358a037c01f00ea2d9458a8a8316fa01bc0894075803e01d4001850714e501d600f856b0ac215642b38075091a360203ac507091a29ba025c06b0095013e02580571c56013c09481cd168d013e00f804f16ca2c542f78e6b1bee2a0c037c81b1a9e3a42027c01f0c7e206c0278d4f15fe3a447358a6e809f007c40d8d4f092e2a547488e6b14ad0126035800700da00040248057009e04d4756404f80ae38ac31a801f0ad60df42b085590716159c7128801005e0c3c2e88e6b00de1c74041812301e2077c094846900ea09cc0274075931a03bc4b9404b8e561c9c0254049800e01b431a804880d7001c0368635003e01ac12a406f89d21522035c06d000238ac037806b00ae14ac00f838f06fa0e1439287270ba239ac38e828700ea04a40ef82b90d161aac3f289a1134626944bb85750ad901d602b8eac80df015c1c7856b0e5215841c285590e4e159c2e686b3057204a473585d50a8e08a41128d3d0e2e07bc0e6852880d7015c1498e2b0c6a007c2b585610ab2159c0178e6b0106048c08686bf009f36042118002804f00bc1fe4001853a38ac14e806b0002159c2b5801f0ac215646c08027009e01bc37d851f13f901be14e80010ace007c2b087290e4e20e458d4027803e13d427c84fb163601bc56c4001800e01b414e804f003e1cac394837d0ac21c9c1c585670bde01d43018ea50bce0c34304862f0c7a147c40d8d4f0002276c4eb8201045a009c4e7870115a9000603685ef000e0a7402787290e5601d430185e70c1218f440f8d411032366440d8d4f0e4a007c1c5837d1d4a0c3437b84d70ace1584317851f0daa01ac39380ab0166186427c8001140227fc29a8d77045215d478989c10267210c093c84f0f7102ce59e82ed158902ae0558b5080eb01b42f78007053a01ac0278217003e1cac394837d0ac21c9c1c58567061e01d42ff85e70c1218bc31e851f103227f450289d91b321684116813310e2278c27c83c5066101d600f838b06fa001c187804f00ea2d245d582ef13b101d600f838b06fa001c187806d0bde0a74035804f00ea04cc078860f1bee00e440d88191042353c6cc8e0d04f221c40598a6b15be050470a40b385de175c5438af3149e01840a080190166020a03ac01f07160df4003830f009e09d42bc899680d7013c0368007003e15ac2b085590ace2c245a085ef00d62d646fb881b1a9e364c5648ea51726057471681fd004a0cbc6418275171901ae715829c809f001c036829d00d61b5400f85ed024e2c240ae8e2b16b2183c7468b59084618d403a801f1612013c0fe412780d61b5400f85ed0866109c2168e2b15fe068c51b8b5503e62d843598b650c160c8440d8d4f1e5d01ae03583230f5e2d3a035c2f3053e10ac213842d00d617cc1248603024e3cfa035c4270c1a049c301806b17611836395872916ce2d943018db48be710ac213801f0c1638ac5b38aff1d4a2b141908d571b251756015880488572e4c00f8b090bde)) (q (ReplayFast.packedGroup 6 0x2ce22fbc5b70e99179605c86f48bc716dc03888250e9915862ba85731285152626488351de914a6490835f122113ae1eb87e482df0ed40e2816f006e00ac6ad84bd05e5138e1da828c839f0ed40d4818b0322073c0e68f09068e36fc05c8b4a80e301c44ac404f809e15ba25ec9a31bf21792080c0370fd901c603885b702021d32256cf0b0c1d11160c881cd1e12104e6df8d8a82032914068859103ea16cc34388030202104c25684450a9229542b28790895b3c0c2e48e26888b07f46b34413948a07d408088030d0e03440c58d43051504064018725148a16442d981a90992058c275856f08c2117c7848d2b0dce104c3fb4071820215cc2ba89430b6e07d42fb81010ae615d44a185b703ea16cc03881d707ae26c2038c1a9088a16342db81f50b661324392856f020215cc0b183b503a6024c23285e10ce2097c55a8f0b0c4601c4082805f0fee14a4295853f0df612b42a588070ac22492080c44502c616dc0fa85b3076a06a42718193031606440e781cd1e1236fc05c80970ad604041c982e30bc616dc26484bd0a3e1064024843505e512f629f8d97097a0bca2fbc18b032606a42228163032236fc0e783b5039a3c2405c80970ad60e4c76489aa89c716dc0fa85b309c6075c1eb878311fd138e2db81f503a6111426485b309c617dc36587f70a52181429586fb1e2e26f2365c58d09920ed40d4805f020a024c2b78729003e00046e8840f1d9917de0b1858d099216cc1da81a904b603fc07e8a5d1a5636c40a5838b05ba17dc2ee85e103521634264838b0ade34ac38b86cb0a52208c02744e38b6e07d40e9844502c6163426485b3076a06a4392856f012611942f0867104be2ad4785862300e2041402f86050fad01c626485b314ba138c16e82b5047a357435e8e3500e214a2222c445100b15c42b9893c8deb032c78446c19c56361c68b46058a52181429045f78b6603f42fb8a5c8bcb39540b744458b6e1d3422285b703ea1b043eb44458b6e07d440285e5088a23ea2f2c5b70bca07d2302c52b0df611422f2c9ab0b92164c39285b30352179400b85f789a220aa2f2c9ab0b2616cc0d4867d0bca0e0412f825d08ca1b2437a89b9003217dc3028881107126e60658205051517961da81a905120a3410380b90dea179423286c8900b16dc3a686c184b60f5c2d981a90e4a164c4d586c10bae3b24170801709a21bd4402856e843b0e5c10e418581720612360c3b50352096c1e8898f0cfa138c31186050de917c6427844f09f638bc40086c10be233c40ab49b58406138a4d9c4650bca178438b49b18a9a23fa4d5c67d0c4523ee16188f0888b282422282c311f51116222878311f111162228809058633ac2b189008d6f166425086b693531b744a449a5845209424d1c015001a05ba4d0cc170222311a2eccd350bb1258e4b182b28e07183c2f3418581960062005c1850e06002a4cfc149175d06d60d5836904060b5c63b877b16262ccc0da429b872e0a6a367c39d13da3c921a5c34b0d9e32123e6cb7b1a3a1f324cbcb2b10a9264e1d081b88eb71d6c3e547678aea16fc68d87dc81c316743b380e09323169456b498f8e5235b20bdc1a9076a0344522839302f60a3a26ac4d5080126361eb81d68eff0f5c0d5867f075e096c3bf8c2b145a1474067876b153a0c3a352c25b07ae06ac39385b506621a8435283931a2e1b3c1a5871a9303096c1da83d703561dfc5168b0f0ed60ae4187815b153a0b642b38e7c92f31e14518836914c91fb60688ada893b12743f687b88a8f0fb42a3855692ef0fb45d9454d894e15324b9c5750b7e201c673821e92e33b3403444d5802213524b1c14712c515fe2ba857e92c701840ce495d8ed60ae2484c4a10b9b1a5476a457f8fba346c286432587961c8c0d38ce7109e0c943e445278b021e24421852714450a7612d829c887f15fc1e585cd087e3b4247bc0991715238e3c4880710860a4457e85be91470d9c177489599f230b2449c4cf14b120be4bd84c90b6a06c4417852291231c4419848878b422b5a438c3b5018a071241cc5b3175920de12f825d105517e605d80cd003117de2fc85f70c4520d620887f690471634264882290671d240fa4755896e1d52412c8250b16320c45048318b6213241ed8f0912f6075c71a882f8a5214fc6c348258b2613243758165104714fc27948218776143a07bc4d10316056c6fa40f381ee03cc00c481d88f207d240dc4f1100501be1dc859300de10ac01c8117080617fc31148199dca1244528481788be179a358c5ab0d6113f627e844e902b105420b85db001a0ffa406c62d062d20162ee846490030e7479247f78b6633623fac3ab1b711fce31680488fe3081c32482548fcb29740eb47d78f0623d2046c8a102ca0b5c1d8836902c20c3400f8817011a1f5c6168e068faf0b5c1b48161162600623bbc3691d090dde522846480d3096c1bb82dd051201a468445a987a2089415a8457070e0d742d4461d867a0cfc77b42f799ce213c17b454d8f06153430e41f98eee34740fc47cd8afa1112337c66f0bcd1ec6486835f12551ebe4ef8a0d0dba284a3d5c2b101162a3a3aac0c70772164c33d8ba9156e12243aa85651dee1e4621b85288f070f2425387798d2a0d823bbc57308891be61f582ee8def03ec15b46ef8e021142369c6d318ba15542b284891cfd) (ReplayFast.packedGroup 6 0x29d4215430f97ba238416088f4806f085401b803308550bd61278e7304a502f612d80bc8327064c388882e80a7014c43a42e3805e100a16fc70b0e260cda142c7170a4908ae2cc8cd4819f3434313850a817b08c416f8f2d0725014e029802b0c7216dc33f8d1904b621041d68289079e0fac05e81ef019e08ec11e830e819f014c015863904b616dc33f8841079e0eb468c80cf017a07bc52e8db10d2e34543b540538c72014c112802b0c72014c4cc825b075a0f3c4c786970d56344c3b54053805618e44cc8835079e096c1d683eb05de08ac0298dd30d2e315c06f8d6f101634641438135047a08ec722874909260a14292853f0e790a16202828512b21584124428593121e9c40387eb05ea261a029c22b0c7200ac1f582850d561abc68c80531b810a162db802b0c7208ac0f783cf075a0d4c355869b1a32096c113864d030a36c46da422b805618e40ed82e31ba603f411586790cda1ad41fa8d5f050a398a1fac3cf04b60eb46ad820514ba36c41fa85e68457096c1d6822a85c700ac0ed83ad0c72096c17186ab04550b8e01581db0b660eb431c899904b60f3c1f582ef097a13d42db835303ae062c24d838b05c6177c3a486ab0d661abc68c8289006608ec35684d71122107c29f84a71de6209431f8759103d22460158639075a096c35582891a3200cc1ff449b879e096c1d683930d56147216fc2df046625c219bc33709350bf639382fc822330dc0888c0e9103133c0b848358e8a00aa418c5df1a2120ae61b811517b520965f881151891208e38983568e2f133c38b47f1805e016404146cb881e1b2a3e8c25d012d016602a805919b11eee11686328c03133c3004187830e14823d5c0e311891cf673f8e628e6f39fc143463980561d1431c46f5894e268231cc9b112b102f606780bc837706140dd85e3831a18e205ec0bd01a2178a300c70b0c011a666f484f285db380417686988d6f14942678dcc8d5b165406a8dc71ac908ae68c822b05111a666d481968c6f1ca4339851c8c1f39a428f405380ba014c129460d803e398a187cd1504b6094c12a82b104520814187860f1b62179a2b4c569097917963c98ce70f1633ac4038f368bc707bc1f288388acf080c5308cfe8a9320ec6ea85248a2336c433944bd8ace37941c944ad8032061404b449b956a179a23dc3a3074225921bbc3a906ed111668e8b7a882703bc065437790a63ce442c432b805e116218fc2b7047a1af20cac195031a058a12fc25f15d10c662c78ec285eb166422e84a109350b3e2d8889084f3096c356422b80663722070c4ab01c10846404880f0eca1b3a107c3c110b63b2a103c1ad14d1073e267867283970d7c17a402b8056396a0b1c413017a00620adcc99063e32a2087ce2b193100ae01588748203037c065c59d039501be1708ee6805701bc3a0802a80e319546ff402b8b6e07d41da806f0b6200ac1ed807103521c9c264858d0ade058c0658101012620c423287110bba2ad46f58ee310460ffa080c7f707b60ed40d888390bca097414640cb80de00ac03881a90e4e16c4264858d0ade058c256846107da20c4610871103e60dbc3f84071835201bc39385b1099216342b781630b6e1fbc53688a103ea02e42a483770a7e17741ff402b8b6e07d403787f707b60404015892b00e2282429585b10e4e0ed40d48599094e1e9c40387eb18a6096c68486a10662139c1c980cb0bca2bb406f8a5d1dc607042688e210a42116c78f4101925616dc0fa898118a501c62f98a45005614ac03785b703ea01c425e810f036204040e7407183ea0f6c33f8a4501a21c9c54b815b088a06c403885250e0e1c3410741b58f6224720bdc195031a0062015c5b703ea06d4015806f0f620d742d883b50fee24745768711172e064c103402b836a1bcc03783db0b621c9c39b85b70fee00ac18c8aed0e222e5c0c986990d3a1acc35786a11bf2129c0bd8cb1195e32a4655847b0c6d00ae037892b0b6200ac1988c52805701bc0da836f12560f6c39383b503521bec01584a70a96201c3dd82c30e7a23fc12d8d170726085c167832b13ce27a44e986b713dd081e3e88357070e1eac146417b876a05bc0c2860d0456133c10385e682df0a2c14682391ae9043e4bd86b30b620cc42c880d1148a05bc25e818b036100ae386870707b61c9c0688a450be605ec25e825d036220e4288802b021d083e0d485e31432287a0dac06f041e0ed40da420f80de1fdc4c080f707b616c41da8a6504f225ec34c869d0d5e083c37a8184841f0a34145825d0422083c2f38f091b7e20e42678eec84f301bc4c08a650fee03dc1ed85b70e7a209405c80cb0bca061441c81bb1336017c13c48258e1a1c1c39383b5035228640f98a1f04be29220bdc67302f51ff64ea89f90dba27d237ac99b146109e63fb85b10dea1ff44bc82791e0d1fde336867903e61aac4bd47e58cfe2b8a037c06f10e91f5e1e08807155a203a3cfc4a110d915262c680f714da22842f2854903091e462aa8d708f07196c2f346f58c9628c2373c3870f3d1a1616b835a8ce71a1433985e68827104c00c428f8e16179a038ca4502b60a3a037c5b703ea01c407b806f0fde29142fb88031a861fb2147ca97148a03441da81a900be36fc302867f051d178e52280d114e101be2fb85e300dd1b2e38986328ce301bc2fb4605803e))) (q (q (ReplayFast.packedGroup 6 0x22c44938155120918a63148e2b056d1d66006810a81471d6405180a111511d6642e80a710c11d5e0f388b0827704ec055473d83c2232a367c3c110b63b94367879315411c964a8895b0b46247a376c5751c5d102e45081251de11026204840b0eb51b9e53a81c481730f4c1da81ab04b602e2333c36916bd18e672388a08b3f16d419886a101f61bdc1a781b0813b027424c45958d421d3a2acc02b129d147616b836918150dee39383d9153a096c1d784e71b4a03d41bd8e990cce394a09ec4a10279130e1308712813b102c20484c3013913661c38379062102f616b836902c230b422540b98172263c33c8ecd0ed62c8a05cc25b07a60ed40d48d090512147405c80bd07260acc07f806888db201c404884f19d6110c44487dd113901e603c8136841b09841bc858d038a156407c8d2a805700ac4a041c383861a22015c02b0c72083217ec86908da24b2106c02b041a0bf41ccc2c510e90bf6015805311d5083649583990056014c10681db0b320bf2106c8e103b6083217ec7490e7908362cc84d910121e2c43088a916f61d24476402b89420e6401583d701f62e7c0c8818b03b2077c5cb85b7041a05d42b982fd0b2a166426c88090f1617c22cac25b1a523a64159868b19fe085c76a89110652248217ec573125e244c45885990b3e136434588091a521e2c25788e0841b16cc198870d0e0e1a8416787450e820f5c0d580fb0e0a06c40ec8675070e0de41318e5d0a2e3c242328649041a01f417e82550b2a0dbc0b38eb8897f12fc2a8435189260a9c1a8407180e21bb423246ad810204da209ce9908250e6646a83990b3a1d0435680530c721b9a356c3990e82167435684a10dcf23ac3b389568d5b00ac2d883310e1a1c1c3a285b70dce07c22f8c8eb095e22f21ccc72504d625642f8802b0e4a12843ab859d0ae616fc40386ad12560e643eb891c8eaf23ac3618413013215cc2ce84a10b7e2024495878b1da222f22f8c9590e4a15cc25084f5079616742df8807101e1d944048ceb06c224ac2f889568e4b1c943a480530b3a1d5c43c895b11de12ac3b3475780a616742b988eb0c721d9c12488768e4b00ac3a4859d0e4a13644ad880919d61f7447783ad03ca285446047258b3a1c940f284a10e7b15cc2df876710123a7c45f472591d60f3c2ce825b158e201c26c47178d3e3142389c3d11b7108d611a82b68ddb098c15a423381ea03e400c42318e4a06a41dc83d105ae0e4c1308c33046608c47828a750eed1b9e76685028ab30f4415b8675046234aa1b8c371060e1562361c0c508251ab64278ce7044a11ba34bcac706ea285232cc3a90ae6238a2ddc4a10b75126e03e82508057126c47c802b00a6126c43682c111c900ae24d88f90cb200ac24d87451289196601581df09361962348c695094a0d8232cc769119d18e6255879e8937128424d461b8b32347426c46159c563a52302c8d70fba230a24dc57300561d1447f849b12b117362e6846484271bb40b38212830f061c28f45cd8cb20e4a29fc59909b1088e11189368a1f30a447f44ad9b7e12b2286c1ad1c4113a600f861a89b315cc286422b894208aa183c3070c0912f61d786e6816714b40594493879a1fd223dc39708f5104e1db8d20880b014c4a743db887637ea1c2c25b05a50c8602d8614863b0db437941138c06044a174c38506410b561cd84e8851b0efc16a40f1876e2d4a052c575073a143a015c941094200ac47f409d8522288c052809d0cbe19843ad402b851a03c401582e9063a15cc3b48944863b03c4146802b07b60ba646788d9052b15cc48440f191fe1d0418e828d09ea0a542b080f112850a56146831d0ae60f6a078c3bf0b3a16fc4038ce70392203c3b2880919d6393c07581a70e420e743978801052a1f3c36182e901e10f6e0778e4e863b00ac46a42f1840623a2146c8f5005624944658573027b0f1c20940c183b225aa015c94101820a3401588db080a2402015c0c112560a3401582bf0586076443040c192560a3425e802b8056030418e83da818300ac27a82f10ae622ac4818901034a166422e87231daa25fc286868d0d22201c40485510f1633ac36285c31c5e2bbc09e866109b20302178c3bd0ae61664484850d12b62304404880f073a1e2c67587650b863b447178aef07c6053404c865d0daa0bc43d18910805700ac05a83db91b622ac1108900816b0afc475402b8ae6166428688070fd6124c4078765005602d43fb8957123a0e7467a8ae30f610a363a0892b051a12f40ec83db11f2251415f854d11150f6e1ed828d03b212f4285c92b17ba218a1edc28d03b212f43a0892b0ae6242443c82c111dd0a363a0892b051a23e445a89450aee1732146c74112560f6c146802a87b715cc18e85990a1a20243c588db095e22aa18ec57312120afc477428d876e15cc3a0892b0b3214344038809101e1e2c3b2867d07b622ac48181a50736170c7688723078225fc1f180990df60d7414682570f920b9c18e88f1161623ca1edc67d0ae6166428688090f160edc48488c10b863b440a6809905160a3410283870702097441c8f091dce03ca060c7570f9502d61ed80c1016a049441c44938b662bb45cb868b092512f60ec802a89370f243bc446388c621a221ec43d0f71124e06f822a88c70b0447044058b321d9a1fac463178d0d4e4ce89be866f) (ReplayFast.packedGroup 6 0x16dc4a7802b03ee02ee1eb80f7152e297466e8838814b029412f859711fe03042f083cd05ae0d9c23b80bb0e92079446a83c701c2135c0bc838112ae256445e89410f4219620bcc8071012339c3d0878b03922144460895b02fa05e405540e184fe201c3d0895881770d9c16b83cd09ea1d2446a8509100e09fc07080bb070311e41c040e18ac221d407089408a13339c3d08a9310f1039607285088bc3097c06084770b47235448e85a312b111de3a280a488d3129c43b43818b2e13d44bb85bc859b165c2df857512ad09fe059859709ea220c2de8575129502ee3f7874506ce0b5c1d581a91142059433280bb1cc2007c2498e5704fe099c2f08eb508ee08f423e86bc814b24ac12f88ff018216dc46a80a5059a13d444183bd129225642b886f0814b030447f825f125616dc05282cd83e216dc31c80b4814b23541de859709ea220c3a083810aea11a4052880906ba0afc67588eb1c5e2bbc32e86d505990e0627a8883129615c41c045e59226168c497456d876220722a3c9170b46251212fc8ff04be12f43a2876912b113ee6c885e6897b030446a425f897a23fc060825f11a604f62b9813c84bf12f412f893e89df20ec0c3409b875216744138e810b7a347404d44bd84be00aa1b1c3a90bc9097e4a7892b11fe03042db83630e9a030447f892b04be02d223cc5750aee22fa228c5750ae2252a1b1c5b706c6118c05a438181de30e21b1c0530ad9097e202825f1c710c2e1c08375193a101212fc5b10e4e0ec423c80c7096e06a412f867f193a17b454084bd03e60e0418586d3143e1a7439f426f82e607c20abc3bf073a16740d385750e4214b405980a51d02201c404817f02f233ac1b184fb0dda1f0c36b826f0ebd04ee1df839d0b3a15d4234800708a233bc40487d70cc633ac0ab86d709f5026e023813b036d002e1d28f0f013606dc011800a82e713bc0fa40c191fe151c0ef8173018224122a3c1730182151c3a289048a8f05cc3058864829b20242c4878b19d62d8c14888111446053404c86d50cba151c24444f78b2e15d42df88090f1622f45bd89408417082c75e417382e61d14060892a82e703040b984f703be076445844f782e6030427b892f0a9a21a227bc1db11791116380889a82e705cc060844485831174160444583be24aa160c7b709ee12620b9c0c102e60b043a48868858305cc2a68749125d05ce0b982c10d0621e2160c5770a9a1e9c4a2844512b505ce2bb82c110f20f2434a87b910a621643c58ceb0fd221dc1d4872f075216642bb817306c221bc25283ed10d50b062bb82c10a9a1e9c40488ef125e256c33f836d1df91a0e43a89570f9a2502314c52d12990bc64a78597112e3c0443b40c181822432175c4e50bd90a561d9862882bf381c0af81490ef9030647f82eb052a1d0406040f387e203ca060c0b503b21a0c060894112ae22f42cc84a10b7e0bc4404468381921f9233ec1891c0d0a561758683016a256433e8295128119f633e80c915c51a0e1ef85f68c531bac5d4460b8a9a24422ebc0291bd916ee4d7809f12dd164e2dd84ae84e33c442b340b18b021c8429380b104e22e2a1b9c26f06e515e632e8aa48acf35ac1fb88168a17016c3fd803e89532fc474b842717c5128e01c83fe893b003c3ac4481828236da231c58f08c617b41018687076e327412e80c91a12200c40d89a31d4a042c150446390e207c21d1c1ab0bae0e8c12e8f088747052c07981d68733189c2f342fd8c52106214fc0c3053d0a8604084b3026d0a7e24483f908c200620a8c6e31125002e0a8800a84d31a0418c40378772164c76f803684b31ae43598ec304c61c12072c0e50f55071e380891c83670ea41d388a8814f0e8c1d488ac811302243a589548113255405382a1125602244a040a18b0613ca044c1b3038e096404483c104b621d413488d5123a077445e80a1053e2af43d8865d064509a61e0825b1bbe0b4c34580df170502261e0839d0afa096c1348b1710ea247425180e308ba2ac45bf8aef1c5e1a3432e8089064624320e3c74712ad06ce0f088d50e8e1d0c0f3895712b20f0412d8b17117a06cc0da88010fa61a5c3ea41b3838e06cc19142a19282255415082fd10d223d43a1849d125d0bf639e874305ef1a0c497413f875204fa150c2a105d723fc161887485432554053825905421de20e3cae3038e19741ae80b0838f080c67f8567038e1dea150c3c10e46079c3a381a712ae15f41ce88ff117a120417b872f0e620a442bc865d01322b8c48686cf10b60bac3e98ee50f92339c1508a5085ef0bdc3c442598e862562053c95504b20bf449288e5014e0b1443642fd87322384053874705f90e664758399014f250405388e10e8e24b41108756814f029c47544158eee1052053c1e7014d10fe257878907821d8c25440a788c607843a380a7044222f2053c3c1117e235c25780a7095210fc3c4835d1a1e247a231c743118212bc3c7884d0e8e1f744ad425984b2142c231856d857e0b0c43042598ada255412c81e10e86182c46d822103ce22aa305c8eb057e232c49787dd05ee210a12cc25912a915b649288e5057e23e212cc747125a23b415f890081130e74149835f043a115c3e9821719ce0c943058a5101121bfc12c856c8f47258c2eb477983c22352341c76911e919361db86830c991dde09186288eb7)) (q (ReplayFast.packedGroup 6 0x82403e83311996289423286cd0c3e269203ec74d0e32162c75d86b5134a19a2026c71703620132025c02901c213d417280a50b6e012c0fb80fb04be1c5c026c74d0e32162c75d8668809700a400d80e109ea0b9405283d703be1d143a483eb0e320bbc75d804b039a023470382cd14ba202418987e719d61b5402688b51022250a026c0a301b9012e1d58717009a067415982b9044e1dac3f0821307e6020a019c5f1128100a600d80e109ea0b9405285b70a86220c04f871d009626041d881d903a203f407f81d5039a29d404680290e820cc45128d1f00660c541048dd91be500ce1eb81ab070e0d2c16d402981fe03f41d889810e3a13d41eb81ab0e9a1c6419b8dd9005200cc03e828504a20a9c1148a2d0cd20be203ec4f50d760cbc03e41d189ea0f5c38b86710b6a1a8419881b10e1e0adc33a8d4b0c323b0411c8f1482cf098c15c404b813e038427a88830b6e150c00d859705ca02941eb896703ee03ec12f87170e9a1c644a0804b02ce07440eb85530942117412c8cd318d22dac5b784ff1cc907464da83b301f61c5c1eb81ab0bc2269c2358c3301b63c1418a8239048a1dcc15b416781c213d417280a504be1c6407d88830b6e150c1eb800d0c32075c20e85530942096403eccd318d2140465b404b85ca029407084f504be1c6407d8717110616dc2a183d7009601f40eb855309420964306407d87660f5c2f0846b0c15012e07084f505ca029412f871901f61c5c44185b70a86003430c807d0412095420e86af0d76012c306415b8d3e08d204fc01b01c20b9405281df03b61d143a483eb04fe0bbc046809f10da11b443c409f84fe20243c584f70b750236253879e8037006c04f808d01c213d417280a50b6e056c00d809f0cfa0b5c17280a503560fac64582e5014a0fb4000849304c20fe400c409f80360b9405280e109ea16dc0b3809f03ee2a5c45081d114ba0c84703416787ae1d141f587191d7608040e68e0714ba059c10982090ed61dec15a82291e2213ea100c3ab0e2e067415982b90d360fdc6da419d870e082c72e415b83ee027e07d8364809b0eac3578bff056e0e1c13186250bfa179a00dc2e5014a067407f80fd01c213d42db83d70356073400d83b1152e076c6f98a4d0e3a30cc72c8311054e0134342847d013e1d3438486770bf61af204fc7410cf62ea463e86bc809b0b94052819d07ae03fc07e801b152e16dc0ed871d1cb20a9c0d583b1149a30cc1888a5d039a29d40a584d31be616440ea80fb01c213d4026809f0e9a0cc438d861f08fa121c35e409f8e8219ec5d48ec30e320c0c32286330d7a09442208414809b2a5c5268a7507623b0453c87331e0a191435e84b105e9006e0ce81cd05ca029407d80e109ea06ac2db81f707d6006c16b83511bc601443cc401b85ca02940ce80fb0b6e07dc1f5874907560f7c0e680e10efe0f5c0d5801b040201341538229145a3c4435e8d9116ad01362cb84f5110625b42de880905ca029415a8387009a129c43e844d05e1013627a8597110625b42de88090b6e150c6348cd102b632640268e9d013e22ba100c0ff01f60f5c0d586af05560ac451682f5033f0fbc3b5401b85ca02941eb80e10efe067407d80ff039a16dc0fb83ab0e8a1d241f584f50e32165c441896d0b7a20241ef854303560a4c25886b90d761acc20a82f50a120a9c11d8229010617545168d91033e0e2400d85e70daa17a4100879b0f660b2c1638f0109cd067607084f50b6e0b94052831f033a05f412f81df0e990c7e17280a501c213d42db81d187620f5c0ed81d103621d345d486e90dc609363b582b90e2e39720e8c1db0e3a337454b859107620f5c0d581d1185a1784619824d06220adc0308a75003207140a4856f00da1af418f824106190c46350869f0d560c643a6424d99ba2a5c2c883b10d660adc0308a75049a00620cec2e5014a1dfc07083d70b6e07dc3a283eb033a075c2a9855f062234e427a85970b6e07dc3a4847711060fac2a18719094e183223bc88312da16f44048ceb0f1621f423b80990912197451182f08c1b13d46238ca918d2334c0238501196e204c20a8c99083e192c4168ccc86230b9405285b703ee0fac1d584b10d761acc5ff83870e1e139412a85d506190676070859709ea220c2db81f70e9225b42de880919d60fac17280a50756150c3bf83d7033a0dac2f08619134e11ac06983110daa1bd443e881110ed0bc6178888c833b038427a85b703ee0fac1d582e5014a12c435982b700c20dac0ce84e515ed11c654b8e58849b07140a48470831f0da469c4189844a0b4c0c783690312098400c8209049a1dea16dc38705b61a8c15a436b86da0eac16b836b044a0b4c15b826117a22252305c3d7035630cc78283108bc30e1c4b140e181c2253a273cceb0f16139a04fc78b013e11344d7450986da0eac306828481c303840ef81db00a60f32273c5bb1e26257a23bc2911e1e2232142c0ff01fa0f5c0d58255050a094a1e6c87511d63bfc45e4285854e08247294179850a1482070c55905ca029407080fb0b6e12dc0bc836582fa1d3412fc0fb0b6a167c27386a1066206c41c38379056e0d943178d4b062a08e4188417d896e0ecc33d8ba90dd21b8c3b5827d056e1af43128f0482f303ec1eb8b9f0322062c06180f7026e01f441c40f784c2362a070c2e5014a) (ReplayFast.packedGroup 6 0x3b407485510eba13fc36284c6851b0f243918296850b1b246e541658e02059200dc52d0035056e2c0815a84ff00ac494427d8b120a7a0b5c3d11dd103e60b5835280cf03e4033408d811a022213cc1ab04f109be2b08088814b0b94052426d876a29140e2858d0e6d09a619d82de84c70df417442599832000a11ac3a10ae2055406e4231846209dc60642318682323206ec59d01ba16f2113c59d0ae6164a111c59d12e5084e22480b284033b9434585a881630eec05840cb87961c8c2bb81a506c216fc06588071012125425f813e83e71e243c581f31df5063e2bb81a50b7e2024407878b0eca170c0c78ed083eb0f2434841f399ce213c40c41d18c3612ba0e3c3c701de129406541a98f120676673884f09fa33ca058c39b05a202c204dc35f0135063e1cf8723078209b410d41898b2e0b02058c35f016105fe221878d043905f6298892882e7397432d4165932e110a0adc3a90f1633ac26d81b682af113c679846f0df61852071c4a701c6032a04dc17f051901e602d8c7e806706bc261401b8ae202cc26084dc8017002c17280a50276006c2db8033114607c41e8825b03520dc2019c13b00160ebc17280a504b6006c2db803302b632741bd802b0ac2262c0b286390a06197403c81c704261c94309839d0e62210c4258ce7109e1fa42e085bd1c3e113c04d40798056234c465807902ad05962db803304b1056e019800b05ca029409d801b0d8638e20abc8d90dde232209dc01b0b6e07d4019c00b05ca1be4052400b801600cc3a0859911d625042bf89568067002c015801b131600cc17280a511d604ec0ad88d5128225644ab82210fba1d9c25588bd1086055c43a415b8036168c00585588277002c475803300360b940528749125604ec28e88d51282256421f88bc8277002c01987490056006c17280a50b6e1c640cd8ebb1c0e04ec0f84157909e339c1e88ac708de0aa4205413b91421d242c581f50cd202fc092815a8067002c01582e5014a00cc35088050036220c09d815702ca24ac61c80df1de1059600d800b006604ec0158599100a220c2de880919d6201c673874104021ffc4a74157801600ac441874904d104ee0158599100a220c2de880919d61d040e84033801600ac00d898b100a0b94052888302ae24ac2de880719ce00cc46c8953077e30e474087ff01be05d40c789208067002c17280a5003600ac441813b02ae24ac0198805078223540b2823119de0cb44138acf1d01059601582270ae60cb4014c029129d055e005802b1106006c3a4813a8067002c015801b131603842de88090f1600ca04dc62912a501e6468852d11a5002e005807912ee01e417280a507ee026c4ac86a10b6235f4383870d03e63974574409b801614ac03c85b70036055c0b9892b113e026a0abc74500f20a54005852b12ae23ac4ac83a712ee026e14a89570aea006c46a85890992026c675813f0e5e22f436a816509e5026e2ce88530f2620247728a51092216fa03cc00b05ca02944418223096201e435085b11afa1c1c3868f1110521af432381f280f3002c0ab809b08a2006c46a822305ca02942db8959046a07c407a856d018e29d407c807882af002c04d8451003623542ce82e5014a1d144ac823503ca25244ab88bd06c606cc1bb8cf314a2113c772817501be1bec345849117fe18ec2df8257123a0c94403409b844612c417280a507662ea433d81890dc61dac13e86431e09002e2db800b003609bc3a285b70016006c137815700160a540be819d052a135c172895712b215d404d826303ca22f20bec2e5014a05f42ba8d4512b505f61b382d705ca02941d5859d0b7a201c4048d0f19d6256c4778f13089a1b5433288c082af006c46a400b80360b940be800b11aa09a44958949129e255c0ab88ea84d3006c3a2813b88a223544c581a712b21c8c1e58cef065a3a0441384951cca13fc4a7400b82fa114400d82e5014a002c3a282cf11aa069c2ce81c70b7a3a04404880f19d61d94495895711d62474390839d10021bb418d8372801713d40be801b11aa2564005892b1292255c09d88ea8017006c46a895900160794131c3cb0bea21d2005c74512b205f423c801b05ca029446a859d0b7a20243c58807109e339c1e784f519e629442278175008e1bec31d800b16ee082e45e83a511d5002e45789190016237a0bec2e5014a1d2400d85b7041615b40be801b04bf16dc419420b8e92082a12cc01b03e105f607a817d01f229d211ac24910e906761e5819c844f00ac2a3893e84271794494420b803638e2100c91711be1f7448f41d18c0a233a0e3c3bf0786244a03cc4b300f103d613080f508c202dc04b419d878624820c4c5db0bba09a2033c077044e019a070c5770ae622d206eca11101102f611d81368147096c20d8322813f0e1c1bc802c80fb1094660405197fa2f342808be4809b1554707402d805a3a1a025c0fb07ae2e7c0c8818b1072030c07b4029838e256200dc01b05ca02940d585b700520ec40ed871d0e26098405e402980360b5c17280a5005203ec0c48369089500a600d82d701c213d40d582e5014a16dc0fb83eb005207341a88de300a218ea014c5b703ee0fac00d82d701c213d417280a506d6112a00dc01b01c213d417280a507ae06ac2db8029009626040ed858d1142076438e8609009a03f40ea8dd91c16)))) (q (q (q (ReplayFast.packedGroup 6 0x3b401b892b03b602e205ac0b312ad023601b808d020203b401b80b51256076c25380b98446235205ac0b301da008c49681db1a8a235a046c02307a202cc076859b006e043412d85f3017209bc04685bf100e2b1c46a40b3816a008c01b829d020202ca05ac0b301da002c015894f016a02f6486817f123902d607680b3006e0f0401189410ae612ac162836111d61a2c6ef40b38e9224aa01bc03710ea07942db801b0e9900de01b80b3010e002c053890b01c603ea059c0e7006f21d404380e305ca008c04380b3006e031c2db80fb0cf623ac44185430461008e01188fe814b351c35e402381da153401180a503be21d2058c8bf19ee252a011c0ed0a9a008c00d872d0bed008e05280c101da02c407880230b36049c43a80a7117a15dc05e84390b7e02d424f83ed061604cc0fa89388267032433f8d6b0aca0fe455b83ed103617bc5d983870745049e09380ed014a03043dc88530f1633dc4a44127816222f2078c2e510d222c43dc80870aee214c0fa878b12463c641f6875a8047006c0118874817b06941cb83c9100e2024407878b0eca3c6414683e2816303b42a680a503b6029405e81d9080a02c205ec0a710e902c643082bf10d1029607888c5016203c405e80a5024e04cc46b85750312021a099c0870266229c2bb818983ea0fb4466413381c6021a093c8c711a2049c46b81330ac5049e46888c70312229c67b81270f11062604380a701f6234a05ec0bd01e303c447f415d8036230207dc4b7018e19ec1dc842b1752268c01c8f030b921f7c713875481c712dc063867b08560fb43d28d6a816302c446280e30a9a02c405e40e390be02c612f80f110c602c41e589010aea038a058c0b101e31da4076c01b12b102f600d88d88163240c00dc00b0035014e16288dc803724343a089570aea006c076805303b202c446a80f1129e02f44a489a90ac614d4421891d19ce0b3c28740bd810e076446a80bd0be623fa05ec0bd010d03c60538053803603b41da874500a621d449580f10d4a314a076c9570aea03ec04380b1014e253c45e8d9d12920fb449b8599094a16fc10880ed11aa0eec0c9891c81631d14495401b8e8a02c44ab857502ba021c063892b11d6062425b801b129e16c41678331123a1c1c38685351e22159c4d4418992560afc47f415d8e8a0536495887502030b1447540f18e8a09aa058c8bd0e8a069407889571b3a03ec053892b11d60404058891c827b24ac09dc0b511fd04064a48193129d03ee3a28e5a81e31d1471c40eb9e2212c424440e782762192070c4871b1502ce0648687076e3422053c0a7010e006c0f28749096e02cc00d874912ad02ce10984f5010e16dc45e8949029a0e02053c00b1219006e005801b1219026e17b88ca803724ac00d80a70e82165c04383970166031c07088ff07b21a844ab82131292235404d891d041a3b82070c0870036029c3a089570aea084c4a488d5017b071c75840b3810e22f44ab8213129223541088380814f16dc3a6801b001613d404385b70cf6118c47580a7018e188c01b842b09da13c44418230814f16dc0f8801b803603ec05386a10b3e06c437b8175042e2474194892a814f021c00d80a711d6076449588bd12b215dc2cb84f5010e0f040c784a5126e0fb444189490b7a33bc260880909161eda053c0fb07ae12dc12d80c90bda02f4159401b83b2006c47f892b010e1d0414b80b30702252200dc1d911fe24ac05a85b712b21d34043858f01e21b5400d88bd129215dc0fa8eb0810f008c3a280e08047156407081e501c2029c0808023079e1674043894112b2096c56389570cb222f2053c00b121a03840f281010046002c137859d11fe25044ac8957117a029c32c8ce7109e06745288ee5089e001c06e80eb01ce1a4c34786fd0cc21762080c74901c1021e4a08959117a23ac04385f081c324ac4a080e1027a1a840ae80230b3a255c08088eb053e1d9a080c15d04de038409e83d900460efc694829f020104f64a08023027a23fa0aec74101c32564495894101c2002c015818902ba242a0c4c02300560e5c0ae853f100e1f5c427820112350576011829f0ae60f2c391859d034e16fc182880719ce06742e084ff08ba3992070c02301c2251409e890281c3008c04ec76911fd021e0d48226804723540ef88d503b216dc0f8800b0312243407d8023010e1a842cf874103621bdc1608175042e0ca446f88af122e088448f40878046074407d829f010e166407085bf10121e2c47584af031e2512043c02b1172230413c817f0d163bc4457402380561d3c2ca85990d16057423d8023124a09fc458892f125a128429f845d0cb220243db87eb0f1633ac262809c8047038413c80230942251430b8942804700ac2cc85bf1daa201c404894512a6256c3f5878b19d6117411581b9036e1cc44088499010e008c0a7865f0cc21b64204427981c2230414a8ed482bb0f5c07d825b0566204c0d5827902ba1934033895d05c2104a0c4c18909790b0649288e11162088449641d1924a23840e888b08313062414f88ff0b3203842df892b052f0a5c45e4189853e1d040c4429f8942250214bc3bd01da255a0c4c02b11fe253c4ac80e1031222f20aec25b02ba1e8a14ac4a1116906262cc89410d2a10f43dc885310ae1d840c4428d85ce0a32076c3a11012221440740e9892a) (ReplayFast.packedGroup 6 0x5d4069846104c20acc1208087008614120bac03505e5059e22c820c82ab17cc044413f87621b9a098c3e507d20e4a074c431084a328a073c5890b020ea43c58ceb027e06e451185650af1038e07180e702aa03a2043c211010e04c40fc80b282630cf4120823f010e11640ba81650a2a146c0308211047208dc09881c91c0234bc0cb801702ce079c0f5836f038204dc60082ad054e394c17f8ced0d7a05c461141c19cee036c3e089b700da13846764167867a01840e48d2f0262090411f808708b205d40b285150a36059c73b83eb03da11541b74167848208fc043845902ca072419e8061032e35bc69781310a36084411c823703821dbc00b85871e46081c1ba816683830bb40e080d7037e081c036876c83930cf40b28087047e090422c851b0a2a05d4098808907e2161473b81710f8a3c22098c33d048208fc043845902ea059428a851b00c2084411b808907e239dc098818b1e12297407b4131867a05d403082371a6234bc0cb81310b2207141f383b106dd04c60988d6f05e6032a098c131054105d60d58e01107d059e232865502cd04c615381f107ce3b1c1c94087847e09040fa8086817b0ffc17d83fc810f38ac0118165010e02f419e823f03b20d740f0813100ea07340f18915127621ac4998923078a0bcc2bd88f68263076410b817506ba1bec0e481310f7a215449d83c50e71072619e8914810f0cf403081d902ca085c0ba82010df607244c1808713c907261ae81310f7e1e5446683c30b4e072205ec33d00c2084411c81d902ca084c70081970402005c05e88b303d20dbc6ae8f148427008c0ee88b2842308fc0b2824119d218c4106c07d126d08060cb81490a3e16ac05e41f987de02220face2b00f907ce0f0802282cb204c0b281d98e86008a0b2c241047e11640ec833d042e05d41ae8935122a059449d41df87b23b720ecc241047e01f20e8c7db0c06389c270845f07fd071e25b8088836f0f5c12641b189721ab20d4c05f1aa5069e48689490dba255a0c0c3d7107105fe04a839282fb2f540918bc080fb05f40bf807d03022f920d2cd3b083106762ef87a8832707ac011418f9af624c20c4c57d0a0d0616340866e830305fc2118bf682ff05f403e842d08422f9a03ec431085e01f20bec4a91d2e10cc2148cb882bb10945544159992e326c2808c6281f739fc18a85ff01f5055e1c6883682a7145c4d9856e829f0c1c0c04133816615ba093c38b003e0c3207dc039080503c62298d9a800f001c3d740ed800e14ea074c0071419039e00389de81c7001c45d40dd800e26b2065c00710e5030600389ca817b001c50140b98c4e1f1c2f186a30e2902d63b58e5d057102ce394872b0bcd0226003808881630dd464440a78cfe360a046c5a10e4606942c0852719ce213c6798a51089e3b9427f84950aa1021e5a18cf280a7001c4fb404b905604640908bc280570ed46df8185050d008e003895480371114452400b9132001e005890d000e023405a801b005603b42cd80870a560fb42c480230aee012c264813f10a61e4c3ea88090b7e055c25288cd0b72077c48a821d1245012e2cd80870a560fb42c480a7074215dc49a84a50b7e032c404880f11a627b43b281df043605f2015c0b5003636744a4401b816a02340298007010e029c2bb81a50046006c4ad89510b3600ac26b80b11e32054c0a783ed07f224e402584a511ae02f42df40b18036256c2cd857700461e2c0f987d511ae16e40ef891f043a24b2015c023010e029c4a8801b12b6166c015894b016214cc0f9893911ae0fc4025408d800e02d407680b30172101404640b989ea25dc44140b390ea07e44a040538e92014a046c02b0799014e076892b07820e5c04680870b1e014c2cd8723000e06d410d87d30faa1f64427878b0fd2265405384b70cf602d40d285771716056467b85bf0132053c244845b094a154436287ad0ff214e2029c053011a021c0118007005616dc05c897680a70234003802b004616dc05c8882800f008c00380c101ba014c391859b016a06942bb83a10b7a201c07180b301ce0f141688cef0f921a2c12b870511a902ce2cd85770b7a202405989ed0ea224aa071c74901c5039e0ef88c881c702d42bb80530b3616f440787650182038c10e892a81c7244c0da875080a7001c06080dd00a60e842bb801b124223640ef8599125e14a441040dd81da02d42ce81a70aee0e8411a80dd0b7a054c0a780bd817a201a060c023000e03b42cd80b5034a15dc2de880710121e2c67b8f1902a6053c05e88d5014e16e44a740bd909e339c3918a5119e63b94074844e817316e40f840b3925a247c1af8750800f02cc04680b5074215dc011895701da166c00385bd0cba20243c58993013221d468c8f0111d502d601588bc81671d24046c02b1cb5014e015815c806f03f466e402b804600dc005808d0166241401585f300a502ce059800b011a243c2ba80ed006e076c12488c6811b03b401b8023011a02d405c8575005617cc253859b0b7e0b14407829b11bd00ae07680b5011a002c01580bd129d02e60598037021a11a405a80ed0b360234059891f043a1f4c4278ecb0df600dc0bf839706be2b5c34587d90fd2339c4a7802b05a20f0439180230b7e152c2a784510a561f2426483ed04ae087c46b83d70b6638d428f8e2b057902d601b84a7016a)) (q (ReplayFast.packedGroup 6 0x291409a83ad0f8a161406580f303e103a601d8607003e050423f80910c7a0c1c76c821481a720fc03280190466024c06580cd0add01860308088814b0a0c31e406f855a0d2441d4061807620fc31880491c5610d405282f30472019411e806f0b2201843c2813f004602440f480e3055a04f2030c06f003e00ec71583ed0c0e18c4024843504720294030821501a630bc52240e387620c1c0e2406f803e181c01d883f0c6201247158435014a0bcc086806501c612ec0118dcf019a03a42b7841d08be118469f85e7003204140e981cd00de0a9c18340e9803e00ec71584350c0e18c402480a50046373c06682f30aca03a41038cfa81d3038c25d803b0c6201247158435014a0bcc11c8065003203a40e981cd01fa107441d851318c103a6011810d0f01038e00f803b107e38ac3038631009210d411c80a500c20bcc08680650406034c00b80910126038c026867305061b441c98ec71bce07b2071c43505e6043403280e303aa03340f740e382e215bc3c38585075a07da069c83f0c62012421a82f3021a019400c80e301a636140828171044a34640da40d3886a33ec17940a5821a00ec41f863100ca181c00f80a50116006404480d3146a038c73b8d850839038e26884d303521c0a069c03b014a022423a848700ca022c00c810d0c62181c06885cf0976293419080231dce052c0ee81a909a6241c3c140cd8c62019436d40bb8a1a107205cce2b07da0222052c631009238ac21a843712ea107c032823d0172045409080a5189102e631880491c5610d421b897500ca08f405c8825083e029205cc631009238ac21a843712ea107c032823d02322f24052c63f103e350474580ec813f005c00a810a810b1d1c011407d8aca13443e8801880d3101c49b406387ae08946ef8385011203fc07e81cd0cfe360c034835b09d63b9c0ce80b8806f283c36e89e0803734dc0524007890e001a005c67700fa3c42003c007006e204c00d893703e60f5c01185af0086002c0eb81a91a2e0fc46f6400b83e60f5c00580631016354c6944037803624dc25883d7010a192c35e81c1013e17cc2c88037019a02ec41c836f037e0ac40ee82bb0e6a1d3204fc0070382027c00d89370b0a06ac069812d08ea1462069c40f0b6606ac2c2854103fa00d427583ef08ea1454099409f83e607da042c4b110f5001e00d89370962192c43d86bd0d3e001c04280230b6615040e68178810b16cc00d89370356008c2c283ef08ea06dc03ec0b31c4501562a08022800f006c49b84b10c961af401180070b5e1a7c32584b107ae06ac0eb81dd0ba201f41f781670c6e39dc0db84d3165d001e00d89370962001c01181e30b5e192c43d86bd129e1c6414980ff01fa0ac41558641049e007c02a81b5010a027c27c85010ba20734633409f839a17442064085810a32cc64985eb1b5a329a02ac3d70efe396403e400780aa006c49b84b10c961af434f869b10f6001c1b7877f063225f42d781dd00fb07cc1eb800b03ae0ac42eb8a3504a1002e4d3861901a5001e38c81e303b61d241b6831d001605b400380e318b1015600d8eb080a31a7c3228f0c806300c46048275182900c6139827718f100b64408f108037008c2e88023006212d40f183d706de1d1c2d78743003603fc20f81cd00a201546a38e2b062e0694316838706f21ac40fe8e5114ba0824016825080ab0f5c292817919b2148434f86210452394426882b500fa027c52e40518036008c0e684b503ba00c40f183d706de0b940d580a30e8603fc20f81f30526105c4a7871901d201541258241048e1ad4357864507120ad472e8ebb020201440ac8021174608c40fd879702120a940c18cc4820314bc4a44055883e0152074c41f0c920156756807c806300c40f983d70356008c0f181b501460532025c101125500c6018801b01fe107c0f98eac8063012c00d81f303aa008c0ee887501d2048402a8b3f006103a65198bdb023e2eec018c0fd01fe107c0f983d7035600d473b8ba300321b0426884cd09a600c42fd84d480c301545ed811f17750156090811b181d012e25a802280631dd40ae80e9193d006e0e08031083e07cc1eb81ab0036008c0da88750146064200dc031083e10540f9894f07ae012c06587430b5e12d438c801b03ae178430c8055010605d40d1836f03c2018415983790391018620f8e4302c9015601883d703e6012c06585af03ae17844a7874300361c6425a841f082a0154030817505660dbc1bc81a303c207260f5842f039107ae2478bec83c3101c65f41c9883e10942188cc9198e091c2a28eab0629068e6228c4b084a2f2a025c031083e07cc1eb81ab00960dbc0518023032316bc25a81dd03ae269c30c80d31b2e0bca025c031083e07cc1eb80230b5e12d40eb81a3009505d6018841f03e60f5c06587430b5e12d438c801b03ae32c45f08771084a329a021c1dd004500c60f9887507ae16cc5cf8023096a16140f180430e2e064420f82fd031607cc0d581c9036a078417981750c9206dc05984cf0ade118400c820900621dec70441e187ae2e7c0f98191083e3ab20e4c41f009639d4088c1110232047c601404380860dbc0e0c1e30045010e1eb8b9f0322107c17e81f30356028c01184b5008621d20bac4b50ba201f2021c3d7173e064420f81f31d5a0f5c0f980bb004616145cf81ab05e6) (ReplayFast.packedGroup 6 0x484085823d052618d408e40c5838e2fbc5fd848d17c902b60e3810d015a000c06280d317ea2f5c3f18bf2818b071c0868cbb17c632f408f8c94815b0374062817d17d62f3c3f18be880f338ac3a9825080cf2efc5e986bf17ed013e03c8066804f0d741274013802604d46a34013804e205400084c90356069405c856f00260ffc251800d009d009e6bd83fb004e0ff42ed80ad02cd074e0d587f083971adc0e441738bce1dac0b940e193ce27cc4b48a071416072c4ee404f834a038405c800f009d06be0c281af1a0d046e0e787f3038900ee129803b04a9008e08d802282430484011411d823a008a05ec0bd0045073e794802283930e4401140e181c2008a074c0e900450286050802280cb019401141c58d62008a0e0c455004501d603a8022837f33b401141b79e46008a0d5c5ab004506a629e8022834b160c01141a38b5a008a0d0c5af004506762e580228323161c01141858b0a008a0c1c5d3004505fe0ef802282f3008c0bd811a82eb2114142416f8b8e008a0b2c3e1004505760f3802282b31744011415780461744029c053004505460f48022829f094441d8166826b0034423411b89a20e42052c0a50b8a21fa05fce2b1046106205cc11b01722dcc05f8a388173037405c8a408237046c51e41319a463902096c957117a0234475412789be3a841714061822a0182090c5850f89047e13a8f2a8043008473681fe823b174463a41019bde004e2ed81010026106208dcb6d01762e1a08ccbf90196330a08ac17f0add04263ad816d0ffa3152081ccb117c2032c65341018bba0fdc23240ff8e96008a07ec57b129503e61ba8e9a81e712342478c3a81e3132405b40ed82922d6a066c08b020a001c08140c7818e033462480c51881033605c80cd1879031e6238c3f018e3132050cced03420282074c5ab184d038e3638398817b00bc05e40e18b060472018c2590462031401840dd885e24da06dc52f126d034e2148936819b109c49b40cb884a24da063c423126d03162108936817f10cc49b40bb886224da05cc42d126d02de1c78156814b03e4447409586fa049a048c5fb01e101c6058816e80df024c038406b9c521324307406582ce150429e83fa80c317342b740538ba6059a024ca3106dd00ee01d8607003e0194318883f1c56012411c843500a601bc41d8061026e0254201806b04f613a406282811d3218f416e83551d8e379c0f886b1083901ae04a806b003e00ec41f8e2b086a014c318804900c204dc037883b097602440f2849304ca036a048c06f0976181c01d809500a6007c7158061080610d441f8631009204dc41d8065102613245cb80a5003202fc047809103e2373c2b740a5831a381a04ac01f007620fc715843500a618c40248061026e01bc41d8065047a031c06480c3090e12ec35e8e5709260254268841c812b18c403280951ced01ae00f803b107e38ac21a80530c0e18c40248061026e01bc41d80650bce01ac04480c7019202dc06184850976099c269856f09260256066822f083901ae3188e2b086a014c0248061026e11d403540618c62181c01d823d107e007c715843500c202e435e806500a6032c6e780cd086e01bc41d80d3080602ec32885e7083a1194300870b012a1b9477b80a5042902ee05d856e81a7373c20e80c10bce117c103801904ca03841fa40c18c021c2c3648ef708c205ea05cc63101820184065806f01710306060806101960334303803b1b9e007c41f8e2b086a01bc41d80530c62019422f864f0cae3c2c244841d09a22e5c0b185f90976124c0f640c180c2032c06686070076373c41f806f0c62019420180b91e1602ee264841c81731d0c3534091819a07c2037c0610076007c715843500a602440448631009201942438473090604dc07b80cb00de0062048c607007608f441f8e2b00c2014c04882af055210d43188049017202ec09b80cb1b9e03343a581d703da038c27182148177022405c8607007608f441f8e2b00c2014c04882af055218c403283ed029e030405d855d02960b844ae40bb88ea121405d40c1844a019406185f901961d2c00381ec8173007c01d823d107e38ac11280910ab6022405c8e770a2a267a05cc03b1c560fb4303823d00c2014c04882af055210d4318804900ca04dc6c580cb00321d1c4ae8d271b62372c18486f2812310d435e40539c5610d411e805305621af43188cfb017239fc2418053054e0ab4030801f007620fc3038631018202442ae80d301ba0854141851081bb0b641838ee68123007c016406f883a03341034053817239fc11c801f007620fc7158631047a181c41d805300de037423980e90a3202442d987990ade073c10a4091803e00ec41f8e2b01d202e473f80dd0c0e08f4029806f1452024433f801f007620fc73f84730a3220ec11c86310976124c63083d501da18c400580cd0e9903b60a8818481d318c467d40dd803e181c01d823d107e38ac05c8e7f00a601bc21a84370c6233ec41d863100ca3b140268ab70912148c22f828e80df20ec21a84370c621614241858f19f61e44388870b068a179c35e865702621d32029c83b0c62014c0c68cfa80a700ec41f80b9107601bc07483431cfe018400f8e2b086a18c403280190116024431e80ed0976124c02987c519f6030628a851b02e1014e2c280dd01820afc02940ed8116))) (q (q (ReplayFast.packedGroup 6 0x4fa046c09d11a9020600180e480bf000c3da400580fe01ec00c40038112017c33d81d900be05bc35a8159011a00140408002800b017c32e80050006071c6748059005902360f988d500be19fc4ac815d025a253a02fc003038e219c00183ed0d16000c0ec895903e6021446a8c6b1dca037c429878b0362064c0ae80990192017c45e829101fa06e203cc1ad1d9a19e4336817480ef014c0e44045899202140ec8017028206341f68699012a054a01fc045193e00fc656404581e60114652406b866a0452034c02f1841019e0ec895880bf06cc4b0892c80bb06142f3845f01d5000e0ac800280b7060c35e405981660fbc0004057899e05ca028c1a903a5013e0298164809b01ec0b34047980e09cc25d8c30808b124461a403f891a125c61b4025836a042200ec1850911006e0d081d6802719443444003811205bc001802f043207640f9801d038e000400d86bd0cba00140c28473002638c42b784cb1e22307c0c98dc5004a0adc02240258c5e0144022401d80060074017812f02ba071c35580850242006445e86ab03b21a2c01f801b038e000c0098dc5005e086406381f308ce25642d283c10e76214c3c58025008e2b2c46a40258036071c00180131b8a00bc10c80c7025e043426b857b09ca10047688653006217a40124047808e04e44ab88530f16216c055403f832624aa00ec0770005006e357800303e6090c00981d902520adc4ac801b11fa1da4469401b800604a40ec895904860adc0f98013088e23fc46a869501de01a46214013800606ac00984df012207cc02c84c91e6a0004074804f00d6155c22f801c8027000c00980bd025e00bc0e3801b080238c42ed804d02421d4c0b281c902f60764418401b8356000c00980bd000206140e38059099206fc1fb8f350ade05c422f803f0036059201fc1c701c61af2009c01303560574001802f00a600fc02c81f30002013c6aa824f05320724001802f03560574029803f00b207cc000804f07fe3cd4080404f8356016401781af023605ec697403f800600bc0ae8053080212042ed804e80270574001802f007e004c029c4c90289004e0018057002608940f9803f1a5e08a4027c753039100fe001802f00ae004c112822903e63cd40d580bd030a03d400c800109a2081c0b8845f0ea605940e48e27014210042ef8dcd038e1af2009c0030356071c00980bd025e00fc2648e2b030d00fe0d5802f080238c42ed804d0ea6061a009c003005e015c11f815d002612040a281c9017e1522009c003035613242778187045a1d4a001c1c7000604dc01a801309ca100476785db00f2059a009c013038e000c09b8c83007e059c63986bc807f004c78e81c7000604dc01a884702de1abc000803f0186013c0e38003026e00d442380c903e6064c020c1d9008900fe0d684cd1ced004e0e38003026e00d40f98193035613240008013108e1abc73b80c903b20e0c0d6838d05460112009c00100a602e473b80128007071c09280031b0e017c02080131a8e048c0d58001007e0d64613403f8006017c6a38e2b007b1394128401d8c42389a001c00302ba07cc0c980df003a022401e808505d607644ac85a5007e036c468894b11ce023445b403f9252234c4a888b9128e21240ad8792807b022401e867f007a197400281f300b6064c044803f0e52132c0b881a3008b04ec04d403f838e059c5ab803d0cd6022201ec1f300b6027c0928003038e059c00e80890d5e00fc0d280df0912048413e845f145200f402280ad09763aec0e38b5702cd01160f9805b038e00740448125024228a455b819302ba059c357803f008a0a2c058873f15c6059c1238357036a017202dc05b038e19140b3405d8052040a02dc1c703260574092816703e6007404483f904661abc01f804500b6050c7528c5d04e1016e26681c702ce052c1bf838705c20ad43128270808b069402d819b1bc2066428584cd09e6089436a817f02d6376c1ae8959010a24ac44f83c108ae229c16a88d6807f1bec0f9808902ba064c06f803f1d4a01140af808503b225642d285c51196229c46b820f118d01160e381f301120fe40ae803f02d208cc0b386fb024a064c06f81d912b21ad404d85c515c6230c15f88c4807f06940e3801d0112059c09281d918fa155c057401d838e059c2fd812503e606ac00e81a500ea073c264862100b602cc020856f012600fc022801107f238041a6834f00dd01160d581a5099215bc049805b02f6074423f80a0803b071c0b385fb024a07cc6bd8401030a1ad4026848902ca072422f8621051e3802001c1c7003a059c00186af0189007602f84170006071c6c38bfb00be04945df81f3021a0224233801d02422fe46a3810b04ee2fdc1498611064e0b2200ec1ab024a000c044805f147e28f40f9810d02e213242728e311a8e12741498066800704940e3810d0006361c0228c1719a2007429b810e808b000c0918125000602ec022805f0082361c0e381ab004213940c780011a8e1af40168e310c62126a022c05f0082361c09181ab0a2a351c0e386bd171205c40444021901a0712001c1c700ba032c0928167008a1ad4667810d01a6008400140d3838e333c60b810d047a3264357812b19a101760e38167196e017435a811880bb071c0b386af024a304c13b81c70cba00740f9810d198a3cac64b808900ba) (ReplayFast.packedGroup 6 0x5640008011013e0634207852300de1c2c22f8ed6801305bc1128159033a00040048011013e081c00f8f20801308941e8800d000e006413082b50d560014045818302420222003c0010c96003c03f8e18800b001c38b80090d56001400581f90001002e0b780ff00be067402b8132800b0014006800b011100160b7856b0aca001c004800501fe017c0ce8085000200cc1e8822505a603e41c3806107da1bcc300819e801b0564000864b03061044026400b800e001466e85f30012002c07f80010c9635441f883ef012208546d9400b99ba15ac07f8183055e0aa4238836f036a354408880948013001c00280010c96016c0b7871701fe017c0ce85ff016600b4004856f0992133c20189b7016a00e41ba81b6801302140aa8012800f000432580070d16016c002804302b2067404281830bfe0024040800b002e103c02a832b00f6003404e801b0029005e0b78003000e1a2c000864b00b617fc00280430102002c00480ff00be06740428183005a005c00d843b0ade132426789b718f63b340e082f3034e011c430401b8bfe01b4777801304ba09b200bc16f000e1a2c000864b00b617fc00280430102002c07f805f005a00240ec818300ca0b8c0df8021013201d46ae801b1be1002e0008183016602a42078a9e801305bc00180010c96001c345805b0bfe001402180ff00be05640ce81831c0600e40de8017003a008420184730016103c02a80090a4a1bec072800301fe0764052402182de17fc07f805f033a021400083ed0992070a00ec16f0002192c02d85ff033a027414380f10805005e00280170036007200bc043001b03fc020400781fe001c09e400982de00043258159030601ec03f80ff00be067400483ed07de00340c6817b1be203042fc812100ba1aac3dd400d82de000403d807f0086056404280ff0c9607640cb80ed09de005c28f824f183a3c541b7400980060004325807b00fe010c07f800900ea37c458f81971a5e0dbc06b81c0800f05bc000800700f601fc002804301fe017c0ce81d903060ed400680210fda00ac0a48147031a02dc1ee828900c21aac054843b16c90086003801b82de0674002800100fe01ec00f80150aca080c122800d076a03fc02f815908763a9c1a3801b1cfe0184022834c803705bc00280ff00be03440ca8171003500360b7800100f601fc0028159033a003400f80150aca2c1a00ac16f040e12b2006c16f076a000403d807f02b206743f6802b002e134401180b7081e0a247778078800f05bc0028159033a0004325818300aa059c208803b000e0ed400a801d0fda09440a7833f066618740dd8e2900e201e400681b6803b05bc00283b5002a000432581590306059c01d841101fe017c10282390c0e01240dd826900fa148a00ac16f0002192c0ac818302ce00ec07f805f033a145404382511b4e012400f833900d605ea003c0050086000c000864b02b2060c0b3803b06ba02140038067132230444c2883c800f03fc0ec809a800b000c07f81590002192c0c181ed172e001401a800702ce00ec1ae836f003a053c10180210416121c02d868b00ce264400180ff009621a2003c00302de03fc0f68005006a2e5c02f819d010a076400380d901aa36bc12e808f002a0f5c38f826301461a2c2b781b5022615a42648395004a26440708a17006e06244f84015800605bc0028183000200d400380d5011e10ec07f81ed172e017c0ce81d90012132403a856f019e02a4039400983b2100c6c680aa800f000c000807b087603fc0f681590c96001401a8b97000e121c02d81cb0316058c04a80ff061d001600180ff03da00145cb815901fe0004325818302ce00ec1b78015004209440438009029d00861818301037e39fa00ec15903060f5c0048839010e3aca00ac16f03060004325805501fe017c0ec83f1005e01641f7802d0bce016c09081811a150016001816f01fe07b45cb805f02b20674042800100fe01ec00a808908760fb400d86ab08e6002c728801d1baa001401f836f048a0084235807680433a2472f809710710016001816f000201fc07f81ed172e017c0ce864b06ba06d4013801f0ade081c029800509b2362a00ec003000201fc07f81ed172e056432581fd009e18cc002823f0476362c01f877b0369006e0ac80010c9607640c1805b003a033c75340158006000403f80ff03da0f5c41c80f70111003608b80fb1acd00260b7898c800303fc0018875010a05bc046815903b2000402f800d0112006c4a480150011006e04681d902b200344a4801b0013000c4ac894f0b4202240f6818312ae22f449580e710a61f5476586df05861bec014835d001223fa00dc003011a07b40c1805105e607340104015899239da006c01509ae3b3c0068d47003500be0c1845f0cd6007200dc4d7002a35ec76780a71da613940c186b502b200c44754015800605bc04684d7007a04c4272817707b600bc6cb840101061e742ed85dd01fe00540f6806909d6006c35383d31d120dbc0da803e807b055c71584d7007900961b7802480670f44019402180420262055c183024d02860c280ea807f060c01f409f802e05e202ac05519d102763258a84813306a40e74033844a0ec4333836905ae00cc0b0817a812b000c43a408d800602240a8804303b225644958875011a0b142f988ea80af159402b40918322)) (q (ReplayFast.packedGroup 3 0x1ec4443400b810a255a004c00302de03fc00081d901121aa42f981ed07da05b4031400781fe24aa002c005000603fc0a6400580060224002800d000e0334017880b02b203fc000864b03b2027431581cb0dc2012401d4007800a001c005800f0012022c008822d011205bc07f805f02b2067400080c1014100460018005000e041c00280070016022c0048011099e0224000864b0306048405086ab0d9500460b78005000e002c0e6808b001203fc02f8159033a00042b785210e52103c05080888017000c00681048013000c00680930209001e002800d044a0024049800b000e0062005c16f0012159411283d1000a) (ReplayFast.packedGroup 1 0x1800103b22564044800700160e74002894f01fe21d416282c311d623fc04e867f0012096c345891d0646))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29554 : (runProg 6 (evenMask 217) (s29554,get4 s29554 0) p29554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h60 h64 h76 h80 h88 h98 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u84 := (R (R (R (R (R Z4949 u12 12) u20 20) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s29554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5778,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6887,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u84 Z186 84),Z4770,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1138,Z6086,Z1138,Z1138⟩,⟨Z1966,Z7540,Z1966,Z1966⟩,Z2777⟩,⟨⟨Z347,(R (R Z4977 u12 12) u76 76),Z347,Z347⟩,⟨Z1347,Z6369,Z1347,Z1347⟩,Z2209,Z3018⟩,⟨⟨(R Z533 u12 12),Z5225,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),Z6620,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2339 45),Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5960,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1823,Z7054,Z1823,Z1823⟩,(R u113 Z2603 113)⟩,⟨⟨Z262,Z4862,Z262,Z262⟩,⟨Z1164,Z6138,Z1164,Z1164⟩,⟨(R u39 Z2032 39),Z7698,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u120 Z2822 120)⟩,⟨⟨(R u24 Z372 24),(R (R Z5001 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1369,Z6416,Z1369,Z1369⟩,Z2237,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z564,Z5468,Z564,Z564⟩,⟨(R u29 Z1506 29),Z6664,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2394 45),Z3498⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1024 84),Z6006,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1851,Z7139,Z1851,Z1851⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z285,(R (R Z4920 u12 12) u76 76),Z285,Z285⟩,⟨(R u24 Z1204 24),Z6184,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u45 Z2084 45),Z7776,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z6508,Z1396,Z1396⟩,Z2273,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u80 Z712 80),Z5545,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z6735,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2460 u16 16) u64 64),Z3581⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4736 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z6046,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z7318,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2751⟩,⟨⟨Z308,(R (R Z4955 u12 12) u76 76),Z308,Z308⟩,⟨(R u93 Z1299 93),Z6260,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u98 Z2170 98),Z2978⟩,⟨⟨Z502,Z5100,Z502,Z502⟩,⟨(R (R Z1434 u12 12) u20 20),Z6584,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R u109 Z2320 109),Z3335⟩,⟨⟨(R u80 Z812 80),(R (R Z5651 u60 60) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u24 Z1611 24),Z6837,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u113 Z2511 113),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z923 84),Z5800,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u39 Z1782 39),Z6950,(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2575⟩,⟨⟨(R u1 Z206 1),Z4801,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u88 88),Z6094,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1974,Z7544,Z1974,Z1974⟩,Z2785⟩,⟨⟨(R Z351 u103 103),(R (R Z4984 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1351,Z6376,Z1351,Z1351⟩,Z2221,Z3038⟩,⟨⟨Z550,Z5283,Z550,Z550⟩,⟨(R u93 Z1494 93),Z6632,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2360 109),Z3451⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z969 84),Z5974,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1827,Z7087,Z1827,Z1827⟩,(R u113 Z2613 113)⟩,⟨⟨Z268,(R (R Z4906 u12 12) u76 76),Z268,Z268⟩,⟨Z1187,Z6146,Z1187,Z1187⟩,⟨Z2041,Z7705,Z2041,Z2041⟩,(R u120 Z2867 120)⟩,⟨⟨(R u80 Z384 80),(R (R Z5006 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1381,Z6424,Z1381,Z1381⟩,Z2241,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5476,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z6678,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2398 45),Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1031 84),Z6014,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 Z1855 98),Z7146,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u120 (R u84 Z2667 84) 120)⟩,⟨⟨Z289,(R (R Z4925 u12 12) u76 76),Z289,Z289⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z6208,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u109 Z2110 109),Z7785,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z6516,Z1403,Z1403⟩,(R (R Z2294 u76 76) u124 124),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5574 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),Z6742,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u80 Z2476 80),Z3589⟩⟩,⟨⟨⟨Z141,(R (R Z4740 u12 12) u76 76),Z141,Z141⟩,⟨Z1095,Z6058,Z1095,Z1095⟩,⟨Z1940,Z7370,Z1940,Z1940⟩,(R u120 Z2762 120)⟩,⟨⟨(R u39 Z315 39),(R (R Z4960 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1311,Z6270,Z1311,Z1311⟩,(R u98 Z2177 98),Z2990⟩,⟨⟨(R Z506 u76 76),(R (R Z5162 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u84 Z1441 84),Z6596,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2324 109),Z3351⟩,⟨⟨(R u80 Z819 80),(R (R Z5690 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6851,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2522,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5854 u60 60) u124 124),Z927,Z927⟩,⟨Z1800,Z6985,Z1800,Z1800⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z232 65),Z4814,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),Z6108,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1987 39),Z7559,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u39 Z2804 39)⟩,⟨⟨(R u24 Z356 24),(R (R Z4990 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1356,Z6384,Z1356,Z1356⟩,Z2225,Z3044⟩,⟨⟨Z556,Z5422,Z556,Z556⟩,⟨(R u93 Z1498 93),Z6640,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2364 109),Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,Z5986,Z979,Z979⟩,⟨Z1837,Z7092,Z1837,Z1837⟩,(R u113 Z2617 113)⟩,⟨⟨Z273,(R (R Z4910 u12 12) u76 76),Z273,Z273⟩,⟨Z1193,Z6154,Z1193,Z1193⟩,⟨(R u120 Z2068 120),Z7710,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2872 120)⟩,⟨⟨Z392,(R (R Z5012 u12 12) u76 76),Z392,Z392⟩,⟨Z1386,Z6432,Z1386,Z1386⟩,Z2247,(R Z3182 u64 64)⟩,⟨⟨Z671,(R (R Z5507 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1532 93),Z6692,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2420 109),Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6022,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u98 Z1859 98),Z7165,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u113 Z2713 113)⟩,⟨⟨Z293,(R (R Z4930 u12 12) u76 76),Z293,Z293⟩,⟨(R u29 Z1255 29),Z6220,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z7799,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z466,(R (R Z5045 u12 12) u76 76),Z466,Z466⟩,⟨Z1407,Z6528,Z1407,Z1407⟩,(R u45 Z2312 45),Z3318⟩,⟨⟨(R u80 Z757 80),Z5592,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),Z6798,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u128 (R u80 Z2480 80) 128),Z3613⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4745 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1105,Z6070,Z1105,Z1105⟩,⟨Z1954,Z7514,Z1954,Z1954⟩,Z2769⟩,⟨⟨Z321,(R (R Z4966 u12 12) u76 76),Z321,Z321⟩,⟨Z1323,Z6280,Z1323,Z1323⟩,(R u98 Z2182 98),(R Z2994 u124 124)⟩,⟨⟨Z510,Z5208,Z510,Z510⟩,⟨(R u29 Z1473 29),Z6604,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2330 45),Z3357⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5706 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u98 Z1751 98),Z6857,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u49 Z2527 49),Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3793,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z953,Z5935,Z953,Z953⟩,⟨(R (R Z1814 u97 97) u103 103),Z7011,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2589 49)⟩,⟨⟨Z247,Z4839,Z247,Z247⟩,⟨(R u24 Z1154 24),Z6120,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1998 39),Z7605,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u24 Z363 24),(R (R Z4995 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1360,Z6392,Z1360,Z1360⟩,Z2232,(R Z3048 u124 124)⟩,⟨⟨(R Z560 u76 76),Z5438,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),Z6656,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3489⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3855,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z1017 84),Z5998,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1847 98),Z7121,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z281,(R (R Z4915 u12 12) u76 76),Z281,Z281⟩,⟨(R Z1198 u88 88),Z6164,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2075 120),Z7770,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z406,(R (R Z5019 u12 12) u76 76),Z406,Z406⟩,⟨Z1392,Z6442,Z1392,Z1392⟩,(R (R Z2266 u12 12) u60 60),(R Z3234 u64 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z5529 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z6713,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2456 u64 64),Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1065 u17 17),Z6034,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1869,Z7290,Z1869,Z1869⟩,(R u113 Z2726 113)⟩,⟨⟨Z297,(R (R Z4936 u12 12) u76 76),Z297,Z297⟩,⟨(R u93 Z1286 93),Z6240,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,Z7835,Z2146,Z2146⟩,Z2953⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1411,Z6576,Z1411,Z1411⟩,(R u109 Z2316 109),Z3324⟩,⟨⟨(R u80 Z805 80),(R (R Z5614 u60 60) u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1594 93),Z6830,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3618⟩⟩,⟨⟨⟨Z174,(R (R Z4750 u12 12) u76 76),Z174,Z174⟩,⟨Z1114,Z6078,Z1114,Z1114⟩,⟨(R u98 Z1961 98),Z7534,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u120 Z2773 120)⟩,⟨⟨Z332,(R (R Z4970 u12 12) u76 76),Z332,Z332⟩,⟨Z1337,Z6352,Z1337,Z1337⟩,Z2197,(R Z2998 u124 124)⟩,⟨⟨Z525,Z5213,Z525,Z525⟩,⟨(R u93 Z1486 93),Z6612,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2335 45),Z3382⟩,⟨⟨Z883,(R (R Z5750 u60 60) u124 124),Z883,Z883⟩,⟨(R u98 Z1756 98),Z6864,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u113 Z2550 113),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z920 84),(R (R Z5780 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6890,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R Z189 u76 76),Z4773,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1139,Z6088,Z1139,Z1139⟩,⟨(R u98 Z1967 98),Z7541,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2778⟩,⟨⟨(R Z348 u103 103),(R (R Z4978 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,Z6370,Z1348,Z1348⟩,Z2217,(R Z3021 u60 60)⟩,⟨⟨(R Z534 u12 12),Z5248,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),Z6622,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2356 109),Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z962 u17 17),Z5962,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1824,Z7082,Z1824,Z1824⟩,(R u113 Z2604 113)⟩,⟨⟨Z263,(R (R Z4865 u60 60) u124 124),Z263,Z263⟩,⟨Z1165,Z6140,Z1165,Z1165⟩,⟨(R u39 Z2034 39),Z7699,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z2828⟩,⟨⟨Z380,(R (R Z5002 u12 12) u76 76),Z380,Z380⟩,⟨Z1370,Z6418,Z1370,Z1370⟩,Z2238,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z618,Z5471,Z618,Z618⟩,⟨(R u29 Z1507 29),Z6666,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2395 45),Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1025 84),Z6008,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,Z7141,Z1852,Z1852⟩,(R u120 Z2660 120)⟩,⟨⟨Z286,(R (R Z4922 u12 12) u76 76),Z286,Z286⟩,⟨(R u24 Z1209 24),Z6192,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2095 45),Z7777,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z440 65),(R (R Z5027 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z6510,Z1400,Z1400⟩,(R (R Z2291 u76 76) u124 124),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z715,(R (R Z5548 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1565 29),Z6737,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2461 u16 16) u64 64),Z3582⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4737 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z6048,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z7325,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2752⟩,⟨⟨(R u39 Z309 39),(R (R Z4956 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1304 u81 81),Z6262,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u98 Z2171 98),Z2979⟩,⟨⟨Z503,Z5105,Z503,Z503⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6586,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u109 Z2321 109),Z3337⟩,⟨⟨(R u80 Z813 80),(R (R Z5669 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6848,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2512 113),Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3762,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z924 84),(R (R Z5814 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1783 39),Z6951,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z221 65),Z4804,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z6096,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1980 39),Z7546,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z2787⟩,⟨⟨(R Z352 u103 103),(R (R Z4985 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,Z6378,Z1353,Z1353⟩,Z2222,Z3041⟩,⟨⟨Z551,Z5302,Z551,Z551⟩,⟨(R u93 Z1495 93),Z6634,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2361 109),Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z5976,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,Z7088,Z1828,Z1828⟩,(R u113 Z2614 113)⟩,⟨⟨Z269,(R (R Z4907 u12 12) u76 76),Z269,Z269⟩,⟨Z1190,Z6148,Z1190,Z1190⟩,⟨Z2045,Z7706,Z2045,Z2045⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z386,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),Z386,Z386⟩,⟨Z1382,Z6426,Z1382,Z1382⟩,Z2242,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5480,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6680,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2409 109),Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1035 84),Z6016,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1856 98),Z7150,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u120 (R u84 Z2673 84) 120)⟩,⟨⟨Z290,(R (R Z4926 u12 12) u76 76),Z290,Z290⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),Z6210,(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R u109 Z2115 109),Z7789,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z455,(R (R Z5040 u12 12) u76 76),Z455,Z455⟩,⟨Z1404,Z6518,Z1404,Z1404⟩,(R u45 Z2297 45),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5578 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),Z6746,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u128 (R u80 Z2477 80) 128),Z3591⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4741 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1096 24),Z6060,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1946 u34 34),Z7390,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u120 Z2763 120)⟩,⟨⟨Z317,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),Z317,Z317⟩,⟨Z1317,Z6272,Z1317,Z1317⟩,Z2178,Z2991⟩,⟨⟨(R Z507 u76 76),Z5163,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u84 Z1444 84),Z6601,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2325 109),Z3352⟩,⟨⟨(R u80 Z823 80),Z5696,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6852,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u49 Z2523 49),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R (R Z5866 u60 60) u124 124),Z929,Z929⟩,⟨Z1811,Z7002,Z1811,Z1811⟩,(R u49 Z2586 49)⟩,⟨⟨(R u65 Z233 65),Z4816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,Z6114,Z1148,Z1148⟩,⟨(R u39 Z1990 39),Z7586,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2805⟩,⟨⟨Z357,(R (R Z4991 u12 12) u76 76),Z357,Z357⟩,⟨Z1357,Z6386,Z1357,Z1357⟩,Z2229,Z3045⟩,⟨⟨Z557,Z5429,Z557,Z557⟩,⟨(R u93 Z1499 93),Z6644,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2365 109),Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5988,Z980,Z980⟩,⟨Z1838,Z7093,Z1838,Z1838⟩,Z2626⟩,⟨⟨Z275,(R (R Z4911 u12 12) u76 76),Z275,Z275⟩,⟨(R Z1195 u88 88),Z6156,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2069,Z7721,Z2069,Z2069⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R u80 Z394 80),(R (R Z5014 u12 12) u76 76),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1388,Z6434,Z1388,Z1388⟩,Z2253,(R u128 Z3195 128)⟩,⟨⟨Z688,(R (R Z5518 u60 60) u124 124),Z688,Z688⟩,⟨(R u93 Z1533 93),Z6694,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2421 109),Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6024,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u98 Z1860 98),Z7207,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u113 Z2714 113)⟩,⟨⟨Z294,(R (R Z4931 u12 12) u76 76),Z294,Z294⟩,⟨(R u29 Z1266 29),Z6224,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2128 109),Z7801,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2942⟩,⟨⟨Z476,(R (R Z5046 u12 12) u76 76),Z476,Z476⟩,⟨Z1408,Z6570,Z1408,Z1408⟩,(R u109 Z2313 109),Z3319⟩,⟨⟨(R u80 Z758 80),(R (R Z5595 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),Z6799,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u128 (R u80 Z2481 80) 128),Z3614⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4746 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1107 24),Z6072,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1956 98),Z7531,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2770⟩,⟨⟨Z328,(R (R Z4967 u12 12) u76 76),Z328,Z328⟩,⟨Z1327,Z6284,Z1327,Z1327⟩,Z2185,(R Z2995 u124 124)⟩,⟨⟨(R Z511 u76 76),Z5209,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1483 29),Z6606,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2331 45),Z3359⟩,⟨⟨(R u80 Z827 80),(R (R Z5722 u60 60) u124 124),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u98 Z1752 98),Z6858,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u49 Z2529 49),Z3704⟩⟩⟩,⟨⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R (R Z957 u17 17) u20 20),Z5954,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),Z7017,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2590 49)⟩,⟨⟨Z255,(R (R Z4846 u60 60) u124 124),Z255,Z255⟩,⟨(R u24 Z1155 24),Z6128,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1999 39),Z7616,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u24 Z365 24),(R (R Z4996 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1363,Z6396,Z1363,Z1363⟩,Z2233,(R Z3049 u124 124)⟩,⟨⟨(R Z561 u76 76),Z5442,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1503 29),Z6658,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2385 45),Z3491⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3857,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z1018 84),Z6000,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u98 Z1848 98),Z7124,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z282,(R (R Z4916 u12 12) u76 76),Z282,Z282⟩,⟨(R Z1199 u88 88),Z6172,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2076 120),Z7771,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z5020 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z6444,Z1393,Z1393⟩,(R (R Z2267 u12 12) u60 60),(R Z3235 u64 64)⟩,⟨⟨(R u80 Z708 80),Z5532,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),Z6720,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2457 u16 16),Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z6036,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z7311,Z1871,Z1871⟩,Z2731⟩,⟨⟨Z298,(R (R Z4952 u12 12) u76 76),Z298,Z298⟩,⟨(R u93 Z1287 93),Z6242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z7844,Z2152,Z2152⟩,Z2964⟩,⟨⟨Z491,(R (R Z5056 u12 12) u76 76),Z491,Z491⟩,⟨Z1412,Z6578,Z1412,Z1412⟩,(R u109 Z2317 109),Z3325⟩,⟨⟨(R u80 Z806 80),Z5616,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1595 93),Z6831,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2506 113),Z3619⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4751,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1127,Z6080,Z1127,Z1127⟩,⟨(R u98 Z1962 98),Z7535,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u120 Z2774 120)⟩,⟨⟨Z334,(R (R Z4972 u12 12) u76 76),Z334,Z334⟩,⟨Z1341,Z6360,Z1341,Z1341⟩,Z2198,Z2999⟩,⟨⟨Z528,Z5216,Z528,Z528⟩,⟨(R u93 Z1487 93),Z6614,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2336 45),Z3385⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5751 u60 60) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6865,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u113 (R u98 Z2551 98) 113),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z921 84),(R (R Z5787 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1765,Z6893,Z1765,Z1765⟩,(R u113 Z2557 113)⟩,⟨⟨Z194,Z4774,Z194,Z194⟩,⟨Z1140,Z6090,Z1140,Z1140⟩,⟨(R u98 Z1968 98),Z7542,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2779⟩,⟨⟨(R Z349 u103 103),(R (R Z4980 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,Z6372,Z1349,Z1349⟩,Z2219,(R Z3023 u60 60)⟩,⟨⟨(R Z536 u12 12),Z5271,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z6624,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2357 109),Z3427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z967 84),Z5966,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z7084,Z1825,Z1825⟩,(R u113 Z2605 113)⟩,⟨⟨Z265,(R (R Z4902 u60 60) u124 124),Z265,Z265⟩,⟨Z1167,Z6142,Z1167,Z1167⟩,⟨(R u39 Z2035 39),Z7701,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2831⟩,⟨⟨(R u80 Z381 80),(R (R Z5003 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1376,Z6420,Z1376,Z1376⟩,Z2239,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5472,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z6668,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1029 84),Z6010,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,Z7143,Z1853,Z1853⟩,(R u120 (R u84 Z2661 84) 120)⟩,⟨⟨Z287,(R (R Z4923 u12 12) u76 76),Z287,Z287⟩,⟨(R u24 Z1215 24),Z6200,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2096 45),Z7778,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u65 Z441 65),(R (R Z5028 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z6512,Z1401,Z1401⟩,(R (R Z2292 u76 76) u124 124),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z722,Z5549,Z722,Z722⟩,⟨(R u29 Z1566 29),Z6740,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u80 Z2468 80),Z3585⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4738 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),Z6050,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7344,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2754⟩,⟨⟨(R u39 Z310 39),(R (R Z4957 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1307,Z6264,Z1307,Z1307⟩,(R u98 Z2173 98),Z2982⟩,⟨⟨Z504,Z5146,Z504,Z504⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z6588,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u109 Z2322 109),Z3339⟩,⟨⟨(R u80 Z817 80),Z5671,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6849,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2515 113),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z925 84),(R (R Z5844 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1789 u33 33),Z6952,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u65 Z226 65),Z4811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),Z6104,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1983 39),Z7547,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u39 Z2801 39)⟩,⟨⟨Z353,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),Z353,Z353⟩,⟨Z1354,Z6380,Z1354,Z1354⟩,Z2223,Z3042⟩,⟨⟨Z554,Z5418,Z554,Z554⟩,⟨(R u93 Z1496 93),Z6636,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2362 109),Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z971 84),Z5978,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1835,Z7089,Z1835,Z1835⟩,(R u113 Z2615 113)⟩,⟨⟨Z270,(R (R Z4908 u12 12) u76 76),Z270,Z270⟩,⟨Z1191,Z6150,Z1191,Z1191⟩,⟨Z2048,Z7708,Z2048,Z2048⟩,(R u120 Z2869 120)⟩,⟨⟨(R u80 Z388 80),(R (R Z5010 u12 12) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1384,Z6428,Z1384,Z1384⟩,Z2243,Z3158⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5500 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z6682,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2411 109),Z3525⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6018,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u98 Z1857 98),Z7152,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u49 Z2682 49)⟩,⟨⟨Z291,(R (R Z4927 u12 12) u76 76),Z291,Z291⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z6212,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u109 Z2116 109),Z7797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z459,(R (R Z5041 u12 12) u76 76),Z459,Z459⟩,⟨Z1405,Z6520,Z1405,Z1405⟩,(R u45 Z2299 45),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u80 Z755 80),(R (R Z5585 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),Z6772,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u128 Z2478 128),Z3595⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4742 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1098 24),Z6066,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1948,Z7492,Z1948,Z1948⟩,(R u120 Z2764 120)⟩,⟨⟨(R u39 Z318 39),(R (R Z4964 u12 12) u76 76),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1321,Z6274,Z1321,Z1321⟩,(R u98 Z2179 98),Z2992⟩,⟨⟨(R Z508 u76 76),Z5176,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u84 Z1450 84),Z6602,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2326 109),Z3353⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z5699 u60 60) u124 124),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u98 Z1749 98),Z6854,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u49 Z2524 49),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),(R (R Z5867 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7004,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z239 65),Z4820,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1151 24),Z6116,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u39 Z1993 39),Z7597,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u24 Z359 24),(R (R Z4992 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1358,Z6388,Z1358,Z1358⟩,Z2230,(R Z3046 u124 124)⟩,⟨⟨Z558,Z5430,Z558,Z558⟩,⟨Z1500,Z6648,Z1500,Z1500⟩,Z2381,Z3465⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3852,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z981,Z5994,Z981,Z981⟩,⟨(R u98 Z1845 98),Z7119,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2628⟩,⟨⟨Z276,(R (R Z4912 u12 12) u76 76),Z276,Z276⟩,⟨(R Z1196 u88 88),Z6158,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2070 120),Z7725,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R u80 Z397 80),(R (R Z5015 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1389,Z6436,Z1389,Z1389⟩,(R Z2263 u60 60),Z3209⟩,⟨⟨Z689,Z5522,Z689,Z689⟩,⟨(R u93 Z1534 93),Z6696,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2424 109),Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6030,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1862,Z7245,Z1862,Z1862⟩,(R u113 Z2719 113)⟩,⟨⟨Z295,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),Z295,Z295⟩,⟨(R Z1278 u17 17),Z6228,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2133 u97 97),Z7810,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2946⟩,⟨⟨Z478,(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),Z478,Z478⟩,⟨Z1409,Z6572,Z1409,Z1409⟩,(R u109 Z2314 109),Z3320⟩,⟨⟨(R u80 Z759 80),(R (R Z5605 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1592 93),Z6809,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2490 49),Z3615⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1108 24),Z6074,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1957 98),Z7532,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u120 Z2771 120)⟩,⟨⟨Z329,(R (R Z4968 u12 12) u76 76),Z329,Z329⟩,⟨Z1330,Z6288,Z1330,Z1330⟩,Z2189,(R Z2996 u124 124)⟩,⟨⟨Z512,Z5211,Z512,Z512⟩,⟨(R u93 Z1484 93),Z6608,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2332 45),Z3373⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z5735 u60 60) u124 124),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u98 Z1753 98),Z6859,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u49 Z2531 49),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z5956,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7029,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2591 49)⟩,⟨⟨Z256,Z4847,Z256,Z256⟩,⟨(R u24 Z1158 24),Z6134,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z2001 39),Z7625,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u120 Z2818 120)⟩,⟨⟨Z366,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),Z366,Z366⟩,⟨Z1364,Z6408,Z1364,Z1364⟩,Z2235,(R Z3050 u124 124)⟩,⟨⟨(R Z562 u76 76),Z5463,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),Z6660,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2386 45),Z3493⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u84 Z1019 84),Z6002,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1849,Z7137,Z1849,Z1849⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z283,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),Z283,Z283⟩,⟨Z1200,Z6178,Z1200,Z1200⟩,⟨(R Z2078 u103 103),Z7772,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u1 Z415 1),(R (R Z5022 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z6500,Z1394,Z1394⟩,Z2269,(R u128 Z3242 128)⟩,⟨⟨(R u80 Z709 80),(R (R Z5539 u60 60) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),Z6723,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2458 u16 16) u64 64),Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4733 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z6038,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7312,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2734⟩,⟨⟨Z299,(R (R Z4953 u12 12) u76 76),Z299,Z299⟩,⟨(R u93 Z1292 93),Z6244,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u34 34),Z7846,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2965⟩,⟨⟨Z492,Z5093,Z492,Z492⟩,⟨Z1413,Z6580,Z1413,Z1413⟩,(R u109 Z2318 109),Z3327⟩,⟨⟨(R u80 Z807 80),(R (R Z5622 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1604,Z6832,Z1604,Z1604⟩,(R u113 Z2507 113),Z3620⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4765 u60 60) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1128,Z6082,Z1128,Z1128⟩,⟨(R u98 Z1963 98),Z7537,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u120 Z2775 120)⟩,⟨⟨Z340,(R (R Z4973 u12 12) u76 76),Z340,Z340⟩,⟨Z1344,Z6366,Z1344,Z1344⟩,Z2199,Z3011⟩,⟨⟨Z530,Z5220,Z530,Z530⟩,⟨(R u93 Z1488 93),Z6616,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2337 45),Z3413⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5776 u60 60) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6867,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u113 Z2552 113),Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z922 84),(R (R Z5799 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u39 Z1770 39),Z6898,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u1 Z195 1),Z4799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z6092,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1969 98),Z7543,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2780⟩,⟨⟨(R Z350 u103 103),(R (R Z4981 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1350,Z6374,Z1350,Z1350⟩,Z2220,Z3037⟩,⟨⟨(R Z537 u12 12),(R (R Z5282 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z6630,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2359 109),Z3430⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z968 84),Z5968,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1826,Z7086,Z1826,Z1826⟩,(R u113 Z2612 113)⟩,⟨⟨Z267,(R (R Z4904 u12 12) u76 76),Z267,Z267⟩,⟨Z1186,Z6144,Z1186,Z1186⟩,⟨(R u39 Z2039 39),Z7703,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z2839 u103 103)⟩,⟨⟨Z383,(R (R Z5005 u12 12) u76 76),Z383,Z383⟩,⟨Z1380,Z6422,Z1380,Z1380⟩,Z2240,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5474,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),Z6676,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3503⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1030 84),Z6012,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,Z7145,Z1854,Z1854⟩,(R u120 Z2666 120)⟩,⟨⟨Z288,(R (R Z4924 u12 12) u76 76),Z288,Z288⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z6202,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R Z2107 u33 33),Z7780,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z5036 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z6514,Z1402,Z1402⟩,(R (R Z2293 u76 76) u124 124),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z724,Z5550,Z724,Z724⟩,⟨(R u29 Z1567 29),Z6741,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u128 (R u80 Z2471 80) 128),Z3586⟩⟩,⟨⟨⟨Z139,(R (R Z4739 u12 12) u76 76),Z139,Z139⟩,⟨(R Z1091 u81 81),Z6052,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,Z7346,Z1924,Z1924⟩,(R Z2757 u56 56)⟩,⟨⟨Z314,(R (R Z4959 u12 12) u76 76),Z314,Z314⟩,⟨Z1310,Z6268,Z1310,Z1310⟩,(R u98 Z2176 98),Z2989⟩,⟨⟨Z505,Z5158,Z505,Z505⟩,⟨Z1440,Z6592,Z1440,Z1440⟩,(R u109 Z2323 109),Z3341⟩,⟨⟨(R u80 Z818 80),(R (R Z5677 u60 60) u124 124),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u80 Z1644 80),Z6850,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5851 u60 60) u124 124),Z926,Z926⟩,⟨Z1799,Z6984,Z1799,Z1799⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z227 65),Z4812,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,Z6106,Z1146,Z1146⟩,⟨(R u39 Z1984 39),Z7550,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2802⟩,⟨⟨Z354,(R (R Z4989 u12 12) u76 76),Z354,Z354⟩,⟨Z1355,Z6382,Z1355,Z1355⟩,Z2224,Z3043⟩,⟨⟨Z555,Z5421,Z555,Z555⟩,⟨(R u93 Z1497 93),Z6638,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2363 109),Z3458⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3843,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z972 84),Z5980,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1836,Z7091,Z1836,Z1836⟩,(R u113 Z2616 113)⟩,⟨⟨Z272,(R (R Z4909 u12 12) u76 76),Z272,Z272⟩,⟨Z1192,Z6152,Z1192,Z1192⟩,⟨(R Z2056 u56 56),Z7709,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R u80 Z390 80),(R (R Z5011 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1385,Z6430,Z1385,Z1385⟩,Z2244,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5506 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z6684,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2412 109),Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6020,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u98 Z1858 98),Z7154,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u113 Z2708 113)⟩,⟨⟨Z292,(R (R Z4928 u12 12) u76 76),Z292,Z292⟩,⟨Z1254,Z6214,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z7798,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z465,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),Z465,Z465⟩,⟨Z1406,Z6524,Z1406,Z1406⟩,(R u45 Z2301 45),Z3317⟩,⟨⟨(R u80 Z756 80),Z5588,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1581 93),Z6797,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u80 Z2479 80),Z3596⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4744 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1099 24),Z6068,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u98 Z1951 98),Z7493,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2768⟩,⟨⟨(R u39 Z320 39),(R (R Z4965 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1322,Z6278,Z1322,Z1322⟩,(R u98 Z2180 98),(R Z2993 u124 124)⟩,⟨⟨(R Z509 u76 76),(R (R Z5190 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6603,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2328 109),Z3355⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z5705 u60 60) u124 124),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u98 Z1750 98),Z6856,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u49 Z2526 49),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5872 u60 60) u124 124),Z936,Z936⟩,⟨(R (R Z1813 u97 97) u103 103),Z7009,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2588 49)⟩,⟨⟨Z244,Z4825,Z244,Z244⟩,⟨(R u24 Z1152 24),Z6118,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u39 Z1996 39),Z7598,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2809 u56 56)⟩,⟨⟨Z360,(R (R Z4993 u12 12) u76 76),Z360,Z360⟩,⟨Z1359,Z6390,Z1359,Z1359⟩,Z2231,(R Z3047 u124 124)⟩,⟨⟨(R Z559 u76 76),Z5433,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),Z6654,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2383 45),Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u81 81),Z5996,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1846 98),Z7120,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z277,(R (R Z4914 u12 12) u76 76),Z277,Z277⟩,⟨(R Z1197 u88 88),Z6162,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2072 120),Z7769,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z402 u88 88),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1390,Z6440,Z1390,Z1390⟩,(R (R Z2265 u12 12) u60 60),Z3211⟩,⟨⟨(R Z694 u16 16),Z5526,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z6704,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2435,Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z6032,Z1042,Z1042⟩,⟨Z1864,Z7285,Z1864,Z1864⟩,(R u113 Z2720 113)⟩,⟨⟨Z296,(R (R Z4935 u12 12) u76 76),Z296,Z296⟩,⟨(R u93 Z1281 93),Z6238,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z7825,Z2136,Z2136⟩,Z2952⟩,⟨⟨(R Z482 u12 12),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1410,Z6574,Z1410,Z1410⟩,(R u109 Z2315 109),Z3323⟩,⟨⟨Z776,Z5611,Z776,Z776⟩,⟨(R u93 Z1593 93),Z6810,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2492 49),Z3616⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4749 u12 12) u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1111 24),Z6076,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1960,Z7533,Z1960,Z1960⟩,(R u120 Z2772 120)⟩,⟨⟨Z331,(R (R Z4969 u12 12) u76 76),Z331,Z331⟩,⟨Z1335,Z6350,Z1335,Z1335⟩,Z2191,Z2997⟩,⟨⟨Z524,Z5212,Z524,Z524⟩,⟨(R u93 Z1485 93),Z6610,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2333 45),Z3375⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z5744 u60 60) u124 124),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u98 Z1755 98),Z6863,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u113 Z2549 113),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3797,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5958,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1818,Z7039,Z1818,Z1818⟩,(R u113 Z2602 113)⟩,⟨⟨Z261,Z4858,Z261,Z261⟩,⟨Z1160,Z6136,Z1160,Z1160⟩,⟨Z2030,Z7697,Z2030,Z2030⟩,(R u120 Z2820 120)⟩,⟨⟨(R u24 Z369 24),(R (R Z5000 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1368,Z6414,Z1368,Z1368⟩,Z2236,Z3051⟩,⟨⟨(R Z563 u76 76),Z5464,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),Z6662,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1023 84),Z6004,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1850,Z7138,Z1850,Z1850⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z284,(R (R Z4919 u12 12) u76 76),Z284,Z284⟩,⟨(R u24 Z1203 24),Z6180,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,Z7774,Z2083,Z2083⟩,Z2893⟩,⟨⟨(R u1 Z420 1),(R (R Z5023 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1395,Z6504,Z1395,Z1395⟩,Z2270,Z3263⟩,⟨⟨(R u80 Z711 80),Z5541,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1556 29),Z6724,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2459 u16 16) u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4734 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z6040,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z7313,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2742⟩,⟨⟨Z300,(R (R Z4954 u12 12) u76 76),Z300,Z300⟩,⟨(R u93 Z1293 93),Z6252,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u98 Z2164 98),(R Z2970 u60 60)⟩,⟨⟨Z495,(R (R Z5099 u60 60) u124 124),Z495,Z495⟩,⟨Z1414,Z6582,Z1414,Z1414⟩,(R u109 Z2319 109),Z3331⟩,⟨⟨(R u80 Z811 80),(R (R Z5644 u60 60) u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1606,Z6833,Z1606,Z1606⟩,(R u113 Z2508 113),Z3642⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4769,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1131,Z6084,Z1131,Z1131⟩,⟨Z1965,Z7539,Z1965,Z1965⟩,(R u120 Z2776 120)⟩,⟨⟨Z343,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),Z343,Z343⟩,⟨Z1346,Z6368,Z1346,Z1346⟩,Z2205,Z3017⟩,⟨⟨Z531,Z5224,Z531,Z531⟩,⟨(R u93 Z1489 93),Z6618,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2338 45),Z3417⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5777,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6876,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u113 (R u98 Z2554 98) 113),Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29554 ok29554)
