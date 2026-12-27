import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s39994 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1720444884026638398) (lf 130853024677926) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1135014320561684532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 7896017207143898185774) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 9298167936022699835476) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3408183) (lf 114362497499206) (lf 13624270987)) (node (lf 1450033) (lf 14228414548) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 100067638165556) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 108860778528776) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670533) (lf 3244399) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 9150359765465805717532) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 8855355989767643299894) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 81373390077966) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351717) (lf 810742501865848876) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 9150395803058917769260) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 131954818023496) (lf 8389369885) (lf 8389369885)) (node (lf 69827109511271) (lf 107762072190996) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 127555160834096) (lf 2483101701)) (node (lf 130303739125901) (lf 1080963977066709046) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172896167502018) (lf 7896071250339426730030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 9298276029010826690656) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 3195205) (lf 1704016) (lf 112711552966797)) (node (lf 16174686383) (lf 16912769148) (lf 16174686383) (lf 16174686383)) (node (lf 100344237589254090412032012) (lf 7896107282434980642868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 6493893502061884063756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145171) (lf 3539321) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 7896026204447548293148) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 9298122883533751631926) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 91268994875406) (lf 7986913395) (lf 7986913395))) (node (node (lf 10847144912193109418018) (lf 1144008874291871788) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8389107757) (lf 8855301941074556616748) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 116561923440716) (lf 778327) (lf 778327)) (node (lf 136905775308983) (lf 7305703369191469744150) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 107764488110136) (lf 13221666949)) (node (lf 26941189349415) (lf 1080969471201927232) (lf 26941189349415) (lf 26941189349415)) (node (lf 963880284776317062) (lf 8855355985369596788782) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960349040712) (lf 78074452492296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11678113926) (lf 3539285) (lf 8781713156148537688168) (lf 11678113926)) (node (lf 8929043885775664726162) (lf 1080981571400237142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 131953475846196) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574827) (lf 7674593209172499939340) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1286173) (lf 100066497421366) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 9371846814931498893376) (lf 122609976533143) (lf 122609976533143)) (node (lf 64329148440629) (lf 107761669537806) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 11879637129) (lf 963865988708352046) (lf 11879637129) (lf 11879637129)) (node (lf 8523358271) (lf 8265060173910305767468) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 8855446073854818779212) (lf 942181) (lf 942181)) (node (lf 66528440393785) (lf 134150485868566) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 108864805060676) (lf 11208417415)) (node (lf 105015240155279) (lf 13691543628) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614661) (lf 8265105211006091182126) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 96766150443016) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1135039060579942512) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 9372026952319524274228) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374702) (lf 8560226075896518934540) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 157236471513102) (lf 954852741669879836) (lf 157236471513102) (lf 157236471513102)) (node (lf 136901614297269) (lf 95669054717996) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 9150548936441364922432) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 129751902421006) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1044936280432230564) (lf 918833285130903604) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 11806208975238779568176) (lf 9150548925446248644652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 131955757547606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905574121656) (lf 135250937036836) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 1335429) (lf 140204243271870) (lf 9002839867066505691184) (lf 1335429)) (node (lf 59926672416805) (lf 900827140072210486) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 9371756733043346669614) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8855446079352376918102) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005387) (lf 3359035) (lf 114362497499206) (lf 3020005387)) (node (lf 4362477615) (lf 14362632278) (lf 4362477615) (lf 4362477615)) (node (lf 13758980235) (lf 9150404814656219037748) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 9002947931467330224136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954862087519248530) (lf 3408241) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633258023) (lf 95667980976156) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 116560447045686) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 6789077437138304417806) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773348927598900822020) (lf 900827139401121836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564843) (lf 7527091331768779194412) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 7896161336625625464904) (lf 15101304989) (lf 15101304989)) (node (lf 69826975260759) (lf 114359142055956) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 1441840) (lf 4630618117)) (node (lf 130304812916909) (lf 1144014371850010678) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670172895966150788) (lf 7527172397661583638574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 9372063014101892137072) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3293511) (lf 8781713142954398154832) (lf 918828892453707914)) (node (lf 132504104607917) (lf 17046683715) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114897932) (lf 9371846808334429126708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 6051198665889813790732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117659959222418) (lf 3391869) (lf 117659959222418) (lf 117659959222418)) (node (lf 135802102669479) (lf 8855301932278463594524) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 9298167919530025418806) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662547) (lf 7674638246268285353998) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745419399) (lf 819750800632234030) (lf 11745419399) (lf 11745419399)) (node (lf 12953559197) (lf 7527172396562072010796) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 136353133035596) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 96767089967126) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 8560226100085774745656) (lf 1543626759)) (node (lf 61026184060967) (lf 1144019869408149568) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 116559910174766) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 9002686722688942260232) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288457225) (lf 3490135) (lf 134156257230956) (lf 3288457225)) (node (lf 64324987412517) (lf 1144031961552699459) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 8265096207105371308084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995246) (lf 96766418878476) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1279072875734867980) (lf 810737553593761820) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 3825655861) (lf 138548935098396) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 9150503900445091135552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305913909) (lf 8560181040999756775438) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15637733513) (lf 1080959579020197934) (lf 15637733513) (lf 15637733513)) (node (lf 516143) (lf 9371864818334892130348) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 9150666036628746534988) (lf 1990885) (lf 1990885)) (node (lf 1693419988264583224) (lf 130851950936086) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 73733) (lf 3457325) (lf 8781587035567761784900) (lf 73733)) (node (lf 131403384971431) (lf 954875276826345539) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 9371909855430677545006) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 7674674271766769500168) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1135043456478969976) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 7896071254737473241142) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946281) (lf 114358605185036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1835164) (lf 1008892084880957468) (lf 1835164) (lf 1835164)) (node (lf 12953526453) (lf 8855220876281263800364) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 9372026958916594040896) (lf 1728715) (lf 1728715)) (node (lf 139104664461525) (lf 6493929535256949604372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1044936280432214152) (lf 12080144436) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1441187618913452080) (lf 9150593961442522431532) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258181) (lf 131956428636256) (lf 7047258181) (lf 7047258181)) (node (lf 1711436585662906428) (lf 134151425392676) (lf 1711436585662906428) (lf 1711436585662906428))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 108863462883376) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 12215148598) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115941660810297348) (lf 8264961095818015064110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 9298239994716249522262) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167751181) (lf 3350935) (lf 1622086) (lf 5167751181)) (node (lf 62126769446957) (lf 15033983072) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921925) (lf 7527136372163099492404) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 134149546344456) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 6715425576528734748700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509764628) (lf 136351656640566) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057660081) (lf 8781325797102559870990) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12148056197) (lf 954857689941966892) (lf 12148056197) (lf 12148056197)) (node (lf 4362575925) (lf 9150404810258172526636) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 8855401035659521736776) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672243) (lf 129752305074196) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 8781713125362212110384) (lf 9463472261)) (node (lf 130304812884109) (lf 12885426211) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736542807803314182) (lf 8265042160611307880494) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 6789032397843495747592) (lf 16577781927) (lf 16577781927))) (node (node (lf 122891) (lf 3375437) (lf 135253889826896) (lf 122891)) (node (lf 3691421747) (lf 1117009266760155220) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871749) (lf 8265060178308352278580) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 81373255860236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825393685) (lf 3506557) (lf 3825393685) (lf 3825393685)) (node (lf 135801968418967) (lf 112160655638556) (lf 135801968418967) (lf 135801968418967)) (node (lf 12617996332616565440534) (lf 9372062982216054931510) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16309182643) (lf 9002803819577788989454) (lf 16309182643) (lf 16309182643))) (node (node (lf 100617059360903) (lf 900827139535339566) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091061) (lf 8265042159511796252716) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818524) (lf 8855392030659290234956) (lf 193520556818524) (lf 193520556818524)) (node (lf 9372063017957968363734) (lf 8560117995003019984918) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 1507384) (lf 4765048839)) (node (lf 61026049777679) (lf 13422362691) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 136351119769646) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016103) (lf 90169080578056) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435924489) (lf 3440987) (lf 5435924489) (lf 5435924489)) (node (lf 93091568025198314593337380) (lf 1135030262339436640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 9150548929844295155764) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 101164465455116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832345237) (lf 900809546141335580) (lf 14832345237) (lf 14832345237)) (node (lf 8120639543) (lf 9371909845535072895004) (lf 8120639543) (lf 8120639543)) (node (lf 778333) (lf 117660629778496) (lf 778333) (lf 778333)) (node (lf 139104933028083) (lf 114358739402766) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416491657) (lf 1135002774548742190) (lf 12416491657) (lf 12416491657)) (node (lf 12953575599) (lf 131952938975276) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 9372062994310682837068) (lf 1990887) (lf 1990887)) (node (lf 136905775554745) (lf 9002803831672416895012) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13490004101) (lf 3506479) (lf 129755526299716) (lf 13490004101)) (node (lf 131403384938639) (lf 1080976073842098252) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 9371954891426951331886) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 1144052852273938499) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 109963377180726) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913457) (lf 135249326424076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 303139) (lf 1116978477548462108) (lf 303139) (lf 303139)) (node (lf 1116998273120780468) (lf 6715425585324827770924) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 7822338331533634011208) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513108) (lf 96766955749396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745468587) (lf 963869287243235380) (lf 11745468587) (lf 11745468587)) (node (lf 12953559217) (lf 9298239971626505338924) (lf 12953559217) (lf 12953559217)) (node (lf 7315693605) (lf 136355548954736) (lf 7315693605) (lf 7315693605)) (node (lf 139104597410012) (lf 101166210285606) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 8560226095687728234544) (lf 1597579)) (node (lf 97318390292645) (lf 954863182198366262) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713432342661) (lf 9371765740242601426990) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 9372081014206750490710) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835723) (lf 3473729) (lf 127557308317776) (lf 112711552835723)) (node (lf 11879702701) (lf 16643981347) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 9371810779537410097204) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 129751499767816) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 450583) (lf 3342711) (lf 450583) (lf 450583)) (node (lf 93696104730988573316399126) (lf 7896017197248293535772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 8855392018564662329398) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 90169483231246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 125906229436549) (lf 1080971124496269356) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094074925) (lf 7527136367765052981292) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 9371954905720602493000) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672215) (lf 90170020102166) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 135251742343216) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 954868685058244672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118210990497927) (lf 9371846805035894243374) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 6051171642093026263048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95667109314694) (lf 3178833) (lf 1949806) (lf 95667109314694)) (node (lf 16308936883) (lf 1144030864524427348) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 9371864822732938641460) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 82472767504396) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153933104447496) (lf 3408255) (lf 153933104447496) (lf 153933104447496)) (node (lf 7010591510958326464662) (lf 9150503880653881835548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 7896107289032050409536) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306159701) (lf 7674674275065304383502) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416508069) (lf 11677491246) (lf 12416508069) (lf 12416508069)) (node (lf 1564735) (lf 9371846803936382615596) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 8855401037858544992332) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957162926262) (lf 108861718052886) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 134152767569976) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 1117002671837872200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120437257) (lf 8855392014166615818286) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145189) (lf 9002758780282980319240) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023080049508360) (lf 3375457) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93091568025198314593222676) (lf 1144037463741677664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 9150593965840568942644) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 107761535320076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4228046863) (lf 918841536836894748) (lf 4228046863) (lf 4228046863)) (node (lf 8120705081) (lf 6715398563727063498796) (lf 8120705081) (lf 8120705081)) (node (lf 778315) (lf 138551351017536) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 134149948997646) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15637881009) (lf 819754099167117364) (lf 15637881009) (lf 15637881009)) (node (lf 17114325167) (lf 8265096202707324796972) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 136353669906516) (lf 1925315) (lf 1925315)) (node (lf 1121531563521933496) (lf 108862657576996) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9597722763) (lf 3391797) (lf 129755526299716) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1135019269370642508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 9298276001523035996206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3342697) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 112162400469046) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 6124985643284297842702) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351843) (lf 1144000075715338268) (lf 1351843) (lf 1351843)) (node (lf 516147) (lf 98967589650476) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 9371864833728054919240) (lf 8389369941) (lf 8389369941)) (node (lf 9298262528114529304756) (lf 9002803822876323872788) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15772016811) (lf 1080971125033140276) (lf 15772016811) (lf 15772016811)) (node (lf 581699) (lf 6715425586424339398702) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 139654620758136) (lf 15906709733) (lf 15906709733)) (node (lf 1139544861982818492) (lf 8707800042780114944038) (lf 1139544861982818492) (lf 1139544861982818492)))))) (node (node (node (node (node (lf 1106053) (lf 14093884494345342271550) (lf 7305739412282139934768) (lf 1106053)) (node (lf 26941055131661) (lf 1144013272338382900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 8264952088618760306734) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 9371954912317672259668) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3424567) (lf 8560226107782356140102) (lf 13624500363)) (node (lf 35737416622125) (lf 14227767363) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181279307) (lf 7896026217641687826484) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662989) (lf 114358336749576) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 9371720694350722990108) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 9150503894947532996662) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 8559955861018387841038) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29140078338053) (lf 819749701120606252) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 136352864600136) (lf 15101305045) (lf 15101305045)) (node (lf 69827109511255) (lf 108861583835156) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 130853695766576) (lf 4630585349)) (node (lf 103915728511141) (lf 1080971125167358006) (lf 103915728511141) (lf 103915728511141)) (node (lf 7822338331541218279556) (lf 8265006131814288850990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 9372063005305799114848) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 3293509) (lf 8707908152260916215888) (lf 774704907278172292)) (node (lf 132504104607919) (lf 16912449603) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827885064449117683724) (lf 8265042163909842763828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 7674485122781442850828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145159) (lf 3187075) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091735) (lf 8264961085922410414108) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 9371909859828724056118) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986896947) (lf 6789194530728616263694) (lf 7986896947) (lf 7986896947))) (node (node (lf 10847144907794593103878) (lf 1144021519279570988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8389107741) (lf 9150449846254446313516) (lf 8389107741) (lf 8389107741)) (node (lf 1040479) (lf 117661435084876) (lf 1040479) (lf 1040479)) (node (lf 140204310421719) (lf 7674638250666331865110) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 108863999754296) (lf 13221798021)) (node (lf 26941189349391) (lf 1080971125838446656) (lf 26941189349391) (lf 26941189349391)) (node (lf 1035937878814244998) (lf 9150503890549486485550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196222757368004680) (lf 78074452492296) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1006739465) (lf 3359063) (lf 129757942218856) (lf 1006739465)) (node (lf 1482805) (lf 1117010366271782998) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 136351522422836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 91268860657676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1279055281468375052) (lf 774708756574732316) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 112163071557696) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 8781532962685419290638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15637815463) (lf 963877534318641198) (lf 15637815463) (lf 15637815463)) (node (lf 4228309039) (lf 8855355984270085161004) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 9150593979034708475980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440295481) (lf 135249997512726) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13355901063) (lf 3375405) (lf 114362363281476) (lf 13355901063)) (node (lf 131404458762415) (lf 13690830915) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147973) (lf 8855401021365870575662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712081641) (lf 96766150443016) (lf 16712081641) (lf 16712081641))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 1144046257687216240) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 9372062981116543303732) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 8707800028486463782924) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1288081174635397134) (lf 954848888547205148) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12953526455) (lf 7822203208151649861676) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 9371909865326282195008) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 130851414065166) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1044931881714614408) (lf 918841538447507508) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1441187619047702584) (lf 9298122878036193493036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 136353804124246) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 1343524) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 140204243140798) (lf 101166881374256) (lf 1597573)) (node (lf 59926672416781) (lf 918834390481076278) (lf 59926672416781) (lf 59926672416781)) (node (lf 55531042086981) (lf 100067235512366) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 9150593984532266614870) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167489029) (lf 3391803) (lf 127556637229126) (lf 5167489029)) (node (lf 62126769446959) (lf 14362001475) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772246155) (lf 9297978767246163886132) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429645) (lf 114358336749576) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 954862087049461892) (lf 3457393) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633258007) (lf 8855220867485170778140) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509879364) (lf 117659958689846) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507191877809) (lf 7305586271203111387150) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12148121765) (lf 918841537910636588) (lf 12148121765) (lf 12148121765)) (node (lf 1466539) (lf 100067101294636) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 8855392028460266979400) (lf 14832804045) (lf 14832804045)) (node (lf 69826975031351) (lf 134150351650836) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 3408145) (lf 8707908134668730171440) (lf 2483200005)) (node (lf 130304007577741) (lf 918839888039215168) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630279) (lf 109962840309806) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9372081028500401651824) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3457353) (lf 129756331606096) (lf 7527046286980775231620)) (node (lf 16174817457) (lf 17047249022) (lf 16174817457) (lf 16174817457)) (node (lf 114912724082885) (lf 112162266251316) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 6493920523659648335884) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870385950048390) (lf 3416479) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669463) (lf 7527172387765978988572) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 9371954895824997842998) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 96766553096206) (lf 16443662515) (lf 16443662515))) (node (node (lf 15503581351) (lf 878301994572759086) (lf 15503581351) (lf 15503581351)) (node (lf 16980123837) (lf 109962706092076) (lf 16980123837) (lf 16980123837)) (node (lf 139653010940118) (lf 138552156323916) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204310323383) (lf 7231952421693516349462) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 114361557975096) (lf 2617368583)) (node (lf 61027123601455) (lf 1144019866924638272) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120453701) (lf 117659421818926) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 82472499068936) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435940873) (lf 3539287) (lf 135255768875116) (lf 5435940873)) (node (lf 31339638464533) (lf 1080987066810892384) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 8855392017465150701620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 9002803818478277361676) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10478164998020038557708) (lf 819744752848519196) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524279136309) (lf 139648446742556) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108003719927611542) (lf 9298077853035035983936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329300533) (lf 8781541969884674048014) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12416589989) (lf 1080971124630487086) (lf 12416589989) (lf 12416589989)) (node (lf 8523341871) (lf 116559775957036) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 9298239989218691383372) (lf 1876163) (lf 1876163)) (node (lf 1693419988264484920) (lf 134150485868566) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4899020805) (lf 3359023) (lf 9002947964452679057476) (lf 4899020805)) (node (lf 131403384971407) (lf 954875284275494988) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 8855446057362144362542) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 101164197019656) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3228003) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 1135043458626453624) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 8265006136212335362102) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 127552744914956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1835200) (lf 1080953531236483100) (lf 1835200) (lf 1835200)) (node (lf 136902151184565) (lf 9150368781461153497132) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060556353738) (lf 9372062987713613070400) (lf 122060556353738) (lf 122060556353738)) (node (lf 139104664461493) (lf 82473304375316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1400875) (lf 13087703092) (lf 1400875) (lf 1400875)) (node (lf 12953575609) (lf 9298167914032467279916) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 136354475212896) (lf 7047258149) (lf 7047258149)) (node (lf 1711436585126035516) (lf 7305703377987562766374) (lf 1711436585126035516) (lf 1711436585126035516))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 9002902917461288992816) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 12214362166) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115943859833552900) (lf 8855256906177794457646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 9372026971011221946454) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3375425) (lf 129755660517446) (lf 42334217805837)) (node (lf 7583703085) (lf 16107462768) (lf 7583703085) (lf 7583703085)) (node (lf 59928820162635) (lf 105565196386356) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 135249057988616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 188435) (lf 3309941) (lf 188435) (lf 188435)) (node (lf 93696104730989123407855638) (lf 7379508363183486566428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 138550679928886) (lf 134704470319301) (lf 134704470319301)) (node (lf 132506789224625) (lf 82472901722126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15369412773) (lf 1008900885470511148) (lf 15369412773) (lf 15369412773)) (node (lf 4362575917) (lf 9297978762848117375020) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 9298122893429356281928) (lf 14832738461) (lf 14832738461)) (node (lf 136905775538391) (lf 130851816718356) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 129754184122416) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 12886237248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 8855337970971087274030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959))) (node (node (lf 122887) (lf 3391821) (lf 135255500439656) (lf 122887)) (node (lf 92487031301390908245950482) (lf 1117009268907638868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 8855355988668131672116) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 6493929530858903093260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825393673) (lf 3539325) (lf 3825393673) (lf 3825393673)) (node (lf 135802505322663) (lf 7822338307344378200092) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672278) (lf 9372080996614564446262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1108019665060905138) (lf 9076590795872761413646) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 127005875364007) (lf 918829992434565166) (lf 127005875364007) (lf 127005875364007)) (node (lf 12684992669) (lf 8855337969871575646252) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 9150539935839179931724) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363702) (lf 9076626829067826954262) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 127555697705016) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 13423370312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120453641) (lf 138550143057966) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 90169080578056) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219405) (lf 3473755) (lf 5436219405) (lf 5436219405)) (node (lf 93091568025198314593337364) (lf 1135030259721961539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 9298122882434240004148) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 101164465455116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12684861581) (lf 900827138327379996) (lf 12684861581) (lf 12684861581)) (node (lf 4362543157) (lf 9150593952646429409308) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 123158187999296) (lf 761939) (lf 761939)) (node (lf 136905641320661) (lf 127552879132686) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15637880997) (lf 1135014320159031342) (lf 15637880997) (lf 15637880997)) (node (lf 17114341567) (lf 136350985551916) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 9372081008709192351820) (lf 1892547) (lf 1892547)) (node (lf 136905775456441) (lf 96768029491236) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 109960357789828) (lf 3178801) (lf 134153572876356) (lf 109960357789828)) (node (lf 131404458745999) (lf 1117004868713644108) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035209) (lf 9150666020136072118318) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 7674728314962298044424) (lf 15906726059) (lf 15906726059))) (node (node (lf 3557007381) (lf 3178857) (lf 3557007381) (lf 3557007381)) (node (lf 6936804533563976614036) (lf 1144052856904466556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 7896107283534492270646) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 1146892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 319523) (lf 1134996726765027356) (lf 319523) (lf 319523)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 7896125307828606435400) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618513076) (lf 8560081965106489327636) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11611234443) (lf 1008905283517022260) (lf 11611234443) (lf 11611234443)) (node (lf 12953526449) (lf 9372026947921477763116) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 138554572243056) (lf 7852564549) (lf 7852564549)) (node (lf 139104597409980) (lf 107763280150566) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 8707800048277673082928) (lf 1335443)) (node (lf 97318390292621) (lf 963870381587218467) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377215173) (lf 7379562416274619760686) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 9150666047623862812768) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3506497) (lf 129756331606096) (lf 95118293049477)) (node (lf 106114751783085) (lf 16644333688) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 7527172400960118521908) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 130851011411976) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 712727) (lf 3424633) (lf 712727) (lf 712727)) (node (lf 101717107957927) (lf 8264952078723155656732) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 8265105215404137693238) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 6494001589552452780046) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8412526040113556504708) (lf 1116987276527599660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 105564659515436) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 9298239987019668127816) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672183) (lf 91269531746326) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 7674728341350577111096) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 963875884313002048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127007083520135) (lf 112161863598126) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 6493893499862860808200) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597698182) (lf 3277139) (lf 135256305746036) (lf 9597698182)) (node (lf 12282388627) (lf 1144030862041055299) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 116560312827956) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 90169349013516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 153935386165268) (lf 3441023) (lf 153935386165268) (lf 153935386165268)) (node (lf 9076653869361651925158) (lf 9298077833243826683932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 8265042170506912530496) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306159669) (lf 101164599672846) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11208532105) (lf 13087653934) (lf 11208532105) (lf 11208532105)) (node (lf 4362592311) (lf 112161729380396) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 9150548943038434689100) (lf 15101305041) (lf 15101305041)) (node (lf 9372058511608756486326) (lf 114359276273686) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 7674737355146901635140) (lf 10134610055)) (node (lf 97318524510375) (lf 1135017070347386952) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 9150539919346505515054) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 6789194527430081380360) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023082331226124) (lf 3408225) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101716973740197) (lf 1117024659922944112) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965257) (lf 9298167918430513791028) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374758) (lf 7674737324360576057356) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 157234323701774) (lf 10940022812) (lf 157234323701774) (lf 157234323701774)) (node (lf 11511308769138242404404) (lf 7084333445201925619756) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 680011) (lf 139650862661696) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 135249460641806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15637815433) (lf 864790095440904244) (lf 15637815433) (lf 15637815433)) (node (lf 1144019871287656622) (lf 9371900847131911159852) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925283) (lf 138552693194836) (lf 1925283) (lf 1925283)) (node (lf 136905708437688) (lf 108862657576996) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 11476770955) (lf 3424565) (lf 130855037943876) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1144026466477916236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044945627757707400) (lf 9372062977818008420398) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1071986469458493610) (lf 7674737322161552801800) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339626131) (lf 3244397) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 7379472334386467536924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 7822338321638029361206) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 6789068429939049660430) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1368227) (lf 1144021518205829148) (lf 1368227) (lf 1368227)) (node (lf 516139) (lf 7896017206044386557996) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 116561655005256) (lf 6241820701) (lf 6241820701)) (node (lf 9298276040562678857908) (lf 96766955749396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15771984011) (lf 1116991674574110772) (lf 15771984011) (lf 15771984011)) (node (lf 614467) (lf 7379508373079091216430) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 139654889193596) (lf 16443580645) (lf 16443580645)) (node (lf 2089087) (lf 114360350015526) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 1138821) (lf 140204310388959) (lf 7674674293757002055728) (lf 1138821)) (node (lf 59926672416811) (lf 1144021519816441908) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728707) (lf 9150395804158429397038) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 9372026969911710318676) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820592747806859) (lf 3506487) (lf 8707800060372300988486) (lf 909820592747806859)) (node (lf 3288719405) (lf 14228676692) (lf 3288719405) (lf 3288719405)) (node (lf 12175328511995280900106) (lf 8264961099116549947444) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930637) (lf 8560226073697495678984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 810733704834072708) (lf 3309935) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 6715398554930970476572) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 9298077847537477845046) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 6124994650483552600078) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 55528894341157) (lf 878301994438541356) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 9371756731943835041836) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 138551887888456) (lf 15101305037) (lf 15101305037)) (node (lf 69827109511223) (lf 114359142055956) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 134152230699056) (lf 1409392645)) (node (lf 130304007577765) (lf 1116992774085738550) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412634141899923931268) (lf 8855301942174068244526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 9372081019704308629600) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 3162439) (lf 8781695128555888640080) (lf 918820095354028164)) (node (lf 12953460909) (lf 16913031292) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 8855337974269622157364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 78074720927756) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100065692762246) (lf 3219847) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802505339063) (lf 7527136358968959959068) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 8855446061760190873654) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13651122103080490516530) (lf 7231916388498450808846) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10847144912192639614982) (lf 810743601377476654) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559221) (lf 9298023798844391161900) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 123158993305676) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421687) (lf 96767089967126) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1105927) (lf 3359007) (lf 108863999754296) (lf 1105927)) (node (lf 61026184060971) (lf 1116998271643877440) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486466154191170060422) (lf 9298077843139431333934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044872) (lf 81372987424776) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3288457229) (lf 3408215) (lf 130857453863016) (lf 3288457229)) (node (lf 31339638579237) (lf 1135024764781297750) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 138550545711156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 6789194529629104635916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1279072873654419468) (lf 878296495806578716) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1515577) (lf 131951865233436) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 7822338327135587500096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867061) (lf 107761669537806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416508041) (lf 1008901984982138926) (lf 12416508041) (lf 12416508041)) (node (lf 516151) (lf 9150503889449974857772) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 9298167931624653324364) (lf 1892581) (lf 1892581)) (node (lf 66528306077753) (lf 1228822) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 8560226106682844512324) (lf 13356032135)) (node (lf 131403519221903) (lf 13691805772) (lf 131403519221903) (lf 131403519221903)) (node (lf 110514274869385) (lf 9150548926545760272430) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 7231952413996934955016) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1144046255204073539) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 9372080995515052818484) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 8781587004781436207116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15101075613) (lf 954870333855924252) (lf 15101075613) (lf 15101075613)) (node (lf 136902151184567) (lf 7895990184446622285868) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 9150666030031676768320) (lf 1827027) (lf 1827027)) (node (lf 136905641205941) (lf 134149948997646) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1044936279761125512) (lf 12080021539) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1441187619047702576) (lf 9371909854331165917228) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 138552827412566) (lf 7315726437) (lf 7315726437)) (node (lf 1711436585663037532) (lf 129753378816036) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1138823) (lf 140203706269886) (lf 107763951239216) (lf 1138823)) (node (lf 59926403915789) (lf 918834384642531382) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412128261) (lf 7822239238048180518958) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 9371954913417183887446) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3020136461) (lf 3506491) (lf 129755660517446) (lf 3020136461)) (node (lf 7583703087) (lf 14362894422) (lf 7583703087) (lf 7583703087)) (node (lf 1053954476615417994) (lf 9371765743541136310324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429613) (lf 127552476479496) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 9297942725255005323292) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 123157516910646) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507057856721) (lf 82472901722126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11611185285) (lf 11544059948) (lf 11611185285) (lf 11611185285)) (node (lf 104466222563498) (lf 7896026213243641315372) (lf 104466222563498) (lf 104466222563498)) (node (lf 16980353237) (lf 9298113886230101524552) (lf 16980353237) (lf 16980353237)) (node (lf 113038991888536552793096246) (lf 1212436) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 8781695110963702595632) (lf 4630683653)) (node (lf 130304812884133) (lf 918839882200670272) (lf 130304812884133) (lf 130304812884133)) (node (lf 56630687899719) (lf 7822320302841473335342) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 5239505895649074839560) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 3244363) (lf 130855843250256) (lf 918828892453707908)) (node (lf 1080969475564880044) (lf 1008922877850550356) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323595) (lf 7822338320538517733428) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 7674512144379207122956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117659959222406) (lf 3441021) (lf 117659959222406) (lf 117659959222406)) (node (lf 100617327796375) (lf 109961632350236) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 9150666024534118629430) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8560081961807954444302) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282290311) (lf 864786796906020910) (lf 12282290311) (lf 12282290311)) (node (lf 12685058221) (lf 7822320301741961707564) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 139651667968076) (lf 1843297) (lf 1843297)) (node (lf 140204310192311) (lf 7674674279463350894614) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 129754720993336) (lf 2617434119)) (node (lf 61026184060943) (lf 918844288233209928) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259987013) (lf 123156980039726) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 7231862342004387381256) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436219407) (lf 3359067) (lf 134156391448686) (lf 5436219407)) (node (lf 64325255864357) (lf 1080987068958376032) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 9371900851529957670964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 96766418878476) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312397) (lf 819740898585133084) (lf 10537312397) (lf 10537312397)) (node (lf 4362543159) (lf 8265096193911231774748) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 9371864829330008408128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329169461) (lf 114358739402766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11879620745) (lf 1116988376039227438) (lf 11879620745) (lf 11879620745)) (node (lf 1040447) (lf 117659287601196) (lf 1040447) (lf 1040447)) (node (lf 1876131) (lf 9372026965513663807564) (lf 1876131) (lf 1876131)) (node (lf 1693419988130267192) (lf 135249997512726) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 598025) (lf 3408175) (lf 114362363281476) (lf 598025)) (node (lf 105015105872015) (lf 963882476215304259) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035269) (lf 9150593962542034059310) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 8560117987306438590472) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161436819) (lf 3260771) (lf 14161436819) (lf 14161436819)) (node (lf 103915996881045) (lf 1144050655733727352) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430988) (lf 9150449851752004452406) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 129751768203276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15033958556) (lf 1080971123422527516) (lf 15033958556) (lf 15033958556)) (node (lf 16711622837) (lf 9297942734051098345516) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 9372081002112122585152) (lf 1810525) (lf 1810525)) (node (lf 139104664330421) (lf 9002749779680795328532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3154485291) (lf 954862087988478004) (lf 3154485291) (lf 3154485291)) (node (lf 12953575601) (lf 9371954890327439704108) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 138553498501216) (lf 7852630117) (lf 7852630117)) (node (lf 14020088509751603462204) (lf 96768163708966) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 108863462883376) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 13087719478) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747322053) (lf 9150404811357684154414) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 9298276023513268551766) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3408193) (lf 130855172161606) (lf 95118293049483)) (node (lf 7583834161) (lf 16107044931) (lf 7583834161) (lf 7583834161)) (node (lf 44535388921869) (lf 8265006135112823734324) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873101) (lf 1114120) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838659603) (lf 3252619) (lf 5838659603) (lf 5838659603)) (node (lf 93696104703966975552176150) (lf 7527082315773431414812) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 139650191573046) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 6493992582353198022670) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413499013) (lf 1008913530458210348) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 9371765739143089799212) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 9150593976835685220424) (lf 16980353181) (lf 16980353181)) (node (lf 136905775538359) (lf 134150351650836) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 130853695766576) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 12885450816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12027736550504384708614) (lf 9150485876150976970798) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 76974940848136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154239495) (lf 3457357) (lf 1900648) (lf 3154239495)) (node (lf 12282405043) (lf 1135023665269669972) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 9150503893848021368884) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 6789077436038792790028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825377289) (lf 3359103) (lf 3825377289) (lf 3825377289)) (node (lf 135802505322647) (lf 7896125283639350624284) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248573974) (lf 109964048269376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 96766553096206) (lf 2007157) (lf 2007157))) (node (node (lf 8486322024707295297670) (lf 11677319203) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091053) (lf 9150485875051465343020) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818512) (lf 9298113888429124780108) (lf 193520556818512) (lf 193520556818512)) (node (lf 9372063017957968232630) (lf 101165136543766) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 129754720993336) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 954873085252239432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259986953) (lf 139649654702126) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 6494001586253917896712) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436219401) (lf 3539291) (lf 5436219401) (lf 5436219401)) (node (lf 93091568007182266614972436) (lf 1135030264486920288) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510223437) (lf 9371909858729212428340) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735727) (lf 7674728317161321299980) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14832345229) (lf 918823944650850332) (lf 14832345229) (lf 14832345229)) (node (lf 66524816023605) (lf 9298239962830412316700) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 131954281152576) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 129751902421006) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15637717129) (lf 1144009973803499566) (lf 15637717129) (lf 15637717129)) (node (lf 12819292335) (lf 138550008840236) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 117661971955796) (lf 1892515) (lf 1892515)) (node (lf 136905641238713) (lf 101166076067876) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1138699) (lf 3277107) (lf 135253084520516) (lf 1138699)) (node (lf 7010555477762724118670) (lf 1117004865827602499) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747652) (lf 9298239972726016966702) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704491029) (lf 3211625) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424759972) (lf 6420241642551826022428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 8265042165009354391606) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 127552744914956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 352291) (lf 1135014318951071772) (lf 352291) (lf 352291)) (node (lf 499763) (lf 7379508371979579588652) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 8855355999663247949896) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040563618382004) (lf 8707655917696434176020) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15772000427) (lf 1008913530995081268) (lf 15772000427) (lf 15772000427)) (node (lf 869299194305118384) (lf 9372062976718496792620) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 139654083887216) (lf 7852564517) (lf 7852564517)) (node (lf 139104597278908) (lf 108862791794726) (lf 139104597278908) (lf 139104597278908))))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 8781587024572645507120) (lf 1597587)) (node (lf 130304007577771) (lf 1008906383028650038) (lf 130304007577771) (lf 130304007577771)) (node (lf 125908377247941) (lf 7527136368864564609070) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 9298240000213807661152) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 3522881) (lf 134154378182736) (lf 112710479093893)) (node (lf 132503030849709) (lf 16643981379) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 109963242962996) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 134149546344456) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838921751) (lf 3449251) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 7527091322972686172188) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 8855401025763917086774) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 6789149494732342476814) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1368103) (lf 1135001675037114412) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 7896071249239915102252) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 9372026963314640552008) (lf 794719) (lf 794719)) (node (lf 136905775440087) (lf 91269531746326) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 107764488110136) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1008911876090257472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127008023044231) (lf 7896125293534955274286) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642313) (lf 6789041405042750504968) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95667109314694) (lf 3391829) (lf 1998964) (lf 95667109314694)) (node (lf 16308953267) (lf 1144030866671910996) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 117659824472116) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 9002749775282748817420) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 153935386165256) (lf 3506559) (lf 153935386165256) (lf 153935386165256)) (node (lf 9076653869361651925142) (lf 9371864809538799108124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 8855337980866691924032) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415253) (lf 8560117990604973473806) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15637733541) (lf 954858789453594670) (lf 15637733541) (lf 15637733541)) (node (lf 4362592303) (lf 7822338316140471222316) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 9298122895628379537484) (lf 123709958095056) (lf 123709958095056)) (node (lf 2039929) (lf 114359276273686) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 108864805060676) (lf 11208351879)) (node (lf 131403519221931) (lf 1144024267454660680) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874249) (lf 9298113871936450363438) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 7305703361494888349704) (lf 16712016101) (lf 16712016101))) (node (node (lf 1225023082331226120) (lf 3440993) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101716973740181) (lf 1117024662070427760) (lf 101716973740181) (lf 101716973740181)) (node (lf 7584096337) (lf 9371954894725486215220) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017710) (lf 108861046964236) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 157236471185422) (lf 10469531676) (lf 157236471185422) (lf 157236471185422)) (node (lf 106115288719541) (lf 7379481350381815316524) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154291384394) (lf 8265096213702441074752) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 139104933028069) (lf 1163278) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15637880969) (lf 900827139937992756) (lf 15637880969) (lf 15637880969)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 139652204838996) (lf 1990851) (lf 1990851)) (node (lf 1121531563521933496) (lf 114360215797796) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13624254603) (lf 3506485) (lf 134153572876356) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1144026463994478659) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044949476249747592) (lf 9372080992216517935150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 94568469331996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 7896125297933001785398) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 7305577264003856629774) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 117661166649416) (lf 8389369933) (lf 8389369933)) (node (lf 2023543) (lf 101165002326036) (lf 2023543) (lf 2023543))) (node (node (lf 8633859947400709554314) (lf 1116999922052169780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 7527082325669036064814) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 8855446078252865290324) (lf 15638241477) (lf 15638241477)) (node (lf 1720444884563640382) (lf 135251071254566) (lf 1720444884563640382) (lf 1720444884563640382)))))) (node (node (node (node (node (lf 1204357) (lf 140204243271902) (lf 101166881374256) (lf 1204357)) (node (lf 26941055082509) (lf 864791194952532022) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 9297969756748374245422) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 9372062998708729348180) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3277113) (lf 9002947965552190685254) (lf 1155085)) (node (lf 62125695688749) (lf 14362001443) (lf 62125695688749) (lf 62125695688749)) (node (lf 15772262603) (lf 8855256909476329340980) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 8707800026287440527368) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954848892909928580) (lf 3375473) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 7527055294175667142684) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 9371864823832450269238) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 6493929531958414721038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10773348923200854310916) (lf 864785697394393132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 139651399532616) (lf 16980386013) (lf 16980386013)) (node (lf 66528440148023) (lf 9002947938064399990804) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 135251742343216) (lf 2483134469)) (node (lf 103915728511117) (lf 1135007172595253302) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670170696942895236) (lf 9371810776238875213870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 9298276037806919712880) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3211591) (lf 127557308317776) (lf 918828891447050372)) (node (lf 16174686381) (lf 17046986878) (lf 16174686381) (lf 16174686381)) (node (lf 100344827939107644646129676) (lf 9298059832039456702516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091565) (lf 78074720927756) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117657878806662) (lf 3375485) (lf 117657878806662) (lf 117657878806662)) (node (lf 101717107859607) (lf 105563585773596) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 9150593966940080570422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 7305703364793423233038) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282355879) (lf 878300895061114926) (lf 12282355879) (lf 12282355879)) (node (lf 12953559213) (lf 9371810775139363586092) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 131955086458956) (lf 17114603743) (lf 17114603743)) (node (lf 135805995245751) (lf 9076590800270807924758) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 114361557975096) (lf 2617319431)) (node (lf 26941189316623) (lf 1135012670153392192) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035945575395639430) (lf 9371864819434403758126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860028488) (lf 82472499068936) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5435940877) (lf 3424599) (lf 130857722298476) (lf 5435940877)) (node (lf 29140480991253) (lf 1135024766928781398) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 139650057355316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 7674638245168773726220) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1279072875734867988) (lf 783715955829489692) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 35737953558581) (lf 136349911810076) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 7896125303430559924288) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306044981) (lf 108861181181966) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15637880999) (lf 1008913530592428078) (lf 15637880999) (lf 15637880999)) (node (lf 8523341879) (lf 9298077842039919706156) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 9371954907919625748556) (lf 1925349) (lf 1925349)) (node (lf 1693419988264583272) (lf 127553416003606) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1122313) (lf 3440941) (lf 8707800059272789360708) (lf 1122313)) (node (lf 96218744414351) (lf 954875282128011340) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035271) (lf 9298122879135705120814) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016073) (lf 7305739390291907379208) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161191059) (lf 3162467) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1144046259834699888) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 105565330604086) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 9002947933666353479692) (lf 1974385) (lf 1974385))) (node (node (lf 1573020) (lf 963856087936163868) (lf 1573020) (lf 1573020)) (node (lf 16711622839) (lf 8264925065921484406828) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 9298239982621621616704) (lf 1827019) (lf 1827019)) (node (lf 136905641074869) (lf 6124994653782087483412) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1044936280432230536) (lf 12080930868) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1441187619047669808) (lf 8855446056262632734764) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 139652339056726) (lf 7852597349) (lf 7852597349)) (node (lf 1711436585663037500) (lf 130852890460196) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 1204359) (lf 1148553160883421374) (lf 107763951239216) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 12214255651) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 7896026214343152943150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 9150666042126304673878) (lf 1892455) (lf 1892455))) (node (node (lf 5167620109) (lf 3522875) (lf 134153707094086) (lf 5167620109)) (node (lf 4362477613) (lf 15033172035) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 7379562419573154644020) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 129751499767816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248516) (lf 3539313) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93694038668630720082395158) (lf 9371729701549977747484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879316) (lf 131953610063926) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856689) (lf 8559964868217642598414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15369347237) (lf 13087637548) (lf 15369347237) (lf 15369347237)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 9371900862525073948744) (lf 14832803997) (lf 14832803997)) (node (lf 113039213249465437307715638) (lf 127553281785876) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4630814725) (lf 3490065) (lf 127555160834096) (lf 4630814725)) (node (lf 130303739076749) (lf 918841539252813888) (lf 130303739076749) (lf 130303739076749)) (node (lf 47833655336967) (lf 7896107279136445759534) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781959) (lf 6493884492663606050824) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3293515) (lf 134154378182736) (lf 1171471)) (node (lf 1466419) (lf 1080980471888609364) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 7896125296833490157620) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 81373255860236) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675913) (lf 3473789) (lf 1543675913) (lf 1543675913)) (node (lf 135801968418983) (lf 7822320292945868685340) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672326) (lf 9372026953419035902006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880243) (lf 8781442890692871716878) (lf 16577880243) (lf 16577880243))) (node (node (lf 15503646887) (lf 900815593925050414) (lf 15503646887) (lf 15503646887)) (node (lf 12685058205) (lf 7896107278036934131756) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 7896161338824648720460) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 135805189939383) (lf 101165136543766) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 135252279214136) (lf 4764917767)) (node (lf 25841409253391) (lf 13422362659) (lf 25841409253391) (lf 25841409253391)) (node (lf 40136939708425) (lf 131953073193006) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 7305649318299359805448) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288440841) (lf 3391835) (lf 3288440841) (lf 3288440841)) (node (lf 64324987297813) (lf 1117015863829921888) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 8265105214304626065460) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 7674674273965792755724) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12684861589) (lf 864780749122306076) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023607) (lf 8855392004271011168284) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 116561118134336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389300) (lf 8781587005880947834894) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15637815461) (lf 1116999921649516590) (lf 15637815461) (lf 15637815461)) (node (lf 12953575607) (lf 123156845821996) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 9298276018015710412876) (lf 1925351) (lf 1925351)) (node (lf 136905775554793) (lf 96768029491236) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13490004103) (lf 3457327) (lf 127556503011396) (lf 13490004103)) (node (lf 131404458746023) (lf 1008918473160097859) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455598217) (lf 9298167915131978907694) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 9002839845076273135624) (lf 16040960235) (lf 16040960235))) (node (node (lf 945853788350218387) (lf 3309923) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702859460757) (lf 1144052854756982908) (lf 134702859460757) (lf 134702859460757)) (node (lf 131956429430984) (lf 9371810780636921724982) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913489) (lf 134149814779916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1335331) (lf 1116982328255512604) (lf 1335331) (lf 1335331)) (node (lf 16711688377) (lf 9371729710346070769708) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 112163608428616) (lf 6510321749) (lf 6510321749)) (node (lf 134705544077493) (lf 7674638249566820237332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7181017131) (lf 954870335466537012) (lf 7181017131) (lf 7181017131)) (node (lf 12953559225) (lf 9150666019036560490540) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 139653010145376) (lf 7315693637) (lf 7315693637)) (node (lf 139104664527037) (lf 96768163708966) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 114361021104176) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 954863187500105782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125907840344261) (lf 9297978763947629002798) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 9372062999808240975958) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3440961) (lf 134153707094086) (lf 112710479093899)) (node (lf 11216124835161333678124) (lf 16107724912) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 42336231399437) (lf 9150449850652492824628) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 127552476479496) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 188423) (lf 3277175) (lf 188423) (lf 188423)) (node (lf 93696104730989123407757334) (lf 98966515908636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 8265096208204882935862) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587504) (lf 7231862345302922264590) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 125906229502117) (lf 1080958479508570156) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389140541) (lf 7379562415175108132908) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 9298167929425630068808) (lf 1826911) (lf 1826911)) (node (lf 140204444672231) (lf 135249863294996) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 134152230699056) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 13087801408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023060679) (lf 9298059828740921819182) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 385039) (lf 3539277) (lf 1933420) (lf 385039)) (node (lf 12148170899) (lf 1135023667417153620) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 9298077846437966217268) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 7674521151578461880332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261038683465875464) (lf 3383707) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135801968320663) (lf 8265060165114212745244) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 7822320312737077985344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867123) (lf 7305739393590442262542) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11879637157) (lf 11678277678) (lf 11879637157) (lf 11879637157)) (node (lf 16980091037) (lf 9298059827641410191404) (lf 16980091037) (lf 16980091037)) (node (lf 193520556802128) (lf 9371900864724097204300) (lf 193520556802128) (lf 193520556802128)) (node (lf 9150697582724241866934) (lf 107762206408726) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 130854232637496) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 1080973874818842696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 8265096203806836424750) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 91268592222216) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225005487863463944) (lf 3318163) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93091568025196665124454420) (lf 1144037461594194016) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965261) (lf 8855446060660679245876) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 107761535320076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990895282651824268) (lf 918820090991370268) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8120639541) (lf 9298275991627431346204) (lf 8120639541) (lf 8120639541)) (node (lf 778323) (lf 136352327729216) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 130851414065166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416589961) (lf 1144021519413788718) (lf 12416589961) (lf 12416589961)) (node (lf 17114325175) (lf 139649520484396) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 131955623329876) (lf 1990891) (lf 1990891)) (node (lf 136905708437736) (lf 107763145932836) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1006739467) (lf 3375413) (lf 1605700) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1135019267223158860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936859236700815496) (lf 9372026949020989390894) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 9002893888271801679880) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704687637) (lf 3309929) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 6715389547731715719196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102158438002440724053245970) (lf 9371846809433940754486) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695729) (lf 129751768203276) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 417827) (lf 1144003926019784732) (lf 417827) (lf 417827)) (node (lf 499755) (lf 7527082324569524437036) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 9298077857433082495048) (lf 6241820749) (lf 6241820749)) (node (lf 9150688575524852891828) (lf 8781442893991406600212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11745452171) (lf 1080962877555081268) (lf 11745452171) (lf 11745452171)) (node (lf 565315) (lf 9372080991117006307372) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 138555109113976) (lf 6778560549) (lf 6778560549)) (node (lf 139104060407996) (lf 114360350015526) (lf 139104060407996) (lf 139104060407996))))) (node (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 114361021104176) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 1008913531129298998) (lf 130303739125925) (lf 130303739125925)) (node (lf 117111747289221) (lf 105564793733166) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 9372026976508780085344) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 3547567) (lf 135253889826896) (lf 112711552835717)) (node (lf 12953460911) (lf 16644595832) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 7822320306140008218676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 5534662810227242549260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838921751) (lf 3506553) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 9150548930943806783542) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085497268139327664) (lf 7305658328797149446158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10846928735012479320070) (lf 1135014320024813612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4094009373) (lf 8265006130714777223212) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9372081006510169096264) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440055) (lf 6789194535126662774806) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 8560172056890246201400) (lf 11074183301)) (node (lf 1433647) (lf 1080969474624847936) (lf 1433647) (lf 1433647)) (node (lf 1035945575462789314) (lf 8265060175009817395246) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196226605860044900) (lf 7674485120582419595272) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11678113930) (lf 3424597) (lf 2015350) (lf 11678113930)) (node (lf 16308920467) (lf 1080981569252753494) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 123157382692916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 153935386148872) (lf 3539327) (lf 153935386148872) (lf 153935386148872)) (node (lf 9076626847213796245654) (lf 116558702215196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 9298059838636526469184) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329415221) (lf 101164599672846) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12416589991) (lf 963865983540641827) (lf 12416589991) (lf 12416589991)) (node (lf 532543) (lf 7896125292435443646508) (lf 532543) (lf 532543)) (node (lf 843877) (lf 9371909871923351961676) (lf 843877) (lf 843877)) (node (lf 66528440393833) (lf 127553416003606) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 131403519221927) (lf 1144024269602144328) (lf 131403519221927) (lf 131403519221927)) (node (lf 12101532530700077006856) (lf 9371900848231422787630) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241481) (lf 7674638242969750470664) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023082331209736) (lf 3473761) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702591025331) (lf 1135039058432458864) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078755400) (lf 9298239976024551850036) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080995317913796782) (lf 114358605185036) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 157236471513110) (lf 13087506460) (lf 157236471513110) (lf 157236471513110)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 9371900858127027437632) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 127552879132686) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 828759099600830600) (lf 918833290969448500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 11806208975238779568176) (lf 8855401020266358947884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 123159664394326) (lf 1990819) (lf 1990819)) (node (lf 136905708339384) (lf 129753378816036) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11476787339) (lf 3359031) (lf 135253084520516) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1144026468625399884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249731208) (lf 7084369478396991160372) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478797) (lf 9002902895471056437256) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 3211631) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 7895981168451274506268) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 8265060179407863906358) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488510795824) (lf 7674512145478718750734) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1466531) (lf 878297596391964716) (lf 1466531) (lf 1466531)) (node (lf 1414164371881738282) (lf 8855247897879028072492) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241755165) (lf 123158724870216) (lf 6241755165) (lf 6241755165)) (node (lf 69827109511283) (lf 9002893894868871446548) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1417261) (lf 1135006073083625524) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 9150593983432754987092) (lf 15638241445) (lf 15638241445)) (node (lf 1720444884563509310) (lf 1359910) (lf 1720444884563509310) (lf 1720444884563509310)))))))
set_option maxRecDepth 524288 in
private def p39994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ae2eb86e4a4d3190c2189267914a23ca932c249034515363d986d70bc1152e2a585650a99460e0329182a4c713e42a452618e4e181c2f050f787fe43da92fc039029a485a1a0c89111f218fa19fc33f070e0d0292ec0310f71495e0b99256a4b7001c0018124a4b3000c09352578c2e01340d252558e4e1f443db443f880210fa929c05f08850bf63cc879b02510be617e838305f149462cd83cd249f1ffc096d0df02bd04a6096800f02511dee3cd85188eeb038c08246bd8ef617243ba46b98d7a171c35c524d89c21614266524b8afa02448ec868f042a49264978869921a21a2923c1ed04ad4916305819aa48714542b5524180f2028a91fc7270ee548f639386070ee548ee192831f071948e60488ee2a46f0f5419c523581c6049a919c60309821af2918c4dd09ae3692917c6032289061e0b88027041a061a916c0e3021548ae08182f6a45319bc35d522780f202e23dcc079014d1ed63da85d10f71489680d901d0dd24062911c17b036b18c40da44a987a212a2910c3ff0b061614214521f927e223e1bf889f111d4876189921b9276220e48e8882a43317443bc521780f2029290ac4fb0e65484e03c80baa42305f40f9801ea41f0c140d2520d80221782905c62108630fe4218520987f201442195207856a0e32902c17b0c5a1782761cec301a63fda901c6410346248e37188f290e7248c43948b9914a22e2900c1f104e947fe49688bf923a22fa494c3bd07c12076494881d11b616c248dc92d0f92207e40f891aa3fb0e5c3f3440f87ee103a452c923114947ee0b88186a3f3015403951f7873a1f9a8fac6230cd147ce1fb85e908ae103a8f8c6df23df07c41c651ed843a0e328f5c7290ad547a63b687f4815b038c08340a98152001405651e789aa036a8f2c58b082a13128f1c5a90f5a202a8f0c809065209f28efc3c50232057a8eec3d30f22202a8d5c3bd2355476e3b487570bc147661d0868f0fd5475e47088e3113547561e985a7101618a41d585870fee19bc8e551d38b4e4742254c1f1053609ea251c4a30aaa12a2878c57d0d0a43c28e8c3d31019473e29988c7109147362c887f6a3971fd43fb87270c021782087c2a30e2d04260848007021d47260208422902b005400780ba9027000440a8812a38f19d4246444780c6111a8e2c7911016159439951c38b66470640091bfa1ba236241ac91d1069111e20085430c5e111a8dec3d9101d46ee2fe84208a330f5c40445138a2614642b551b980fe099c05c51b7875205a22e0c78d0b82190a8dac16b0b12059a8d9c2bd071946c62c584c8a35f0ad419d4b01960202e28d6c041021546ae1cb83e49603005409343e987d22ce40488b00a3533d6c7a987c31e75221e4818886a34f13e42b544bd8c0612f42144913a34e190a40cc8191225469e42988f4a34b182c0218424a347235c45151a1824a005405c4853924a214a8cfc7270f6d4676233919b8c4e464a8ccc0e50719465e01f82f10215455e04080ba908b455c4224441880211028cad16d08f5464e2008442a32318ac3198276a30710048c1518f831a007a8bdd17b1089463635f827a904f209c422518b8176462600a8124a30f19bc36d5185836a18b4318880ea30718cc221518182f606d28bfc0e9024945f60718124a2f724dc46c5179820203f400f5177828205a28bac5d70ee545ce0f8827aa2e3162c290516f8c5e45b62008446a2d745642d95169880218cc223516782f618cc0da515b8d52456a8b2c58509c213128b1c6bf0dfd23ee48a88faa2c31c9c3b8515f8b0a13128aec58707621fda450c9251141230e49b88c2a2b7138c263486592562192413c82711b216ca8acd0ef11b5455e49b89269193238c46448c7903e231a8aac29f07e9454e45188d710ad45461d3912aa29f199c23f514d90f6247441e514b86de199c3ef51499142249447a51478e8a0e743f451458cde1ad249ac9350dfd450e43d891d125945060f88276a27f1894334513d83e21abc0c78234a27717143d951398ba2175c36d51378b8a171c36d5135a1a624c2899c0870cfa44aa49ac935126e241a485c6ff104320844855105873e4412891c39b224544c61a1912f871609fa896c17d02fe0e32895c1f1047144a614a828f1765449e1da86b10ff1449602d80baa24716043a287e8a24343ec1f1511f904220b406d511d912a20ee495883aa23743ec1f0482f9136036c411c823105d44660c583ad0465445e1cb8393176d4456169889510f324ac43c5113880610142b5511189ea143a887c4f50a65443614a83e4a21703c439a8522a213100431580630885441e3438214a20b160434387eaa2070ad4880c1f1075a0e3287fc581028d43f61aa874507c21f9c87dd0ef112943e62c087e8a1ef181c21348e790a21b8e49188588dc3435c1f340c18dc2173c37140bf817e0034060489d927e0f84412c8251139204640888e70b8521be486886ea1eb019c0f3486b926e21aa879c4f90a4543c637f87eb121243be4958928a1db014c05d50eb852a0efc874c3e521cf0584872c89321c724dc42250e182c2437e49e884d91c6213286ec9371269436e1c1833aa1b30eb411a50d7926a24dc44950d586f60852869c8231081434641d892b10550fa6046808f17890f9e1f4837307cd16de2ba8395028d16d62db85510b69433e1a683bb07cd) (ReplayFast.packedGroup 6 0x108a9a7c54122d94d362f5932ea697182c0218428a69301f48e3534783fa0e329a2c67703f94d0e2eb85c70eed4d060218426a4cf18443779266a52f010494b48ad894a22d445652658c3a4992920c14d24814cee166933aa67f018c8cd533d8bee103a999c62726654cee2fa8188a673121c33d5337856a0cf299ac05b24254cce2339244a5874b0c03953318df611443205267a4ce10c28a4c40f22921902997c027040e47ea996c02d05960622995c04d06060692994c8bf115d4c9e15a83d506794c962af8548a64705340b45321876608d298fc05325394c761c4823888870164221531b90a6062298cc0150215480e2348072899b185c90144c7898e158c2664fe184e218b48c04f999fc23e628ead1d523094c5e3dd85030e5e03ba98ac7510bc14bfe110867325fd4c4e1e783f4a62316c444588daa61f0ad4179530d857a4852985c1f90bc14c261938128a60f093436453058a3a10a2934c6150bd249a2981c5cf0d654c0633b92ff80f607f2580c62916014bf63b3851ea5f716142de52f987ae0e3297bc5ad02d14bd608c8d0aa5e7161c3f852f18b5a05aa2dbc83b0b6d4bbe02a9234a5db18ac8b64919809a2462975c5830a41480e8f086fb24054616014918499e7046c08c8cf2a5d300dc973c5fd08494b9615a82f4a5c700dc970c05900e53f862968fe0a577312c08f8c0a8c8f18943e792aa8c8b14842b484c48b7f191c2df8644a52f147487b527580b21102930c489010944c61ea9130a4970e2c1a152438002217a905c05523f2001c09351d5a2924752901c92323a947d6871815ea3e7185421851e180964aea8eac5e90c8118fe3df863ea343482c8c5d27524a5461624c91f2a27b1f8439387dea20f180c2124b01a2721ec249bd13723e924ae8779104923b18cc22249178c4e11123f7c6010fdd24562ba85b09223444c921454d8c521532486c3d723c1240e30b920291e30e8492548ef80b64682476c05b160123ae02d918a91c705ec8c248e18742441a46bc6ed252d23561ff926091a747548e9418982e20622209c3f70825067e0b9819e88670fe421941a382e6068a0d0c1730341227e14c913c886b0fe421a484f913e213a421c89f1085224647188e0906f238c41b481b9122206a43ac8d710e9000646b80009153235c45448b5921a22d2455c90d115520b6486882c90f7247443d472592561c92445c92b1115205e4958816916724ac459488d926e223243fc93710fd13de48184f68567240c15948d19206245a242c91509091c9648887248b8723c42e148cf91de170a466c8ed0b8522ee47585c28abb23542ae48af91a21572456c8d30ab92236466855c9117233c2ae44f7917613da242c8ad090921d6457848486ff22341bf481791160dfa159c8750565000640b80009037206c000527d8c5610fa929c05124f9491620092528be305e492241878be2061a905c0512415471e20191c6a3930ffc8e444bd87fe12f28ddc3ff237546e602e91b883fb05f40fe448d880612320cdc1790335108e1ff842288530ffc214444588021112160c17f058114162028504a1f30e8c87c442587fe1092210c3ff084124963178924a3c70f5c8f1516780ca459a8d2c3ff2349449e2c89126a5bf0e2c1c4833aa5bb069c05f52db89f2151296cc7270f7508f6171838c846f08dc1c2823ca5af11948c952d580b2464a118c23107194b4e082801501454b4602c92cf8c56464a966c66f0d654b2e19a8124a527180c949510387aa440a420c84106fe238c446486191222182964c03323f14b1e18d838ca58b014c03952c3800a02f2901c17304921bc490152c19246190295fc6290cde1782933d2670c8122f649588bca5231f4494852bda23a0f7a194c63106524952921d1eb0ad603ac2825233845648ca28dc51b2485170630985c0a53705cc12881a288230fdc20841a582e6069248cc1730c2e4a6a0dac06102f60cdc0da48f98c2e05cc0d288611122170647c89190b8149960b99264a577185c93d52b980be45b2948c7270c0e4a4295bc6710ad54ad6110838ca2d301948b445398a7e14e2492c40100c6150c22248e98d92170c47f892511d14ace2c58522a387166c8e152b182824abe1ee8166920324544805297841617bc24e9296911324dc444837ea517189c945527b82e649ea956c0a1020d4aae39387b0a553175c36f52a7806601ca221c4010c4e11ac22145298f420cfa292c5250ac214a2952c3a704654a8e3d0854a884f0ffc21352a18b8e1b7a439c5690ace151242cc87310b14a7e1c28274a53b00c4039529b86060692949c3ff007a4a4a94cc32b02510b7617282dd0719483e0b9920ea52f19ac3485295829a059a93ad27511514a4e2608424897f12fc259856aa51717f494545398a7215aa8f6c14d00720292199c7910bc10cbe19783330719228e49288e90b851fbe35986b70fde47b240cc81911454a4628e82eb0eed086e01c814d00f6086c051528f829a041a907c61f241d4a3633786b6a517118c334528987ee008c20852878cde1b7a942c7030c461b7a941c703230d4a0641d8846a4ff07e41c6527d82e618840d2527b848e068a93cc14d007202b21a0c34110c1089e113821b0719229e45088a6a4ef1ed43db862923a549d646b885ea4e7159c26152718bae1b72937c22b0982029a936c6290f76)) (q (ReplayFast.packedGroup 6 0x474495f880aaa1312ac2b55507879a438c86e85a329f6057c3be81110a9154161ec86d903564502350c57f0d41540e8d29293046554060d694ff80a6078aa7ec10102ad523615a8103291953ee1e687fea7470e8c2c0883b21de051c9d190f8a9f304448fa54f78af203d41d18146a9eb069c91b537f8b3e4dfaa79c7950f3e1a52a78c59f07821e0ca0f94dea9df169c1eb880aa9db161427285bca9d70e4c14783dea9d315eca2654c98afe5322a73c10329cb1d9c29154e3a9c2178415c9100a9c306ac3699140922b166448a54df86b20f9a8e7d1cf02bd53760b0936701b9536e2d0811b02bd46fe2d891bf0ffd4dae1ea936aa9b31d843f954d787160e0c0c58234a71f0eb49c793a6a9ab0e5c9c554d38b020522a68c4d701b5533e2bf808f299b036c414882b21c622cc9c48160a9971ac48e654c9811e0522a63c3d90daa2022199c797066553161be83bb07be0c061808252a98700ec117819a862f1804a424315862e0de418a54c187b202faa5fc0e526a54c160209304a97b19bc31586daa9770b3c0c454b980a2499aa5bc00323254b0696081a2a2a717dc8a954b5816e30aa8a9c02f22a552ce01785f723f552c635480a4a95f0174909520d802648328a9c40f22a647ea996c5f7265952b607b8188a9571eb42a754a9a2d61faaa53c4b72349529631486dea94700cc08354a184ca02faa4fc5a302c152762c083a30fd5526e87283e2a93316043f554978b464f0c86f91dea92b02dc60754838c0600dc2379482a3ff03dc8ff52858cde4a12a49c2cf13cd52463a88732a91f1d443fa5175a2ea1ad2a46c36105ed522e47381a2a8cf00fca3354898bae1aea481c0511205521e0208774a90b19bc9025483896e1092a40c75f0fe951fe2e786ba95f72bec0478ba8a8fb1c2427548fd91fa468c207547b8ae6513e2ce944ea8f30efc1f1547788ca118c0f15475823605728f4c58d076247a2350c09302911a5634a86a10bc151ce30186010a3d51c61db8595288a1fdc3a89462a8df19d42b5546d82fa05ec13a546b8aea4e4aa34c4f90a41519e178943aa8cb0ffc20184c2a8c71a7c34985e0a8c31d643b585e0a8bf166c9bc91bf0b6151762e885c50eed516e23f84770c4e45b2a2cc6a50995515e2ba944ca6f30f1c9bc5455a2f616d2a29c09d02ad51462b485670a91513e0b08217a2f616c2109c21706ee084aa23c2a1288d51361cf808d0291512e27784c69d0b4194742844f21054a36382928ca893163c3af9444a88f069c13c51ff8af21d343f691ff222151161db87f4a8874d242b54163879a058a9f7c59527dd51060d381dea8670e4c1419432a87f180435a943d8bae1de2a1dc609033550e633187de8923156c248850ca86f0f64a1ac79904fb16a4405427984fa0e2413c51d98ae245ac8ec543383da0852a18c6a5098550bea1281dea85b069c19f542b8daa5082a14c1a7284f4b7c13b54258bfe066aa11c5a728430f6440643e187c2507e86b87fea83b09ec0df827ea8371d143a48d8ca833161c3fb54178ae6451aa0ac50101dd504e1d587f6a82315842a453dfa7be24b2a07c6c5281b0f342d18800a817208438054098b5247429d1c0f1274549c62e89270a80f15f43f554058f0a0ac490f87fea807039ca00c72d0a094ffe3979360a70b1f249c287fea437486c4014163a1be058a8c6c0af23194ff64388256a7f71e6c4054881902e22041874871909a21c29fcc1a704ed4fde0ce81e0a7eb21ac12b53f38c1218143fc53798b364de29f8c57d0fd94fbe1db87f6a7db15f48ec486787264f9444a83e106f60de410a82d310f6219a9f2c86510f24f929f5c37d04020b429f4c6d50ef54f9e33181e8a7cb08541be82d2a7c71d843fa53e18c024a329efc8bf0a1d4f7600088cea7b71a8c34b85e0a7b30f049d4c59f27514f5e1e087fea7ab24cc9c353d3873a1d343f4491f9122247a9e8c18b056e0bca9d7c587076a169c1eb87f71016203434d93aea7670ed49d953cf83160bca9e6c6c510014f2e15a82f6a793159c26453c78c06109a88dd11b0fd14f163be8111067d4f0e2d1937aa6ef15e43e493770fd14f0687d87eaa77f15a426453bd876a4eee2c387f4a773067418853b786264ed64418848a767161c9cf53b18c0e10929d7c62923954eb627e80ee9183210c4604921904a24829d5d0ef0fd14ea63c187fea74f062c17a53a589f2151a9d1c73505ed43c626b90f0a7431d0c3a28c9ea73f1a9c3fb539d85d61af29cdc06322f924d649a8800a7330f3487087fea72f18a43d853958c5e10fa707c7850f16383a9c9c0f3028d450e8a182d2a72343bc8a3538f871608d29c6c38904694e2e2bc87430fd14e262ac84a4a70f1d0c87c5385903e24ea9c1c8bf0a154e061e8827aa6ff1e2c3ff537d823a0c4a9bdc3c726f31e143ff42c9859222229bad3750941052e1cc8577012603e40a55377903e24b29bac8b5107d2326464893ca6e718bc96a5371925a207c3e6536f891a15aa9b6c1110efa0cf29b5c1a704e94da60318440a3cf024405b828502c2479c9b3c82d10954d961ea92c704fd4d8e31081a2a6c303941605357a6ae066a9a2d34507193f8602e8fe0a6bf016c093535d8b4e202a9adc87705a54d66444886304294d5e0508108a553174495453418c164d029aac38d26a71cac1605351807a) (q (ReplayFast.packedGroup 6 0x23c0a2566787465322b32c6bf28195616ac28848a1ff0e8c87f566398e23044b30d49718d9564e27f87930eaa564a096c3cd0b4604b4a06490b8cfa242a73dc44d1cf5437e1e690deacbf0ad419c565d89ae1292b1dc0872c75596e7318f7b025e3ea2b28d0e32c35576e1d185812bb552c649987ec9d4352c41194e5f8232594271dce3b1d4203447944e2f9c7638bc0638e5eacb31dc417a565780aa0492af9d5672be5595679188ef1f3d594e312880eaca30d44784564f8f0a4e62a93c58f2a4d57feaff8ed2ac9b0e8c87f93d590864f52b25c1191f695916b228c10ac93213449e94d8ac8f16841e6937f023e04b2b22cd251a56590e1e49626ac830b841c6563f917a4442b1ec93121a653dab1dd0d3298558e61d6819501fe0bcab1bd0511f8a04cc74a56358d7e2032938c62924e21ecab19c0310465096605b956d0d8a0964425563187a20fd286fc1f104ea450405786bf21be527ab17c197271d58b6b138e1ca6470e1c1c482f326464462b04cec92c123982321c4490c8558ae0f481e100ae488ab14c3dd02d5589e362956d21bf437ca0656258b3e4f32a87c6a32a1d588e04d8232ac430464189561f8d7e095aaa8c58f2aa158763be81110685586e2d191de893715f424d87eaac3302dc06e561787760d341f1560781e2581ab0ac3970fd1584e3d6880eac231d84974560f815e511ab06c11102bd4ff636293fcac17224c1f3560981863cd2b03c087028558161bb83deac0718a43dd56018efa1afc40155ff818639c2afec18b054e08daafdc6d9237957e63448dc4abef0a9c0c595f58d5208daae6d43307262194ae654cd89ae15dca6655f3817e3c8aaf8c0bf1e6957be05b8f34abdb02dc18355b3ab665322af5d113239506460c882f2abd31a948e655e7872a5322a45c04d2915579633387e0aa87550c49f55e38872152a9b6d4d926da057aaf0c5610ad2132aaefc83b051e5732aeec17f2b194636a06918d293d576e3f595d9a26a530aaebc55f279157561c382f2aba707d41c655d1875a065c3b282f4860f438c4358307111155b62d1956c9047208c06e42118d0e07b4108425990de0962ae7c0b718d556260509588ab9b22541f250e98b4243a288fd11f1095572eada83deab93198c153818b03c1571e1578888ab8b0f240b055c3908e15e4880d0ef0fd50ade15b9100ab7f16041d195bf028d4dde3a19376ab8303fca29553d816e0f24a9e55bfa26a43e2adec869107d56ee91380030f7126564ca85e103da271aa21c1550142510aadcc77105ed4fd60f693f52a4556de07d80ff003d56d6872815aab6744741f255b18b16555aad7d0e507c956b61df83592936536aad5c415098d48ae1d7922aab5319bc11a55a7875a0e2c1708232ab4b02dc0ad55a3855a3cd2ad0c58b22254a862e292a0a55b1acc01c92acab3f105caad559d87160e14985555588f6555423e559b87160e1417a559988fa12dc23d55978236346aacac5790fd5564e15c8732932b264c4ca85e0913720dc44d4acb95962b342f055918d0e2f02ac7d55b2b0210a2ac6c2b7003d562e2c584152a52147a9fad3f510710c1e129830702b556262c98156ab0f1b5438e5585906a04f2aa4c7ab2a91560e1c681eb04295606aad8003006e45b423e48239046226aabfc3af056a0f643d587a5261744b4985838caafb0a241478b66aaf702fcab38f34aaf3017c23d5577a23a0f9aabac28f2a5955ce330871ca2e70f648b9557185720e32ab7c3ff080211d2ab6c0b702c155ae2e485c50f6d55a61c6912d03ea178216dc3ad05b5238e03088e2aacf02dc6265565a936477aab1d0e507bd558601e8428aabf1cb42f0555d897613b2aadc47f08ea01648b65559818e3b32aabc4150985555620b84ecaaa701fc0fe42db846a0b6c1c655518206055aaa7c3ad0b2602840ab82e7046d553636c85e0aa970a248d555498f4a1782aa3c4fb0a3d544e3479512aa8b07d499c5543904a0f8aaa0d0f901e21cd4292553f8cca0a8438c553d8b420582a9dd0e32a730efc0b055378766028411c5535816e54ce08c815aaa631b5c99c552f83020782a96c39727da23c4499837b104a0f92a95c11f0b42057aa94c5690985549e1d681030142055aa03c685280d547e081951eaa4b04440ce85291c19548e2c0944caa430a84a868716aa3f1054292551da20a160489a944caa371784a8a81b306755466170823aaa2f19cc1c655158f2a1e7c2f0551381220852a88c18b03d1543e1d6829d032e07c411a550d8d9e1b4c2f051e78792479a9abc03926ad52e62c895088aab1144a5c44918aaa12429f5c39927d5499e2289266a663185499851d588ae4752266c457099949a62269268a91b1d9ca4653cd87964f32a73c58f29cd538614e94e0a977166488745f58bea52ea8ffc39d23fd51d62d09474a8b31644a2c53998b464e629c9c39b27254e9e1d693a6a4df00f4937527b809649ea27bc3fd09ed0ace0bb82b2890b0fec242487587f621d2a82c2992a0953ee1cf86a0a9b3168ca7d537f878e4dfaa69c3b129b1530e1d194d2a67b00bc99e536380a24d8a9e9c57927a54d3e315934ea1fb0e5c87e54bf8c0a530aa22c2e3297d4c163039304a8330eaca0c52e98b2a511248ec47125d117c6032891c8087010c2f8550b876e1fe435586990ad613fc2f052bf87a6) (ReplayFast.packedGroup 6 0x5e861b283f4a9031634a40503999b2337464287851806335c14686c520715e7e1d382a52ef15e7662686c51bd15e6e2e286dca4e30d24694487d823a21f281cd03524e240e2babd75711255e661e0979786aa0f8abcac6a50fe14ee63c293b8af27030c09b524387f2490abc5c11b02755c7687190dd293e5034057978a905f20bc1f3545987fe100cb8e9458aefb1644bbe579189c65e3e332871eaec70784bb181e6af1b04443be86bf22615e2e35f827ea7730f1c1a582b10b4653649cc9405127602bc0f58883277209d2bc4c7270f655e1e0d99130af0b0a7c13c578387a20a7cbc0c36f07e95dfe1d587f4aefb1aacbbdc75d0fe1584e1eb9612a62b16448e687f50d321aac98a5779879e5a361b183f48e8f0a4cb468c6a8e4b1dfc392893929b11cee39d87470b855dde01d81deaeeb0e0c19e57738ebe1fc2bb8c72728ba1eca350c2b110821a82b1ad63518220f1c638576f86ae31b2bb6c1a72261490e028924326c55dae33381e6a84f0f540d3829f06c65dac426893d29b250343be86bf284d5dae1b1829f079a168ca4f815f015e0444bb3d76726d54406aa590eb112a15448805769878a21fc871830f02b606740578274aecf0e2ca7a56d7adae20f2969c03925a55d961dd94ea840308044445763806a50ea9fbd7492e8548760c093f690fb0f1c3c5921d26fd20de41b887caec30d241ab8d26aebf24cc3f351758c0245d2baec7350fb15d6e1968274aeb30af43a9921484b7096c96f5757a1c6527abaad0e321ba4db41c5918caea707c48998939108e4632ba8c6c520ad5d3e2ff8236ae9b1df43ef55ab89c656aaba5d6fd0ad24792ba4c8431266448aba3c7630ea65532ba2c5fb0ef15d0e2c09392ae831d8c3f0573f873615ec07c8146ae7b0eec1f151338746160441d90ef226546361e6918cae7700cc0825739acce44d4a03552b878a54aab9bc5c50ee544cea6191330fd55cd63a29058ae67047c2d08313276a057ab18c2a32c615cc62fd8772ae5f5b1c66e964319ad5cb63b185e0a96316041d194b129855cae00b800901495ca601d803905e55c9eb0d8e1ead5b5ab4449554d8dae5532b92d21300be014c23c57238006041ab90cf4d1dbe030c7415231a46237a2b8fc00d0006029ab8ec0190016028ab8dc5a3079a057aa4fc3cd293d5c662c584cb0ad2149ab8bcde909b635fa99ec44926795c5692d91f8ae270f8c872961aae231a3c6e056c7ad8e05aab87c43708f95c260fb809724c15b8e0439708ad8f5b8c14f96c6ae1b208442556e3adc605aaa05d40b10955c2e13b827903ee43b2b84c0f102ad5b8e1b496e2ae0f1afc0578278ae0b3494a4b8e1eae07175c2e787b6ae0320d442456ff89f25bf620a91708333180435a40ff81fe066417c56fba84220242d486310f6d5be6aa18800adc75b8c0b5524987420a4c34388e124921f9ab7bd3b5061d4386a0683cd0b464382a57c27b295e09daa36c0bb28d95bd60299212ade72e3c5f6949717d15bc60d58278addf0ad43b287552a355bb61339236add713e4b74c58b082a147ab73c5cf0d690c2e86e9665078a438c86e949f061602bc44481eb04f55b961e883a507e95b8e1d296312d8d0c2e1e385a329b20c2c0af564fac9e34a28d3c3b127c538ee2c591a69c5f38bc71d80c301963b1aae0c593075e57029bec78726f95b86280856a83230ebc07f8190adbf0e4c1f2569d87925a72a66c68929995b763b6922aadb7199c03956d990925b5e41a813aa99b0244a6656d58e6a03c488856d38ece5b062c796c0ada3249c3f5562d879258b2184c0b72ada4e64423884b102e21bc1848252ad9f31c4b0d8c10ad9b249c3f4536d8b460f3487190dd26d94fee1eb93faad970bcc30482f6aafb13446bf4c2386fe55b25cfd57d173e308ab64c6bf23a15b1e05f95671eb95a7605b8e232d3a21c4ab656c58f7e0c4ab61c28503da4ff61e480b727f95b0608190f2a7fb4ff4ab6568fad1e2d9a1bfc84d06fd5afe1d0938aad7b212441a8136ad7724f4401450b8812142c2ad849ead7307840f4805723015a46ab695351a5559ae425966b10de5a42b5bcdc719fe525c6e156b585565a2ab59d36701ad2e7e1448285173d5ac605b94ccad5f24f442694daad5b4374a6c56abab7a0852b54c19d06755a9e1e083e4ad4b016c09256a38cc21f82b50d0fb07c95a7e87d90f88a2315ec288569d9c46386c1e586c504ad144607a8510ad37162c261569989b6037ab4bc83d106a04e2b4ac63d0e01593607a964cac6b0f0c1e58d2a90d70f24871886b02c2095c2cb9634abdb438caf6956d1a555a4e31887b2ad230674129562dac5a3892b47cbed2c862f9ab46c28d050a2f9ab45c3d307e9593e712964f1c415a26331871e8603211c425881710de0c02a58c84329615a1e30085fb0e295a1641c96838796438cab656538c46594ab40c6a727dd59fe88e83e2acfb1e1cb3dc4f5239f16848e7567983e20a6411a50d1a1a2037ab3ac57b2ce90b9e1738156acef0f14a6e567581ea051ab39c05300ae09d2991c3ad054a0da41fa818b06d20a941d69322ace31a9c9c6d38d07e94ad61d6859525d24fbc17582df256a055ab37d3ef02d159b607a9110ac670f4414d83f4832b0eb40ca9632acc35984638566b8b460f3415a833b2cbe493e3be8111249d533e26b94ceacd3)))) (q (q (ReplayFast.packedGroup 6 0xaac1d4978306de198c4e3c7170d7e168cab3949f109a24f4447d74d10051d1e2e8926a84b3171430496b8816b02d412c8d5286330444898430986ce53d212cc16927de4ba439a83b70b2a1f8cb638309054a532c34d977904b20c6437ec2a50c020f440f8912d15aa0e3439594450bc2055c0d594bf228209d431197cc86335b1cb1a964520725d8418c8e1f18e2371c05b81192d22212c424882d106a534404381570a1703c409d4319aec2591415896352d8e380cb3097b3016e4ff4ab68377108e212c43c882d05a65b8ca68425982d20edc18482a52ef24fbc34d94cb0cfa4ba430087350b2a5b1cbc1836f2902523cb1a831904b2337463896551a550966b1a836f2d8e142c4fa89f31806321465885e10b460a3405b825909ae19440ce90f52ced142e1b796350dfa168c285828d0d8a4ff4ab682590e8e0ddc423884d033a21e449e8803060a287c50e8d170bc203dc328952f05ad142e4e289c7187e315cb67888f0bc2135c2bb88470f3a22cc45e914b0a1630c23a3c36f2be50c6666b8d252e4e2b2c6fe82b10692046442388490ca203dc43c888305aa48741874309876e0c2456c831907a20a7c1fa83450e8e37ba41bc83705a51d1eb6387471a1a0ac41e681192c3621244418313228b1e146f54e0399ae349470d972705620f343c28119276d0c6656c83092c8a58d4b63831917da3374638839917b307b45b3c2b106fe54d218cd6450632590cb304ad9876e5de414f8def1bd2590c62648f9879a5abc9d44309a5d20edcbc19481061258d439a96c711f22fb466e8e1f18e234ac7018293073207b4158834901ee57b49ad48f9ac6a1cd418c88f90dfa2b646088b6718ae5b3c1cc80f70692211c43c82d295b34ff4ab6837703da211c5ec8b8f10f203dc566c34905a5265600293188dfb0df415893fd18210c66b638cd71a4a0ac437e4309876e52041b7978327de4ba430083cf2f420a0418c8bed15b2387c6388e03079202dca668dc70d320c2218cc3b7079e4ba41b7978327de180418c86b70cde5e74ab380bf09da48c47a748f9ad8e2df4b618c02911f315c6308c3f079a536c2bb80f72c7e211a37ed6c717ce31acae78cd7073207b41e4837f293d0c6689687510c021a6418485d3138e2b344ca93fc861344b4a8a931505a319443ef40b5816a354a122c0af2f1908461ea81a7079a168ca7a924f067502d60b496c7075202d4152977904223894b168cdb1a5231bc2d182b107a25e0c86f964f1c4206740578785023212a435f831884230ea415297792d8e08441e8978307ea0c243fe834503e209147118d2b0e8a0ac408c976905a109161ce81f121be46340dc89270466501c05096b684230ea4bbc82112c8a091437e836f2cc60a3405b81191e6a23bc7d446fd8692402c1468c4c848b08441d497792c8a0ac41ce96351c3e31acae7949f2732211c4268785102e24f470d940d06de09141a4900a816b05a41d496c7016a2fac712962d19b631bc1cc942707a20a7cbc18d292772388205ac16907525b1c05a829f2f065de437e87fd99ba1d1e66c949719091bf6b79830905265b1c343903322ea40dc3a28e232de60e841e897b71a190c26b828e1a816b02d4b1a9645189a0844158968f0e8e0e84184868703da1bf41b7969d111e1d14baf46fd84220d248a240b584225a3c3a383a106121a1cb638363016a1bf4636976f0e8a41548ba90588dfb0844b47874703da45141ab969c84235b1cb978c02816b0d8cb47874707420c2462687bd05fe5a3c343874703da0f248a282111272211c4368909016a02dca9e815b2a4a094a05ac6c52c4a1ff412a82570dfe1bf405a84db11f14516b47868720aa4514ba88deea28b4514337979a8613387c63595cf079a55b49cc81ed0efa0c24b2283cf06c65aa2b2ac0b7051a04641a49654858b0ac408c8349108e212440b8883061e0904b2a421183da0e844328817058a0842b54c8471096205c43782af2d52094abf9d13725995c468f587789b8b56446e28beb0d123872ac8d7110d0a5642b88d71117cd532e1da94caaf7b06e4119409f831a027aa47c3b5291d51b600b801128d92b5656a97bd2fe30ed41c657ef86ce0ceabf6c18f046d5fae24394a4afd3063c0f057e7846619bc30286b2afcb005c00880b8af6b020424640bd802a003c05e48778f32498a168c39d10ee249c16897b523ed5f8e1a48312afc3162c2b584b30a4d38063a48e00afbf19f411b57dd8e561dca8a6d14d27255686ad08aacae730e8cb9c57db8072041204fc09f04655f661e99780afaf1cc428082c0aea70a6c1e883a72ea55f563c296acafa70314a4f5713879a5c4abe8c2bd06755f3e14c81a707aa437abe6c2332dea078ab7cc299034e0f548a0521b87825be218cc3c724360c62be5d7c51cc63b34068901ea5b31f7c96c87e0af8b5f1406980d51c6d5f267a8901f01923a2ab6dd6db03bd5f1e80f97c59dd2033c74557c39d163e240978fbcaf830afc1c657bf8baa176c36d57bd8bba007416057bb802a001c05257b9802a02928c6d0e321ba4632bdbd3b91bd55ed633e81812cf1534614694d0af330e44bcc57b3ac8637029fec28d27f95ec614495b3872a56cabd7c6650e2d2d3607b8b4caf5b0e74a0357abae7e44d49e957a986a659fc9c957a782f205ec0f057a5831e1de2bd1c7a10fbd) (q (ReplayFast.packedGroup 6 0xd141b482410fc6165497493ef0622202c40485a90cde2f74149828d16ce1bf45e74b67982231845b3878718d90c460b4824125d24fbc30085950a9a0a0405a83d307520fd41b48345225a37043be87271bd24afc149828d100a16a41948b67062209e25b3cc031822588463042418a9a0a0405a83d302d20ea41fa83692d1e3704120880b101216a40948e0116ce2f741498deb1bda3f3463587451f96335c5e78f1303e2032413a81c51c95335e40a826b26a931ae6428787199d2f7670d96231a4a1e1c7044b679b8202d41e98241101616a4b3142418a9a0a0405a83d302d20ea41fa8369068a5a3c6e082411bd20a4c1888bcf2a0a07c48b9838d100a1cbc3db83a907ea0e3413a969d037214046948bce86231df41e988152c4a0e3413581f123a22e3c5be85a9056257e45ee4241816a05a42a682812d1e37041d483d307ea0da43be8deb068a02fcab396bd04820a346018c6f0e8a3d92120cc6b1a4a335c5b38241078654d415893b506212d9e6358e1d1a4a335c1e1839d16cd370605a83d702d21534140816b17cf0ea4b46454d82d65abc6e08169016a0ea41e997790a9a202c2d48be69c030464acb4be7825237ac68681191f4e1e1c6ef454dad5e05a41d480b507a60fd41b497791b8215345f3836907a60ea40579567095254140f88805071a09d4397962503721edc2808d29a88608ca5f3c0b507a605a41d495f103e20e34b128015001e039405d9589246213b4794454dad5e05a41d480b507a60fd41b4912d2ef237042a6859525d24fbc3938601257e20142d4919f06521894694956717cd34a613c827703ee02ec00180532876078a5f3c129017e343408c8f068a9b5abc05a83d302d20ea41fa83691b8237ac2a686bd19b640da2a6cdc12d5e05a41d480b507a60fd41b48deb197e153481b87451bd91536b578dc102d20ea4bbc80b507a60fd41b48be72af615340579709225a1c9c700923d247e45d4b9885cb09f245c40a69179289601bc21c95548a9b3704b57816907525de405a83d307ea0da46f5957b17ce4ff42a68129206e3ea408c8c850e8a34a22a6c50702d2164c05a83a907a644b42d487a309f24744ad0854d083a147a9fecdc12d5e05a41d49779016a0f4c1fa83690b261c9c700973127fa16a427c91d10ad6122479a8fe129fe02ea5ecc3c517b15af6700923f0b521ea42e386df23a15abeb63816b1b820a7c1f996aead6f0d4409e56afaace02fc6f58f3f06ae32fa95fd113257d4ff630487729c031c9c3b985c524a9336e9fe8e0119b54ff63a293fcad3b0d8c1b482c0ac7f5f94b1f85e0a587014c96152df86ce069c96f936a9b8302d46e081692d1e05aab48c60503355a3e1d497d8acef010c0cd8605098537060b580b507a60a7ca1a8dc12cc702fc09495671e260464686562399ae349470482b1069257e29a2c1c30fbd40e600a82bb2689370614f80b52ace02fc3cd914b09de5c5c7a64be7a0721ae46e0923109da38745f3868f203506360c69622acc3163c29056558dea407a81cc6b9207213b4918901aac9f04c47c4562d866258b27b0cef701863d82affd5ff1e7d591600280030175557e889955f0ad5467e2af85a9233e1fd2a67c3c9016e533ab1fd20d003202e2b1ac6ad0eba1fcab16c0e92c4b1cbc1605621856257e61e29732abe718043bc55ed87665622ae7c1192ed1564609b970102b553f62c783b3013653f2868c08f21a25322ab6c06122fd54be05b94dcaa4b0f2cab64b4d81e62d32a66c3d52ea94ff63a18cc8a7e3438ca6d53b9878e168c08c935aa76f021cac1535bad7a057a98cc3ab24e30f3cbd0526b87565202447c687111d493e1288feea43b0e4416951458d0e43f28a1c03f046543d6186815ea0735644afc8bea9c4b08ac15640b5ac5202d270fc3970fd50b568a182d49c071e4c27f85449bfb1e4c3ce93da9b8f5c7c94e425984820c3a05ac0b504b205aa68bc4d101bd32c607b9110987f586c3c28bd990922b5644182d68ffb2b2c423425982d20aac12c83a92ef25b1c3fe83a905565de456a8ad9878a0f346954ad587520aacbbc82591a1a37bcb0d88491106451416b4acb83da0e6440b49c78afa451a447c7450fcd0b16354953684b30ea415597792d8e5e0c1b7866304b2165497493ef0d4e2b5433194bf143d0966155836f07525de4bc196352d8e096466e8e2518e234ac1ce80b7058a54d212cc36f0cc609643f042d785620d24b104259911e0aac1b7866307525de4bc189c71596211c424887921de20d489e825885ab0e743f64259ad8e0ea415597792f060dbc33187350cfa1aa412c97a70ef2163c50f8181297e055c07887df05aa27d464293db023218c40f3806702710b5656c82d705aa0e749384ad986ea0ac469493f119fd287eb1587de938f58d44e3488f85560ea4bbc97832c6a5b1c4478bed19ba38946388d2b07422f62447c2ab06de0ea4bbc97832c6a198cb6385a31596213449e888f0fb21df440186bf0e2e287cb15819b000600d491181e6943f171430296b8911f0ea415597792f060dbc33196351596213449e85a32d8e096450f888f0d76175c2e787792d72163ca5f946702ad223e331836f05562b6438e86bf111d2b662c982ab07520dbc33197832ef212ec56ac1570fbe519cb154acbac6a55b4b674a1f85560ea4bbc97832c6a) (ReplayFast.packedGroup 6 0x3c487f586589c261924f1c9e314a5617641e88bf0a1955061e083e293c7133c1ff840108ea1994aa084cf07fe100423a847702821f8c2e5801d00161774c3681dd03aa278cb6389f50ee60414bd585251559278e26781410fc6172c00e800b0bba6034083877105f26194c2e8a6b2f56278ac36c4cf07fe10043338474b0cb1614c32585dae722a5a4fad6c713e9550626783ff30ba61b446d883b21de5504c3894c3293a021c33e84c729ee29aac2ec4cf07fe100423a86650b2e101420098730a8a166c26783ff08ea135426e8a7130de617456e964d155d61ce2cc8a8cb0e30e8c41d90ef0936530ac37c6610f322b9ac36c5810b61550641d90ef2a8243fac35c83b21de43fc28490f8b01b0ffc2028583301a1484c34c73501e256fac06c3ff080a6032c33c5a72225619620183ff28ca1314c31c67d30c3021caed585f8b72444ac2ec40307fe10142c5851f2d36131439a867d010e52c2c2dca5b14aa254cbd589dcaadf138cab752c78faa1dca813d0270a5a3e92190c321258d61662e285cf0d6d615e1d086870ae61faac2ac5212762148a998c5eb2661614e2d384eeb0a3161cbbf584f8c5e2352c26c46524e9612e26a8dc8b09318b43725847899613b2c22c0e326bd610e6c386c51b01490e0b992428d2319ac3748690b08318c43d852898bd2116c944583f902a4d7a0b1c5a302c523f68c588fcb07b30546078783183160ee31486e4a6834d04270934aa4f7188493d88e729654b0602892c0b07313940548ef2b06f181cbfc583584e202fac19c36b2c6160c6269868529510b861709360a583185c960424f877e0e4415883df049e224abadc38b2eb560be07a96d72ce960b636291c2b057137405b9826b0530e8434394a8b04f16742b98e08a33f0f548cf53e38762161c9f15825869e5cf2c11c3d31015608608c91df06925b62c0bd8172121607e2dd856ab03b02fc7ae453f8a7e4e52c0dc2ff24a5606674a81351f19604ec099090b02f3a542279076b02b216414b5813a0ee112c8505811890e1322904c7a1024923f6310920891af127401488fd11ad603e30d8810a83f0f042cf941f2b71550eaa193d6b01b160c28f580b8ad2158c28f58098b4a4e92c03c5650b7935d626c84d51ae960162c5851eb0073f7485782cd20955c8e0079722a71b0e9c9c6580187120fd2bffd0551fca0b3486452738b0a49cc2de57fd82320f1491857fb8b12055abfcc58321e54adea3992b70d654a0687f928102bd5fde9c9928129b521f6158887caeaf5d5c1f357f585225b7abefc39705221a1c9e096deaf9b1bfc41088deaf6f0eacaf457b387b22022bd0c627087d5e7634c9338af371aac3b487f8af2f0f349d4578d87225e5a90fc1ed243e4f32bb9c5990b614f7e9e9874d27bd14d63c18534aafb1354abe56698afe59a2ae4c36d2b91547e3b3951eac6b0ed4b1a553183f254c2a46c3af291917d601585f4a8d70e6ca35534f80c64d3aa85c5952a154f961cc93e4a80b0f1ca0254a98ae652a2b99c3952e6558be2fd962eaedf1e842a251c18b3647042d8576987820ef41dd8c18ac17582c97c97619cea115c746575f87421fa2baac5730aea25d2ba8c39f02915cceb3f8148ae63181c2144de9816e37a2b97c0610c6944d689a93ecae5b0efca6d572780c248d2ae2c0b72b8938ce71780c9018a0334719571787b60e32716c0d501a638b2b84c00d0006028a8bdd17b0b655c1606980cd01aa38b2b80c03d08495bce1e691c2ac135824b798e41019e3a9295fc4c1257d07ee0fd867aade703140648e34adc70ec43fc56cf850a2e9ab61c289051e2dbab5ec38707020bd2b57c5b523ae0f9ab53c015000e029ab50c0e7020d588e0bc9622ad1b16543fc5551875e5542b31c06d0279596622d9062ac17582c837844f2115588e0be8234ac17115422d905c9a8b15c42b78d44abbb15cc2b78ab6ab730e5cb5355a191a21e32768c0cf1da1565e0698e34ab1b17a448155898bfa109a6b0c7850f163582abdc3cf07a2459aab4c5750ae215bc59955679c62396c0698e68aac315c42b78a6aa37f166c8df54898b925222aaac3af2bba0bdc17a81792b6d53fe2c984c2a76b05e49da54998b3a209c0ae547f884a00242f0544b851e0a244be543d8b8a51fa10bc59d042e05729fec3bf07c92cee2b985750ae22cea9f0c3ad2ad14ed60bd81dea5f3420484c84551d054afe3019560a2f745ec0af52318b3a085c0af50e7877e439a8cfd549101d45ce15a92f8a243438cb054af9811e2be287ac393072e2672610c28518413f362b985711a953f2e1d7912d2b1a0e327d3c5d10b8a1dc270ec17902fe3872725c3972d42585270ec5df0b9a596270dd4d5072e4482704c5b322f605826f4c3c9289d36d62b985710ade36d26e0d0071cc204d47b84d29ad9656e2411c82307cd34962ee85d30f6d093e1e4824e8ea71d4cb964cd7a9f64474b6f489d878222749d44c6b8bba172c3bb4c618b1a5dca5eed2e927c24fba5b3c6010d6d21b62c691db0fe91bf61d1883b21de530ca4c80872fbd0a1e08d96d929b5093e871887f1112056c127830e84ab1b142d182b1078e0a1c56581ed1272211c12a454d89f2541a12ac86d100643d412a431b8c0250f4359431185622b2a120c38d063609d205ac16b1b8215341408169016a0ea41e983f52d1e))) (q (ReplayFast.packedGroup 6 0xf4414f83f506d21ff45118add13f20f14c508c3f158216a457347fd89ba165ca2a91df130a0a4c814432f93ba627c2cb8a911412532c19787fd123e26ac26e945523bd247e4ee8a0929962a4419787fd3136627a3fec013003202e42ec81fd313e165c00e8a23139626641e280b702c2211c3fe9611256a049472f8adc8ffb288c18889f8865f00644ee93ef152228242ec94cb03fa4ba439a867d313e16541db801d00165de41e7836305020e3415782b50ffa49ac0858157010e0cbc4e5899913f20f240f6839926b10cbe97489dd27de2a4450483b72ef20d8c1e78595313e1cd4a6587fd0016007400c85d903fa0e3415a926b0216055c25d891f0b96066c4d381e5065e1f7a4d3c013003202e43339817136202dc26e8f4c923f1004009800b07fe01cc0ed84748ffb00642ec81fd071a0ad4157828105fe004c00587fd123e01cc0e084492342019c2cb84dd134e273ca97c3c92a5d269e0339619134e0d5c828561989ba16d446f882d2c3146860098019017210044e589f915ba02dc1ab8f1d23423cda48fc00b0b9600642ec81fd071a0ad40cd80130172165c0f2832f123e626c4cc89f9079202dc0f683992d520582c4dc4dd0b2e5ae62da88d92817438cae2491f934e273c4e584dd06ae412c25d95fe8ffb18dc3fe89a7139e247c4e547fd8b2e502c4cc89f9079202dc3fe8160923f0d5c26e85b5123e1f32a05c67d0c6e165c1e484dd016e502c0b052b5a5d20edc16f8c6b87d60e32504c9dd27de4ba42ca83b70bb2172c00e85dd0d6e0a94504815725fe08bc95a8c6b24e20b041c683eb0026174c8c0800b2db65ae2635c3ff080a148463552b5a7de0edc2ca8157045e57541f592b4abab57541fa4a0993ba4fbc2ec85cb0d6e0a941db840107fe053450498ab09da626c23a58ab88020ffc2768476941327749f785d90b961adc1528013003202e400584f100e6605c4d88a57051a38ba4eec2ab25d24fbc35383b70b2a62ac0ab94672f6e174c4ee963107ea0f3c50486652d7162f60b0928d816e26ea504d89f0b2e2a44c0b8989149a479c4d849dda5d24fbc35383b70b2a62ac0ab97b7313e0facbbc85cb302e0bac07885970bb210041ff8019288a0e340fe89dd0cca11d423d928d30fa071413c49dd941260844ee58bb8d4a4fbac5cc1050a4d1fce1da86a70fe54e7e1da939ea8631644a1858b7ae7e230428758b5ae5a046cb6c58b386a60f8abb4c40307fe1aa4bb458b18d4e504ac57c6d504f562b687d9478b157002c00c97b72d02029ab30c3ff080a5982c54c3b702ad4c4e1ae9312b14f0e5cad658a5874a625ac51c591234d6286158834b0f0e57e288dc39722353f062968fc0b13f1654889511da23a051a4f7c7430e8a27bac4ed06d093a3ba2c4bc2b506ba0bdac4ac3972c2d624e15a835d079e0ce2c38c6610e3d617e1b6818b05f1254e4a98a4d0126262255bc0af02b9259655b89f512c95da62c980a10995519626a85b292db624cc38896ca863100c1ff943092db617cc0b840107fe25b423b8a5292db605c4b68a5294870e4cad6496d87fe25b42c384031486131400c800b28ca1ac40518165312a0724202856b0b4a177457085d30cce1ec40ee801d0026049c19f85d90db602ec0ed8279010e19f451b898f13760a3cbb495cc9487605c529896d0b0e16f4c3e85a50bb2174c57086db312a10041ff8477312e059433381db039209e45218aab146e2a7c54689bb051653c2521cae71582290c4e58add051253c2c4bc00b0032029420083ff08ee25b4c4a85d90b96625c35b83b502ce076cc4dc1dd03aa6004119589792da619ea0c816695c3161c4f1c5a70b7925b6c4b986712da617c2d385bd0b0a17642e586b3154a002c00c80a512be2994342808f09ae3b8a4b6d89730ce605c57089e312d9619e2c49866a2a30a6c8a8589994fe4fb44d15897b02e294c54b989530be10041ff84770bb2174c36d81c903b6004c00c80bb04f22aacb2189bab113622cc44589587fe1004c49985f08e9624ec0b8a52b12316942a2588f8ef21f82c46c0b71395275e05b89d6b1132b84c448a78b117622c538868f1331622e3428687131562263428aa4a04f409c80858878b4a151a900c3d1240162162c398838b4a16f2c40c209296561fe104927ab0fb004c00c80bab0cb14b475c5817b0ca605ac3dc2090dda2662c3cc5a90ad561de1d2968a94032adc3a48a00b02f0ffc2009816b02716741e2917aa2b7198c1508716933f03d420183ff2cea05141cf808722b6267aa32c58528c927d64fa91770802100c1ff8405302616ecc3ac5b90ad561ce92988e791ce4ceac37c44f1d1539ee22d8e7aa79f0ad41d693ceb0cb1124b1e5135a26a53eac15c29507cd5c661d382a52fb158f6009800b00e546ae0ba8177102d2abe1e4982a955b0e94c194a85851646aa4faca8513c65c6455697ab13e9278e00581410032294cc3280a513c63bcc532986f093a58f4a4e49e38016050400c8a5330ca0294b8c89e314d62abc04784e71dd12abeb9c8aaeb0e310041ff84e730d7199423a580d820a1492b8cca85301a2a42542c9e30b6a61c4532986f07fe236c41d90ef30d643fca6190f9293a03c404387350cfa5c645425871b0de61c446d883b21de530c24e949cb0e3278c2da5375811e4dd2c37c3ff20ed617e2dd985eb0db) (q (ReplayFast.packedGroup 6 0x2a44197829f0ff926c614f9778933f19843ef49998796487a4c5c0b728f526161d5978092ff0a14af74975879a308a4b2c0231a4925161e9880891af45acc2b45ef93de2bac4fe874d1565134e4b68a91279a4de44bf942713091276269849d12da2a4420183ff128a131426391e511ae15b42c985910cfa16744b285b111b620ec87785ef133e25d24a9c2ab0e392516269894508020ffcc354945893a002c00c80a308060ffca7f85d90b961ad44a28403093a0ffca7f85d90b961ad44b6832f053e100c24e83ff29fe17642e586b514ca0ea44b68a910ffa0cba4a2c3ab12da5e0c19747fdaef21ff2481c1a72f09235e20183ff098a586426345ef8fd652741d0894489a7294c4b68a9109b258f420083ff1ce512764b68a91093a4b041ff84d31206419c200908511ae12744a981c90bdd254e269890307fe419c4a98fdd0bee008c8548401210a235c7fc80511316076c80d824924ca216c429932f1dc6497413c89ba93170ffc269890320ce1004842849d0bdd254e2698903080242141ff906711ae12740ea85ef9d0e113c2f74903893a25b42ec85cb0d761adc4ee98170016006405589531dd1235e2ec85cb1206235c35b490389a6127420083ff210a419c851844d0bdf29344c4800b0032029c91c44d3893a008c33e84d30e2a2bcc2f744d38cfa008c481871b093a25b454885d30b96622433483ab24d6097cbc1956109a6605cc2189b0920719f41559889039e28bc7ee45ef931229343448a56893b17642e5840100160ffc00c8449158e47bc35b931308f2262c7ee81bb039a029c834849d1206419477085ef203112760118ee5203a082c24e49038bca002c00c80a708021ba4538899901223b6c76389031d8141a6011840107fe4214854906721463fe4ac6901a931717642e591ef0d6e2b1c5179430893b008c1ff9069001600644c5849d014e3b92a18d1ef158e622a989d1ef158e622c56391ef07fe100423b81d51fba17642e586b7145f002c1ff801927de42ac055989d145e3ba2546c3d122a9235e1558a8c8bdf17bc46b51ef855619945464ac792da273c5484a8d80461c7253fc81d0fd528be106898a93eb1b144dd40238046247e4b68a90892313d407a84911119008e48f802313ea15c4a188a2e93eb1afc53f93132de5247e4fa8a8d07a24c4c2d68a7f0b36008c4ac86bf123e27741d48a792c6216ccc6591ef158d50c69898a7f0d7e166c1e08801127a22442da53138046273a960c4d509b229328a4c10b02ad3afeab1972c9ce741b4c37908895e758f47394a7f951a2564555497b94fe62644d18af329f64fbc4bd4abd874a4c4a52fc2091d7d28165798a0527a62af24faca8d12b217642e986e4804750c42478a8d12b21b9c2ec85d308020ffc4fa956f14be41b484490a7315618542f496651fba45240118e8b03761b947fd823f2581297e4fa8a8d2ade50c42718a8d0e0a4fbc4ac86bf0b3a58f452f8573319e296a52fc5b311b24374c67940d14bd633e20083ff1d2d27d654689f512bd3a5e0368e791d2e3a02b32c5e9005e4522a18ca8d08060ffc26794312cca53fc4af58cd816e0a147835665951a1aa433e84cf286225645558aa52cca24e487785730fd60e844c74a01877e5fd24f7c9ef14013a5e2268e96ac3317642e596190d6d622e2ec85cb0d6e2a94c4590aab19700742ee969cb1931accb3c58c78b3a16bac62c3bd07c9630e16d83f4af9b5f342da58c186f60dcc10a58bf85261bfac57c3cd238162ae20083ff20da422422690a6951b2a34c4dc96d02d161de05b8f5c951b17642e98a8d0db52b1e46c88db21ba43bca06989915e52a36c3b896d0802007400984ed14ca16a44028127212242fc7e2852d1519274e563953d13a561de4b68a911cf64282c2dc3ab07e95cf614d9200ac33164435a491f923e5bca269c96d1522605c52f8a57149a0f3426991c2a1070efc1ca910c9ed704d47b5505b872e501a742c39106a65cf251bd72d21ca51e250ac367285927e61d289f884bf3a149ac8959003a004c51b83d3286a049c546825f142a5154a95425f87a61e6c1b2833d0706097a742c9591cf7137454b425f8bb2174c3cd877b06ca49c419f825f0dbd35d626e8d749ce710041ff8e7b1d0a113422a8e729cf710041ff905b1cf6420aab7c40307fe1c2438194fea8b3046c918495992b24d661ee92f0a56b0f64c5751d7a3ae0f8a4fad4cb28b1257e4af89f5154946869c888da95cf0e14b45495992b20aac51b495992b24bc42d691b715cd397e332807295cf0f4c00e85dd2fb25a2cbbc969d071a349436a85ad1582176400c81fd02d25da42ce8ae714f315cc2b88a789a4b0f4c8e888090b523492573c5af11b2438c8ef98bd079226aa56ec0f730412b064ee816893d70e944f54a23875227ae15597d892b3273c4f58a3712b2133c20083ff09b2294c330847492b30b0c51191e30b522854532895912bd29962c9911294470f4cbdb85d9003a177400c8a2307525da453282c11a4a0e34a6381fc9447172c2ee8773003a002c0828a23302e616c332956e94cb0f4c1558be694470ffc202858b0a4d27ae5118a3713d628544e5c2ab1395288e4e78a372f6e2a94504c5732ff927e61b583f492b315d42d68958939f135453249cb86ba61da4d3c0f302752566bfe8a90923f15d42b889588ffb) (ReplayFast.packedGroup 6 0x506e26c85b492530a0c49453e78bf645829f0d3e5108d4f7e8f7880aa7bb16648bc53db8e92143a9e0c7a90f4617829d7c11b1f494c562ce95c4a6270e5c9e083e4a6170e5404695df2ea108b6888822d29b54b6e1e084008e570e3439587f492db07c413a912b12da08ca96bc5a7304544761ca911d00454b0629194870a3d4a3614795b8a4b316a4403524f8d7e12a25b3c59527de4ba49028b66a4830d64a3c5239adb2057a885c83b21de43fc88587e8a43f169c2c3880b23de2032908d67f2ce947ce2bd80f9316d22e608d967a845b22fc424421f843e08b41c644df88a2137c45c91f296ff173c1b082b50ba217145bf5205876a523cb1a87f70d3617828f7c6290fee19bc53851db8f3653ba8e5c05f0881467e337862b0bc1463ec138373295145ee33087d6a2f315bc2d8516b8cc61c72889c419013a1312866c397271643ecc4a5085a0a242fc1828ffea0d3169496d50678b3a45ea832c03d257e10a430387f8a03b19c403e848c8017002c8cf501b801651fa80cc00b2aa93fe600593e09f97002c7e5486d801621b2772c00b2b6d1d4e00587529bfb002c6fe4ee380164c52770c00b2ddd3b6e005954c9d8f002cba34ec180164c2a743c00b2b3939ee00595489ce7002cabf4d298016538a199c00b0665349600594f29847002ca42431780160c5a5c1c00b27b52dfe005951a95e7002ca854aeb80165432563c00b2a412b0600595149567002ca384aab8016518a34ac00b0d292a960059460953f002c8bc4a9780164eba548c00b242129fe005920494f3002c8ed48d38016234a538c00b2395178600585e0803f002c00f4a6b87f2603a532c3a52ba9296e8c985cf091929662d48799100d18fe02c92d68c270d848d745e78c26179c31f49c1939a27244d689c113aa0a54a784a578ae6166c53f4a5580724902526c57927bd28be01b8422940b28145178b770d0a2dfa517c68f0d0e32ca502ccb717061a2466f49fd869a5c4a4fad64d1b1d27be039803302ad27766f38c4b0d8a37824ebc6250f61274e02c929c939f00dc8fc49c38b8a1ec24ddd41b2742329a4d5c353146d268e27c851e828b03d40a2498faa964394a924989801608e411a8079231d201640287b092f70e2c1c282f292db002c302948492cb001c92c495f82e217dc01793dc92b30a3cb6f491f872a60923fec2b526d9002e005891e8e330a5438045ef912651e22e5c4dd052a5aba005c5ad001605aa2dbc77d297516ae26e85b4880b16dc46d4401872262ca1ffc5a7100d0cbe330871880470e54aa0401987ae2032009c3cd28aa536a005d89b080225b454885730ada0ffc00580230026006473d80bb0952101488985a90b6a2364871832f13a510164b68a9107fe39ec2e585b488030ffc005896d1522008c00980191cf602ec2ce85b30952236487185ab251a16cc46c90e308021014c5e949907920f1408889ab28ea270c2d494aa803b0f3c00e45dd86ba46ba2ecc3cb3059174e1e9985a89a73cd49279034893b0f4414d914087ff0ffc4af83ff093a25b4548895900165da42ce84d30b97236487185ab8016008c0098019017612a455595251375134e4e785b2893b002c4b68a9114f25da4baa44038b3651921ffc96d1581097e1559778801725b40058168803b0d7499b400b84be25b44ee8a4d04be1654a09849d0976097c0058a2f003a0ea42ca8157021658444b689dd0ff9097e12f8403126222444b68a91145e577424e84cf318d097e12f83ff145e0ea424e85d3003a004c005859309c601cc26984bb0e1a1c440ab9271021660cc1b5918103cd134e12f802309a60aac38b44d384be198c1ff44038bb2172c35d825f07fe25b45488959145e577424e84cf004616742d988d911b6438c41d897b079a13a4330810f31790ffe4b68a9104be28bc24e84cf302e16d446d90ef07fe138c54f898f154a0e849f6938b14d50ffe4c48a5b14b25afc52a425f88060ffc52b85d90b961ad42c984cb145e177412f8771075205342698965312e17bc85e44d392da2a4451795dd14ae29942cb849d099e16cc46f882d11b2437420183ff0bb2172c35a85930996021c2d5828104be0a7c4fe8a9f13de134c4d145ab92da097c2ec85cb0d6a28bc1d4849d080617741ff85ab06d20fd41c38d29029a0544c2345ab8b9617743b885d90d6a008c005819b0bde433481b8fe930f6432212fc96d152217642e586b5145e57741d4849d099e008c200840307fe097c52b859314ca132c2cb84ef13ae0f440a6987d0b66236446d90dd21de0a7ca57827907160dbc33381a708f616ac0dd877d05e6536450249d794ae12744b68a2f1522097c532840307fe164c2ec85cb0d6a132c2cb95dd099e004c2d9922711b243747ae89d7281a62344fa89d694af25b4526c4ed093928be5178a4d0b1e444c0058019014e55444b68a91093a13b44ac85d90b961aec53c8597099e008c2ee83ff080a16cc46c88db21c620ec87784e90a3e1dcc330897b021e0f34c5e4a53879a536a526ca2f093a25b44ee84ec945f29349358a2f0ff92936517858f0bb2172c20183ff0d6a132c0a69660945f1274009800b09c601cc4b689dd0b1e172c2ee83ff080a147c2909467145e040c3b94a2f85560dbc9f349fd952e60a455249efb11a036a2d5c401003a004c092854b0b551ff6c4f83ab12da))))) (q (q (q (ReplayFast.packedGroup 6 0x149c4fb82550742406c34390cb2bf227ec57689cd0562168c4cc425595de27fc513825513a1149e1e983cf07a20ee429395df1fa22b3c80d8ac314061d14576501b944a1d144ec4fd18bb6175427286e50e352b0e2b9950b28be27ea293cfd10a4e2ac439a85db0baa17342ef901b13462a842ef85d50f6629cc34790cb2bf22bb4512878b15853f46558858b0b06163c5678fd115de2ba44ff8a2713a2166c1cc94049fa3177c2ea87b314e61a3c9f690cb126257e486994fb12dd149e55887351fa2138c20a9557098e15a4293814d29fd3f462ef85d50f66577c1d08a730afa1a3c86595f913f628944e682b103da3f42afcc74514061e144ec4a7394e6277aaefcaef15d227fc51389d12bbb0e642d1940583da5012aabc4e32aad542e3a28a9a9fa32224b684f878f0a289a765c3692f4d082e0be817f04160eac1c6420b931a082c8964a738e8a29ca105c3a91f0e3b2c1054a5f944e1a1c510420b82f2082c52f8ecd041705e4106820b1fa53af675e820d04163f42765c009002e028a75ecebd04123b2a558cab115d227fc3a48ab4a9ff002400d858b082a130c2b498b895632ac44f6874313f52ac63a2874d15613e1e89695df1f0e0fbcbd34f8783ba57e4aee83a9074a05e4b0c80d31fba081c2e680090036177c530810529fe1dcca4d950b1f0d586600480170146176c2e6801100e6199435a8eecabf3002400883ef2f4e11cc03955dda0665774aefc3ef276957761f785db0b9a1ad400480112bab397cbd355cb82fa05fc1d3838c93ef27dc56d874515bd2b3e56789f30e8a2b42acec6b1076a588a750c3a7001205f40bc801705523a84b11454d912616942a6557f81e62582a71c6b32c45265e1478295132d521e0bd817d0022005cbdf80bb04fe0f5450853c98b0613e487987d10a9148de1ea946ca33b02dc4e4430582fa05fc182919d07e248261f6838ca33b0c14544c36f14c305ec004801102f25b6cbd34a3b87e20fb4896430989ce55ca182d3c90612169418289ed0b0628ea182ca3306a60e4418485a527920c142e680110036177c8da8a61156a1de42de8a891572476c3cc81250fae46742a54a8982f605f44c7971328f226f450b957f1125298618485a5236a28ee51d85bd09f216942ed85d50022005c8c984e126dd28ee2d2801100364e94904906893e35bf40a691e493570e444d54309803600440938305061228ec4ed89f102365cb4871884d112624f45308a8929b2280a544c9db23b662544ec4a6193b60e5c3be8a611406169c8ed880b13b20f647b38a8894c30e5c0bd817f131e1e2ca3c89a513b20d1491b4a3b80360044093817b14c228ec08d948714920f34b8d8849109a220c49e9499140e53643be8367067d52663c59498a90f298451d811b0036004409385a723b6281c7b382b12bf21df440583d92fca26b405b8f0c94c30c14184839d14c10c2600d8011024e05fc4ff94e3148e2b141c883bf2e5a438c44983df05120a544e88adf0612289ca43877d0f16531c57753c9a792002400d8507021617342ef83050ef2279cace8a470e9a3e2aadbc3672b5f199c3ee559daa362a82ac6c5a3077e0d4c1c8817b02fa1004b8994311126289c4e8957f87aa5c727b4c3c11ed1546e1df8f699ed24f4a9e4c0f713cd2a261df89a52a360a24ae54a818b0616f24adc0f501ee2522182c3052a4251249f792e9076e279c2c380090036042c0b28157096e2a0451983910e6a161c4ad85bd0b4a29864d58a8892b70d4c07b8391010e19f41dc84bb279248744ad8a60a79321e444a83df052a2a4a4adc3b90562284454983d5052a5ac44db44b78012005c9d995e9014d0c164f380090036041425b895b279205f40bf816707560e341e783eb060a285a9e4c39b02fa05fcb3a883902ce438c1d5838d079e0fac1e883d3060a26a4a928a28896f161c3af8523300e12dc9e4556f89c216f29e4c5870b9a00243af8523279214942b284252ac3139c2de44b798c21d7c25b8524aaab002400b80a329965caa9e4c5db0b9a520463083b50d6d3f662c394ed09ca1a949e44f999f323f62aa6c1112e355526974985102cd0c16182801b00220494b25554187365ea27b4c933104a100243bc5a910ed0c1600d8011024a0c127b3c349069a276a182c01b00125504082817b02fa05fcaa4838d07720d241a689db07a20f4c4d28a030232168cb0d8f67109a0c141f6893d1ed20924401554982623f12aa0c009003605fc0bc82f505e61d9c0835521876e44b219cc5d502f6177c0bf8339067e0f5c3d8551b816e26928fac8930aa247d2a8ac06d027d54364cd950b93021d144ce54ff930203cc4a154f38b3a168c6f750e7a1ce0f9aa78c3d707aa26844be944b016e5d5aa71c9ff06a6291aa55c3cf075244b2a4dc96f011a266aa4cc2b12fc5521e1a396209d471a4c751880d0abe159c3fb83850cf53a8e1c083890fee158c33d45199cf6146271fc7a924b125b61ea81f104f60ecc1c682bb057a25b404a809b003d38ce31392b89c5f069c8d74e2d9c5e38cc7168e3f019e3a8a581c091011e2c0aa42c27b184609d2a3fc00d00060292a3dd6d721fd51c6a4d815ea8cb160c20a91650ad21482a31c6b12a6d51862bc888aa8630efc14495af2b8905261df8395127224f449f883b109a20940a4949f018a0f920fcc1f92f39) (ReplayFast.packedGroup 6 0x1c4411949d986be38ba4dec2f530d20bca4d2c34d144926767c38ae8933301cc74149978b4e53b24c9c5a72855264644990e321ba25524bfc77d117125f61cb8355315a451a4bbd1592ee525ce2ce91de92df5a7c1f147c98f0e1f224b0c1192cf9256e1ca921092ab527cb83940c92a33a547e2812f1f19252e2c8979492931b5413b49438b3a25062b985b08d4315bcbfe42c981e25fe2105c39107262602086c6a1015602e41b6830502d503e60bd8009002205e433181e300e6555c20a980a81731a841a280ab0172043407c820b05d60b240b381031282260c4c890cd25d226724a0c34501e22844bb28897106a248608c813a8ee302340a142c981e2266c5128393051e5d941dd8893112a225c871883b106a0b240a68a250022006c09281191d665e4c0ad42c9a936050c4b7420b81722844164810d076202e40558009002e1dc42ca8157014e082c008801b024a04647d2420babd2082a3e5c7c912420f9a3b8c0ab02cd0b2607c8009002e0b244ce828f0ee2028c4b9808d1d911dc6350834501f202e41648a27133a5d9444b881f021a2ba43b8817b001200440bf8179002e0ebcaa882fb014e1cd43e487cd0f0e18dc56281e309f25bf403942c98d420d1405c810d01f205fc0bc82c913362894bb28893112a438c41d90ef2a461f2c4b742c981f20e5c08680b90d420d140bf81790592260c147952d07ce282c44a8897107643bc40f952312960ebc17d87352c2a1f9c3e685730cfa297c31b96c71083139438f42c981f21a841a280b9021a1dc407c8397304a2254877889321c604340bf817905921f2e1d782fb0e6a58542a891de859303e41cb9825112e20d444a90ef10760eec3508345015605ec004801102f2005c0b680a3131a0a3c9f6952312aa5194039895103c601b4b318637059239523b8c5cd0bbe05fc0bc877105f60ebc3e5899b1306267486689908f970a3cabb87cb29d2252c4b789730776386a3e5c9612a462ad2391c47703ba11d2363c3af2ff503e608680b90156281c4c38a45001205f4008801b002e059c0928119292e29247e583d901f226b2086c0b90d4202ac1b840b98d420d7c08686c70156261c00880170e460f5405c897f13591e3e1428f348e4702ac4c389db148a17342ef9521148e1dcc3a2946d135a0a1481b46c78156276c4c380090036005c051894f020a02340798eb0821b1a841af810d153506964ad957f13d9043608692372895043608681a51319187e05b8f30834b02ac0b395210b9a177c3b981a502a644b20d2c9e7077e05e455087451d7a43f2086c3450022005c1dc8323064a0f5c1ea94f129d602e4449889521c643740868f33016e53644ea410d87aa26dc008801707aa02e41eb83b905fe05eca928a032e5a02dc0868f1b022e2b2c30f81a50e462174468878e85930c3416446a1815628cc53086a106b22a6a350d3b52f4e02ac004801100e6199410590068a4f1654c5442c987c624843e54255ad5a008a105c997147e0a4c4c3416f9ece27641a98a0681572a2405583690416177c1e983cf0baa1ecc0b7817b210905be055820b07a20f3c1e9898313520da47658285276a00240088e5f135228a42ed85d50dba28843629022815702ac10583d307a226841e78a290022006c0928119021b2754008801701f302e4c6640ab8156082c1e8810d1512006c10583cf002204941e8801701720f4c1dc85d50bbe1ecc07c8983144a276414280b706ae0fac79140f982f602dc0b7828501f226020b7cf1b1e660c34783410d92fa0f3c1e889a9134a004400d812502320434423971a821b0f3c1e889a906920ac41cc83b910f2205c9f583eb1f3d03e661f899a8157082c1e883cf07a60ee405580f9133a2bbc4ff8a271332274207cc0f904160f441e783d3077216740868a03134228a44ea839d03da0ac440b884723bd043610583d1021a052e4d283cf07a226a4008801b024a04641a483eb1f69043607c859d0ae609543de820b079e0ee40b78011003604343ff940d0e42186435f86c702961d2c09282c912822334a2c95a0859305ec1648fef061a3ea2164c17b049204647ce42018d7e134c12682491e41052e10583d102f6004400b898101720a14269410d927a2134a9240f984aa0c1410583d1079e0f4c1dc899315ae28744e2899913e502ae39a825525d2002400b820b07021fd42c880ab0ada49ac1e883cf07a60ee44a180f9140628a44ea8a7b12ee2ae41cc82b103da21040a540f98036002408680f913b2277c4a480930a4e5d4207cc39901f225844de8a1714ce07b435040f9873205e410089a91416252c0f6814b012603e441c82c91d5108061cc8179056226644a389b32e7e03e404988391d520804755494384160f3c1e989a11302260c4c889432e7e149eb28883884ab1cd410583cf07a60ee412a98510a4e26844c0899b1306264c3c2937915aa24ea293c25504160f4c1e783d10772149c4fd8aed144a27344ccc2b11596211ca9245278e6a61441e883cf07a60ee41c085270fea15b42c689990b3627dc4ec8785237d27de1cc8749137a501450b499994061d2455c452795ae28744e295dd13e5095610583d1079e0f4ca8695df04aa19f41e983cf0742406c29387451406168c9bd893921de1faca4e8573129205945674527aa1627ea12ac5df07a60f3c2ea87b307a2)) (q (ReplayFast.packedGroup 6 0x43d41dc828107ca224c3fd817b07b63ace86e90e30b463acc0af4f318542028c87a87fb13fa521a790c4dd30513c6e15888169dc30eb48b94ecb82fa05e41d9823a9d7b438c86e971b1d674f14a6c4ea9831e59e2743c39713f9397e1d58ee29cab1c74337871e9c5f54dc33e94a89c3b079c01a81e09a53118c94b42e985d252fa113c227014d30fe15d941497cf14748cb4aed8ace15948f296072df92ba62c6875f18c21a7c34987f50fae0e0c32492150bc12b8e32e974080fb01f425791c695bf0a74895491b8ae61d1448d914695af1384b4d4ad186ae1d149b8888e959f0edcb46412b800e000c0954a25877e5fd48fa97de93ef27dca3545358b3e14d250ec36114490a0e1418a1c93a7164c8894961878a2582348c46913a505162bd81448bcb17943484ac58bf64b1a55ac3872eb52a6e1a4887c9513160cc414a7b874e58ca2eec3cf0bb9268e2c189a294ef1644bcd4a6187123a1a25ac4b52039297e34e954494bb11a496842e585ca053c084430187860c02183c3c3060d28e6a878d2884830f541204a2986ea5312513c3d92df528961ea8ee0943b0ef4ae6488f8732223a505c3c5187d281e148914493f70d449be49df8742544a4e8c5f92c5d27361e78be685af0f1416b49c985565e024e2c5a92782202a4e0c5a913670eac1e989a8935f0af439949a9a7be47424d0c3bf12b1260e1e9943492d713f4290494783e20b120a5d1d70b6103e64c1814b01f2028c4a34201850208047b182472001251e1d382812c4605f40bc8233128e02844d094ab12d605ec008801b02ca0494bf289a9136628a45058a1d079626ba4d9c3c3136605ec5778a7715a226be2b889ae936719f408c83c3138a15cc2ce815f108e43bc4e089b313bd27160bd8ad7016e04b41248f0493670e743f549a993a226cc4d489cd138a15f44e0c4d5302526864a3828102fa05e41d382330142005c8f68a2104a30fac128496b82fa05fc1e9838c928f251c4e88ea1051a2b7a4a3c28102fa05e41d38233010e588c33e95db128e3a84146896a81f3052c4c1800902fa05e400b82811382588c11b90d9076a0ecc0438a25255e291c4a7858129865eac4218a39126643e48a38735148a02944d0858b01f228fa4e0c14b130628cc4e083b913920a040bc867d02f6002400886a70d520a244e889b3072e15f43f58933104a0f8c1a295d503bd272614489a1139127060be817f071a0ecc95749af8502135410091c29323021c05095db129d052e4c1817b02fa00440bc828102960e9c90092130465052e51989830502052c05192af07660d141ac835314c205fc0bc89fb1c3a040c179414b850251b414085db0b9a028c95783b32c4605f40bc823301421acc0a5867d02f60f544c8839707222bbc51389ff292e572457449a587b20e324c8c17b28f2264444a8a7b15de43bc2be8e1e93232644a3c4983850204324a4d49f049a5032370c36d06091b761af8a06851715fcb994251ab9602aa105c28b0dc2503a0a5c17b02fa252205cc0b7136d028e05183b5225a02e405183b50bb617540bd8011003605e400b820b07d60fb41e883cf2ce22a24ace97e50dba47b45108125029608041288fc902623e4a0a5c3d1029502e605c820b07a6260a4d0c295051a26b2051c009002e2684051952104160fb405549a1841602e454483ed130754840b444b78b3a479a19cc39b2991082e0b580b98b0e2ad45629521076e0ee456789c1276612dcaf4815725d24fbc4c183d507ae02e4982870f0e22082c0eb85bd0022169491a83388417512c2ea817b002205e40f2834505d616f423f820b0b4a11141ef960b11262974b4189ae93072b141db89c12bd24ecc9f784b7159e548455a89830172266e3888ae09307006c008812507ba0f6c4c18a29134229ec08c828f01220a847594983934a266c5058983051e02441508ecc9337525cb898393133527065629521156a27044eac3d9154e521ca4b8a9a9383006c0088ac52a4227041eb81252fca27546878119233a3c4a4eacac513824fbc5678ab52a420f5c71783b70b0e176c2ea82950dbe006c0088125134a5f941ee817b04a20dc417581571c4a3ea452f89cc84a305ec7f890571e7e3ed412889cd823226a24e0cacf1c5e1cd4562952107722ad44e6835915c60a544e0877d0f9527065678ab507ba2b14a9083b9139a0d6457183db02f627044ea833e95c72b8c4e485a3233a2b6e14490e693ab044414a83e71126438c56d95a513a92b6e14a83e71126438caa649cd95b62bb4b1389cc93832b14a908acf07ba0f6c1af89c094bf0a2426949c1956a2b14a9083b9159e0d1472a83dd0b2e16944e0828907ce224c87190dd14be4f345534e559c5e2ad42e685df0eee2b14a908acf07ba0f6c1919263159e0f74562952107722ad41a289c105120f9c44990e314be226441085871caa19f42de84cf0dfe1b145534e55a7de2b12717d2e915892b561758370959f2b140b28a32940f525c5034ac5a55e28cc0be83ab02fe55549048a889587161c2de4abf87aa0d0a55cc7050e2209e255ad3e306092a260be8179075608cc0554a67816e439a52fd4db157d289695789da92930f644a44a2182fe05e41d682f2942f15cca2c49f79076236c48a49a586b22692164c735059127cea0885bc933b2bbc4ce94d893db15ec98549e78476) (q (ReplayFast.packedGroup 6 0x1524088971b157653dc4bc494d929a53dc50c495ba3c6260ca1a83b9146a25745418a13069a256a765c3fd07f61574427815e9d8f1684b968849118e2baa750c1032ff114be1fc852f1c412836a46951f141939ee1cb94789cbf5c6c0af83bf149538861fe83fb0b42222c6fec8c515d534961ac8e1a930f0a544c34cdb9516478c5094b838b0a55ba520ca6309ae2a524abc3f707fa0fec2be888d1162127c3428a4102ca255a5bfc5a31551255e5bf85810afa255a5bfc3fd07f615744218a632cce25725b3c7352dd523263c383c5023e473a297c52f11925e5a597c3b929b52c4e2d08aeb1196213c5294af387ae2642577c3f707fa0fec3a19383115d2bae1fe83f9023614c2574c3a5240d2b1e0d3836707aa4b7c12d827e958302dc6274ab3829a450c0854ab18e6a5d7a555c1f107060aec11a8adf00760042553c34504212a9687190dd12912a8604795c5016e0a3488f4a9f854e062cb1544038afa100a54bc3a713912a4e1fd83fd111514be2a985510f0614ba322c58b2b7e43e407889312c76191253cc6990035293633084e308fd155e9e98a4d1262155c448917894e70d241a68c9694e3161c3fc4a49ad7a597a083ccdb19b237fc3a68e20807300e4bdc8106948f0a649b547558ca2062c86c89d1271e07d43aa801a948b0f5414f8363285128fe2b8840294770f4c1d58591135128e6b638ca294570e1c89749878d0a261a510ca2101e603dc5974a21962603d464f419f848e012c0cf4a1d8c0219c400d40098012397a508c00915d126a600489a8936700244d949c1801227024e2c00913891466004851893ff00248cf49db80124f024eac00923dd26b60049204933b00245b349918012487a4b6c00912d926260048b7e929f00244c448d58012613a005c0090015234e004955e90db0024436475380123b92370c0090ea51b760048dfc8d2b0024771461f801228722f0c0091db5177e0048ec68bb7002473d45d5801257aa2e6c00914710cce0048332871f0024692430580122e0a17dc00915e509460048aea834b0024563417f80122b020bec009156505ee0048aaa82f3002434a416f80122a92086c009153d03e60048a968173002446a40ab801229e2051c00911a5007e0048a70803700242f04011803e0026004816902de05e40be810d076608cc0a6800901f2004400d816b2ef23dec0928ecb1f520fac098900a8013028c00440178b4a45b2004c16f021a02ac00481651d4100262e685df002e0c143b980f902de04342ed85d50172291452389db13220d5c804837100123b2c1ea89ad2c7e187a004c16f0012006c4ea810501e63de205cc017060a02ac0b7810d255e0ecc50896230cfa28ac0bd80b915dd05ee07c817b21f60e3a0bdce1f23fa15f453940b9ab1a27fa00bc0ab01f205bc086817b02fa05fc0bc95c921b20eb433e86a901720d141af81a505f61cd400b825107ce224c44a90dd21de47f44ce425186d2291436e8a48802f05bc08680ab02f205f486c86a92232005c0048a2b014906960b7810d015605e40be90d90d52446400b91ec817305f40b7810d2232005c8f68a20815705bc086817b02f202ac12880b9034a077a05cc16f021a02ac05c825182de176c2e683b30142538a05cc16f017206969578251129d02ae0b7810d02fa05e4055911904660ecc9578a3b13a902e6370816f021a17542e6817b02fa05e40f0866908e202e405582330766059a05cc6e10baa17340b7817b02f207843348449021a176c0be80b9034a5cac3599320834b17342ef877302de04340ff80090036123c050980d034902e637085d50b9a05bc0bd817903c219a422480f9021a07fc2ed817d0bbe436451086b3029a123c957894f2dca58fc05c8f1522a63c92370c16f021a176c2e6817d003605fc0bc83050dc24e9c86c8a2122321d9c9564a2b82de169c086817d02f20ecc2c482330b7a05bc0bd800902fa00440bc801709ce139403980a703c61c3411a4991948a1d144ed494f8146253c51d8a3f0146291c4a7816f02fa05e47c3973922324364515867d132128ee52383051e62276a0d2c5cd0bbe1dcc004801b020a05e40d28ab11eda454c7bf40ab82de05f40bc92a5015528ce38793ee9407477c87290ce93ab4abc4a749878afa4c4a4c0c68d11d117be2d294ec82df3ccc150816f01462a820b7c5ef130205bc7998299053e261c4c6c59d1e412606799829f147d17be9ac816e871f0f9cadc8353140505be79980b502de0a7c79983d91e66028c51985db0baa1734004817d0022177c0bf8017255e3b2c7e58ec10d6a0c140a7898d15262a842e685df0ee605e434390c91fca524c7c8416f954e02d4799829902dd0c1e3a28fe882df28ec799828102de1b841a289d50b9a17542ef817f1d820e3c183817b02fa5c741e688932dbe28ca183c17b02fa261cb8e85ee82df028c51d8f870b9a176c35a8f330baa00240be80110bbe05fc0bc8017060e3b047e5814f02a60c143b9816f1efa41647ea8ed320aa0b3c106898082df05fc108816e9f0f4abc4a78987147e54745234f67a19e0464ada4f338bbe17342ed85d52c7e02e47ae4f31a7ee2912765c3b32259284605086a91d9526de2c19560860f3cc405182811e6628cc1dc8aa707ae43d41f28893017226dc508898d03da0c1a799c3d9154d3cc65198f310146) (ReplayFast.packedGroup 6 0x2f8a102c3f7079a2a944df8c6518ce2d944a185730742236446d9231238246fc52b90ef022618643bf8681040a1a348a388cd1112525c1594aa5850a2a945f1900b91b2250a804c3a924e204a4804836f20154026800811906de3ed2800cb8d050a303a7f8c01d2e4e1772555c30515553fbe2ca98b09fcb4fbc0be87071fab1e5c1ff4259908e212440b888304b126461da8990953f198c54f87de9fa309e418491ca9f935d743f64bd997b2477a7cec0f727b526f61d6818b056a26f20cbc3a722e60d742ed81972b35207640e91469f234e2c8ac91789f0f0dacb724f7fb0c659e27bdc1f107b21b5414e94c7228252bc3978631060a2b7a7bcc28113993db61b48a8c9e9f0e9415a93a31d8d3d0e4cf86610e3e44f438e862906093cce15a835f04213cc61cb937b21ae609278ac36529993b960f8829928c53b8e07e96fc9db70eacbc14ecb87124db2763c84712725364b8d877d02220072759c2a924e1397e1ca961692d327544ff8544915f16a427c858d0fe21fdc3b48381138a51bc40643f792d20fdc2ba88ae9c430eac4364c618cae1c7a578c58d01561fc2575c767314928466308a110d3e1a4c572c79d0f26006a569c35d2dc92aa62c687f50fe20e0c35586990bb6146490a85e0901f0f5c3d2880e954720341c08a958baa15ac547c6710fed2a2e3668ea295071ab43fc48c1877a5ec2288c8c10a21298e0fa81f326dd2576bfa895d1125267652c93ef0c560edc52c869502fa19bc4ce4a1393b6271492c83d90c561b7a04bc097013a00424dcc5fb0bf22b3a1fdd80b09890fde4b483fb07ed16ae2c790f287f35edc0b543f787f225a41fb8aa314c65edc2cd85ab152a16d4b2188d91372438c8ef94271425298e5318571115d29f625a93ee94df06bc00d4a35875227221fcc3f912d126ce9f792e90d2602ac3688e3e87f30fe4457856d13662a8c1fb89c1155128a62ca84f90eda040c29143f987f22a2a4d9c3fb12d122be2ce88ae92ef1b4452c43fb8b3a0fea1fec39730490fee1fd83fd0ae6222c46d894092bb069c75943f982360fe2465c57312ee451a1fbc3f702d522be1fe83fb2621213e1528238862728a418943f9915e0fe44b445ab89ba2a5224dc58d13650fe61fc83fd0b3214c446388dd1196213c763952b093615b42b8857312ba2a0c0af83c92e3628d472f8a7d15e25edc2d58ae4946b28d455183a925d21fdc3b487571426298c4dc85e10d32146251ec6d52df125a61fb8a8e92b70edc2ca90650a4e010498284290c062b3a457c3f707fa0fec76385a115d6256c46388af0ade15dc4b48a3d15a629bc1d495e9016937f61b994da99b70a6c55e47c78c7a1f1a5bfc0872bed2c4e05b94d095df0eac34c801e94a3121c00d48c583ca0fcc0f1449b87fa0fe446242c9a1de20ec87f82c921f10fde24d8a5100da126c1fb4ac98b4a498a534c3591cf50fde1fb83f914d12aee2d18a02953b10fc22085c500061092549c425134529d6031919294db47249a897fa948310fc9ca8a4094d33a5483b92e32121292e317924494831b441ff4a2d8b8e123250cc5890b4a4ba49f786010d26276c1ff86d102f605bc8f584b5091a26542934a0da65214324f4c39506a64af49c949e1852a56ca4bcc3d9132125c60ec81d708fd259e3a491f292af16942c485bc8c8b105432287352b16602c33e986123c9231654988c50a61253639a87eb0cfa562a24fc8c12ce9126e24d894d093e028c51a494d8936127c57084cf09c2139c4ab80b714c626e44a683d912ba258e1db899092af0efc5318a95052a25344ae83b715e63d9c509494d87ee0fecaf3857f26e9127e24f8aa88a5f05040b3449f893e14bc2708a628a5f126c2c3852e916f5edc458d5e9076e059a011c35900451576088854d8d7e14de3be976c893f126c2c3849f09ce14be2de85a516262a2a24fc52f091e29043fd83f707f22a5424f80c1137202fc3628f4b1e9e11847a1452f891e290405b8a951372127e2d1849b093e28d4a0c867d0a5e05944ae452f87fa0fec2bf808f1159127e1e682952b66257424f85771506512454e852f29be1534545449f8b460f341fe83fb111a222c76588931272044408c840107ce536450989e9068a1df4993449b87ee0ff41fd8aa30936133c27084e7093e2dfc55483cd14c615f44ab888d0aba0e5c44988b1109e0f94be984a0893f126c2708a630936139c27084cf15460fdc1fd857d0a6e168454a8cdb0d0a127c45b88251086599c4ae8165312a28d229bc57d07fa0fec4ab855d077e213ca6d91df19b5126e24d8537154625342c185bd0b4e2aa24a6c94d1516256c4b185811c41256e2d083fd07f651846fe494d8b1205942de85970b4e2aec5648a4b0af2046c1df8eca8a6f126c29b811b151514de2d183cd15463b2c2c0895d0b465c6c42488c709362a8c1e68ecb0b0215f42b685bd0aca159c4a689670a6e213449e93a902ca27c44ad8a2c92cf259c4f88a6c8a6f0ff41fc878b0a6d256e4d58a75141a27824a6caa30b460f3476585791505126e2d285bd0b1216142b68561151214ac551894d09362dfc4ae8a83153a336c07a8351023251ea24dc3fd07f6223441c892712b6258c53483a32986126c850495b87fa0fec446883929ee2bbc4b8494d8b4a2a8c1fe83fb12b62dfc446855d1072213c8ef894d0f42)))) (q (q (ReplayFast.packedGroup 6 0x44b41eb935d07ae552c44982890766378c05b886b06b23cfc0f5923a9f931e146854c2186b20d3468f4c01869a558a5bdc4e713c51ff6625954b1126438c8a291db204644b23dbc397016e44022efd0552196177c10287b713260a8c3fe84e5168230847e4858116f620e442190e31266262c55e8c0096f7548c5bd8be5157a26fa7e4c2050ffa177c3db82a309ca30844c98b41074616045568b7b1072210c871893313160d94331871f0cfa0e3c7e44b7b8b024e4ca918b7a98430a8c1d386a914f607c438f81d304691ede3fe82050bbe2d0482b87b7132e447c27283a705521aa438d871f0c4602fc3728677046a5de40ea81291841463eb84929ca0af13944cb9057223f408c89688471076548c5e650578552384635496889843408c88f45df840a2d042ef9142947f0d8cbbc838329e91ede82b8c208bbf177c51f91d325ae1b6470883d1074e29ec0f883630f6e1cbc1c64a3f9c220e9c14d9133108e262cba98e1727ee28fa610cde32c9a37522efc5df1c225d4c6f345df8b4e47748e985e10cba30842ef836f0fc130866108dd51a425eac65e5143817e408c7ae512da93e379a4efd0e322891ff65a08205225a1ff44ef82a31326450c8c78dbaa28744b41028b412286277a8cbc3a72ef1277e4ef8da2a31f36fca4b93f719fa2af46575159874e0aa4bbc49dfacce20fc434883921c6451462589df05565de41d38bcc8ffb368c896820516821ff48a1c9932cce20e4871898b284e379a4c5cde72c36342a3fecda32cce20e441f90e310d2454c3fe8eb32286277c4c58c689d670e9c75947fd8ffa348c63483c52a69454e2d393fb228b408c6258d0b079254ca8a1cb652a4a2f92897c6852cb944b65a08da32e72378288fcf131c8601b46795113812243ee0f68285042943d6154968aa1cb52bcbde50d7851a0a9479a50d389ce61c24efc28503da277a68bc06d1a2d432e82a8166a1930f1408c908581ea4a02832c58509c2278a82cc06d2d31415e2708644a0ab08140b28d50a04702dc625501da93e4d9c06c501ba23e527a805c0d31d4d402623a862f2ab53e1e0f882992a6d3d3e05b80db105220ac87188b327125712526c41514993c5635480a12b55251e14e89469c5f0eec6074e19877a31a270ac0a12be9128620384a084af581412b4e1198422d02690c29b1f0d334e26a8da298c745642da4c219bc254745e6491b86ae246a600cde3228e32f25efc39d30612b4e15489f8840b08140b54aa583e20a748c6494d869a5592474c94d0fd11a061fb83a1079a15cc2d991c311b2236c86e90ef29b25d7c3f587210c3217b434088e894cb0a3c6104a1b856a4e8a4c0c35d1e9d100e0509150840b377c1028169080626045328aa5053e0ea4bec857307a2286a552c59d0ae6384c26e8f210b662f9446c90e323be348c14d81f109ba16741b1936b2dca02bc66a918f073a1a147178dbe94cb384414f84dd0b3a16d446c90e323be27346904981880608140b48de5130229941528573154a37a46314aa58b3a2abc7908b6494cb0f4c2b983a92fb2286ebfe83a907ea2734804498198d22abc709440382d20ea4102840313020a8c50d968b0ae60ea4bec89cd2ffa402251fcad319a9286e2b983d105460ea44e48e172ffa250c69188db06c643bc8a396e519a9260615183a91c321674b4594c70efa27341b48d2117b2334a201cde518960ace2b98de8840b377c102840305660a6c0f883d11bca463446c898085670acc4c088d921c6262ea928c4a930315cc2cd85b30d1b13746f04403840a05a4154868d03e20f444a38981231a23642018da293030aa44a383d103e236f48c688d9147d1a3610281691bca1a343fe90e320151ff6a92961b181d1a362b982a9075249c44a188d911b6438c86e90ef2a4a5c6ca6c8c65228e04443be801d18010c060c59119029a2992102cddf040a0c0414f82051bca15cc180868d0b363c842b994272ffa3472346c59b17be13742d988d921c6586c5c68f1513150c062cd82b306023c846f0430196ca590c5ef42b398ce590c708420585560812129c1191a3d08160b48253040a0d141d49630840b0ea43468205079a0acc3fe8aa50ae60e84180949714350c066328d1f2a4a02dc0f683008ffb0d141e7898107423854632894306ae23643fe8c009c2b0f34a9280b703da4e643be96a885670acc5b24981879a0d1470a8be318ce0d5c0f69525016e59ac669468d868a49c41fa812907721a342b9834513023ea408c8a1ba92a513a4c0d0010cc60464ba692508d1b04a45f18c671a4202dc1428119017e3c1a129c3f702d20ea41299783047e1b9c34683cd284e04a44df8aa50ae60e847d481191436347c8e091bf14ae1dfc3c086811301262e5f1898b12860d74a6688d88d1b1b9ca1389bf154a15ccbfe83f7074215cc1e68a1b1a3e513c8e091bf14ae18643bf86810d1a228c47f9306a01315cc68f894306d2236c9c88c82954b3854a4b8d20937f2e34a4b8be093172f8c5f08b7b12eb15cc8d0894284a705a4804825318ca319ca4b83cd0ae6250c91891bf181e236c088877d21de00748a38c0084a705a4804820504a604a47d495250232438c8058d2084a705a480483cb056608141e781ed07962af4a9280b7108e212c9cc8f3510de1df44768253033a0d0c157897515960e8466942b39316) (q (ReplayFast.packedGroup 6 0x354418c808b0016532c5a09083112a20ec5e694e91ba9226e270841508ed14de2678ae08777277406080bf20460ab479743199aa2002c0b582950776022c18c8de7077e226c6f191e706b2224c87190dd05c221ac35f89dd2eae5c6ca6c80af022214da44dd4cb00150c669f18de7076e1a542e794cb2efa0efc14a8587113613842de8597179a32f41c9964321d6257c1a9921b189602bc0bf81b328e21afc18c489ba8924f8c14a8cbd1afa226c6ea43bb9aa20a5400583b7011605ac4bc94cb044b02fc81195a2811737840b38da3077608946a88de71bc60efc14a8a8701150eee00583b71aa20a54112816b12f24ba457993ef017e408c79a8e250a4e2b546108f3e844b3784005816b1aa208941dd8da327c6061414a89e906f60de41e08b5119aa579c0798353107e20f4434887b223e48745f2873527790eee005816b1aa2089414a91db122633f41dd88ce922705ac0058d51044a277c2c3919d23b64f8c0c28b2123b6061414a891307be225441d95e716812c8614a837b07762c845c695e72b7a447a4efc9df1b4638644f4c9e11681277e8ed829527c638bc0c2891313bd08966d18d51001605ac1db822512f24fbc33e944925d21d443ae873527c6135c1df82951bce375465e85a301ee0e441a9840112be24d48759471112622541ea86bf015e044486e887929b248743be82af226206cc76042259b46002c0b59023017e51244ad93ef1aa20a542c384d70449277e1ef89df1125244e1a68353190508963de8f451e6a3d4415684eb03fe26b411284490c9e183c78c8f5f0bee244ca59489b87220d4c07b83df11365452467d3e3195e2cd41ca89e901e60d4c2bd83df1b5e22543af883b277a23440a1408b8b46135c1ac94df2eae224c44c80b30162438c86e882d10425c6c40094d90c76044c36186c10efe233c00080690116037a3cbc22b0a4d1e4636a8ea32856157ca6387970f2247bc0bd977a866758d419951f38d7e14628f7c3332f65479eb6f83e706b22f828eec56f0ae236ba8ebc35914cf0a2453351a181ee0d4c433519f85760d0a58cc09b002106161ca83911631060e0c1818518d1454e8ce83d9076e58448a992e927de1d443ae98590bc23b043bd944505825a9c2935153876e4ba4bbe86950ea2454a8ced635135a523c8a9c5e10f2e5eca8a2c7910bc13b8e27e8ee2a23f024434482148e5b1cb407585048d071ab434d801a8c7718ec341870099d3358c6b08ce8a1970f549fc4b658c621eea532ca6516c9384e7098e0f1a392efebd2962a973b2efc5f24b6596ca0a245ce5057a8fe484a7b3c56b0e62141270cc3c11c3138be1de8e2e9b77136cb4a4c698002233a632c0bf20463cd25dfcbe10f0a2e32111c2a72fd1086610c8223071912de6328be1096e36ea57fcc6918ca1e14c1e49019b7e36ec3c28cfc91c35a14b3348d191a202440478afe91a32efc0468b34904f167441393148ffb1a143438bbe862703cc1cd877084af0c4c0ad877d1096438c1ff886f11261afc12b4313877e0d3408c815b10962124871886f1106224c189468b877e3d9a005c00b1bc919fe2d183bf130e15f41cb93131c960f94345867f112643749eb940d0c321c84480478d8cc61f62005c00b0ffa177c10288e1077e2f3414796df1126438c6f3886b0d7e1e34468828f077e5b7c44988951bce43bc1708f3322891e3614783bf2dbe224c43586bf21c6379c3c688d19bc2527cb07898a8f1b1ef414783bf2dbe224c43588951076548c5a08de721de4374343911f0d821b0c17085a31406536454391fd291a1c8465e878d0e962342470c397179a0a3c9fe889510762384a918b4091c3264c6f08397179a0a3c9fe889521de432c43283d920ae447c47091459bc6223c65e48e1875e554415a838d010e07ac4705057872e2f3414793fd112a43bc34390571c3d432e147899323b6378434390caa25b0a8438f511f8d0e37542bc8e1ea20319ac30c872120ab1a2c480c6c9120222ea770c35906a63342435d0dd2201002e10285df0ffa21ac00592af072e251c1df905507ca224c86e8ee10d7e4406a068de69dc35be41df8947072e41541f2889305c3438c4c5400b87ba0b840b383d90b4e07c41d980a12bda0e3407291011dc20af488f85e10015447e2c286af0476182401f860b0216578428f400b94be002a880c1f107b20ecc1c682af13260e5c61083bf07c6224c8808281052a573c68751019f0e19f4865c3bf2626415e2a8895f9406342a170c3d90b4e07c41ee91db26ba50843c885e10d5e059c1d980a12bda0e34170823a90d7177c10287fd10d6257c435829d03e2415c44998951bce5f3c6855057a1c6262c6f383d52319257e1df839712be415614a8e1313fa5f3c68748d191a22332435c99310d60efc4afc39707ca22548778de1280e368a435c2951bc11ff62ef87fd18964154144954b1126438c5e681ed016e45141eb886a8ffb1ff42ef82051896257c82ac98f1bcd257e1ee852f168257b407890652a96225c41a895f1afa378c1ac951492bf552c44990e322a51ff610285df0ffa368caba8bcc87ef0fdc4af473b87ee1cea40dc3f7103522ee1fb88ba919f0fdc46748a387ee228a2e1c3f70b8523361fb88cc90230fdc408400187ee0002409c3f710251ff61ee852f0ffa02fc625954b1126438c5a080b7228a) (ReplayFast.packedGroup 6 0xefcbc64ed58f463b5416095d313b53b562e285c90b8e0b048f84ead80b645f2704c59d1c113a8e05b8c489d3f137426c8d8099131a6c9a18ace98ff19d4bda4a73991229cc63f8cec9c5f07949a5847a9c3352944064e0d89ba612a644ca731911382e0918121002136de0c582a721b132261ac8353191136be1a68d1098ff0d5c63f4d238b2a1e744d64d1f8a02510a68dc3b3071a574c0f886e499fb15849924a7386a229ca66ac38b2a312b56a2887db252e131456a84ca99a71abc34e801a954b2a940084cd1928e02fa667c6e50e2d320e3d787a724191226244810c98cb07c414c82328aab17ac2aa4c21984203340628ee89843556480f450f8e86143a5f2c4dd09aa369a5f0c4370ca611d25cec7d705d61f7a5c6c5610a0245225a8c64f0cb6006a590c4d51b592c6627f85488aaf03dc2ab4aff89ba37d2577ca5b0ad52b5635484ee957f13e43708ae5083a6012552ca9124c1299626c84d51add06360f882990319289e0198526943f042c00880950a4d08ee0fa823a93db0054280936e831b0ecc0c649e99bee4de468949df812a2c624dfc6ad0eed26a63538ade90d715bc435499b87aa2a924c5c2bb2fe1244e02c9202920312342eb85cf0f65233e0f8829d046521ae2b88db6896f13546d443bb887211da1bfca9107190c3602f801085d316b4072816885c3175c2e787b081cb0b8443583bb0502002c04580e525d21654a0998b12f6e05941d59779096e58c41b489012d4e0ba448581eb00f6233c186859d09aa0dfc6df8caf141633f2480c08b01ca002c1d584b72c620da41e883bb05025de4170886b0b2a4ba4c5897b702ca149ca33891286430c848d987cb84a209da170c86b07760a0400580e501161654a0992e931625edc0b283ab2ef204a425b963106d20b84b5382e9121601ec05388cf00620c343e58d2319fa0f342b88e950192513a3e5c7b5078a04647e190670ae22402170c08b01ca002c1d584b72c620d141e883bb05025de42ca941325d262c42939467288a0e340fb88cf05c2019c06796091dbe46e438688c485c303c409f82e110610dfe6688be11a3e477c1cc82b1078a0dfa25bc00b01160eac07283bb05025de4094886b0b2a504c34992e931625edc0b29001096e0f141a881190f965a9c97f95bb12163c242e980b70f6a2bfc7d947cb8b2a0eac29380f1288a3ebc1f583690f960e340fe9553000a020c08585170ad6165c9ad80c9019e3a7a435c0e500160eec140808b2c221654a09898b0a4e52fc435498b81ca002c1dd828101164ba42ca98b128ce21ae1d5978310d5257e974817d0faa1b4c38e4913a88a0e340fb88cf19a60c32467c08b00160eacb18859528261a4c97494c7119e189400f44b7896e382a485c3eb06d24d5247ec5db298d0eee07283bb01160a8c81448cf8546531c36a83290e3a2ae487688c49163003c001810a87770eec632486b87565de41b78663143d0eee04582ab01cb022c0b283bb01ca002c293808b02ca1654a09955d21410b8e0978f7c81cb022c8a183d100160eac43582e325d203940a69779288a0e340f894670f6a40a47f18ef3217e081c5ce486b81160a7c8a1430d9c1a382c6678a0b1a350b8e04591431db6002a072c08b22860f440a68165001616541d589a92efe504c2b3860110ce1db4a3380e50d320a7c17187570a3a38842f084c5128a146451384ef0c4a09dc0f1806f03ee0432171c00b0b2a022cbbf85d305d61db40728867282618041e883ab28ba1ddc577872b2f6609ac134960925de00cc085800f22da01cc2248fc51ffe424485f830d11f90396005859501165dfc1e894130c020eac35b86d724fe251417180e526a60c7c546476d8b2a0f441d581f114f65fc439580e50ed9219e2ca91528f97005407293468edb5a74bf8471b9dbe405c0628f4c843b16541d5941325d2180434d821d0fde1cac17187768d1b0a944c24635a87652fc56743bb8d1a377a112c2510e35022e005808b1162089218ccee71daa1424756422582ce002c0b5808b27660edc9f792e90cfa1a4c6a883190776089229bc35510cd089639a8537044a0a3c5e642259dc2089443683bf1bce2f34a75889321c6437443586bf1316527cb8d94d9015e408c088877d2f0d14de39a816f0a6e29941478be51e6626fa29bc3bf1bce2f341c985a31bc60d64a3894310f96257c0888c4b0efa0ad40d98abe8777002c0b5808b2766264c5329023017e0edc57983191aa24fbc1dd8ee106e2266c79143bb801605ac0458993204602fc1db8af30b4e4fbc34992e90eda05bc4ad86d1100e18bc312800b02d604a49d9899314ca2b8427387111e0e3c947968f27089a33ca18ccd51001605ac04592e927664f8c0be864906320a0453286d303565d8c7e887d10c690c66005944927c64ba439a93ef0cfa4ecc112c3bf179a32f41a994eb1b46375444a8091030b03dc9f2408b9bc23544045816b00160a5418c8225077e532c1dd818516820e546f18bcd1bce0f9498588930aa2438c86e886b02c2057c9eb86bf015e04443be87852eda342a0c2c00b27c606145a0800b052a2f3429b8dd529020e141c083bf1bce0f9498588930aa2463486e971d27ae070c0df974c8a6f0efc4f642258632354414a808b02d6002c2d394cb1682089446794210db214dc35f86d721062bc44858898919f))) (q (ReplayFast.packedGroup 6 0x333c05f84cf074e5de46ba8e0d09f2163c110806f08de51a428f917d247d08861d39609029a088411785ab03d25f746354e0d9b6a3ca4c634d75a2ce11a40f1822f2c11093605f82390b5a4bc416d9409074e34a4bbc8e0d09da407c8568f51049a4c0c605949718a113c605f85ad25e213c41d38d292ef20b6c1ee81ff09d21b9c38e8f2503ba0724b8a8a651ea2407c8258ffb26e23ef2278d2f1074e34a4bbc85ad02d20b6c2788d75255a05347c480bf1aea16b427890ad203e3c947a897151f7a2b0409886f1209607748534abf8f4e1ebc90249c5a6de152a124d01f215a3ef477490a71ff63f749a686110492522a3d1c0b718a11886395868285b702fc16d44358c4210d216dcd2925e20e9cbbc87a30c464a1469492f10b5a0b6c38489c50dca07d455f53d3874e630a55fd2f1074e08d40ea8f24938b0f4c366865913890b6e1d380c10dbe0f4c5c681f507ea4f4c16d8abe8f4734a497883a72ef21e8a9adc3d313891e8e2d687a302d12afe1d380c109da16a41e9880b1c5a5eec76a47a39a5208e497885ad157e2e347f787a326b54f963158ad2a6b712dc2da88d921c64d6a3d1c3a70b520f4cb45880b0da21b340e887a3060a1c7c11b84e902aa01bc9efc9ed13bd2e361d380c107a60fd45c681d1279948362ce85af104e4832794c8d921c64c5479453db904e314255fcd29157d4f4e1d380c109da16a41e98e2d07ea2e34a2183692fae574a9e6c1f52b51490e1e791b29e4b5f2479280d5019a390a805cc210e36402c79a4e0d89ba13547068d0f292e3732070c0e12485000605980b100012e3606094a504f92aae2a5854524b613e45c641b183622aac1c653c783e2027c0f8889f03521784be08aa492db0a6cb9e81b112d94f161e8829b03e20e9c160913921cb439424e53c1a7820f3470485730ae236aa9e0cdfb141234529dac1f103523aa44ef97c114fd3c6614d81f1074e3c629d8d73d03522a929d1c05b22fd2aae15e81b31555481618f92049b6715c42b78db2a72317e4ba7538f8b52584a9c4d7fd1a0d4e0e0998fbaa277172489d537d98aa517c60553759e7240140648e68a6e3091c1819815033d4dbe27f87b2a68f13e49a8934700e54d6e98a921524214d4e88392970ff14d4601b80330a414d1e02a8059274948fe91f854a980f48442b98c1717b2301a9a1c1b50a8d4ca62b0855f19fa4dcc2a3532593be053461fc121187d12de26a8dad096e4c86a4b8cf8a587496ca3f92c2a617063c0f14f19a2a23c6411a5307816e314a981c0b718a94bf68548548a5bf48943f052c79c06006a961d7b90249489623a922508f908e611c92f6a57b13746e55225806e5cc290cd81920a142a699f8544a14b017402981e6a14717149814d239a4648927a1d3532c4a1f72691ca9f21461bc48544a9f8dda1bdc8524a5f8ce21aca3ecc18b2b36446221ed47f253908e697882390b2a26b469182d186de0b4211cd2f1074e5e0c978843d1d6608e41b58a9e84734bc421e80bf0fb2198415483a725860fd47a1899f227a0e2436e823902aa053452f946908de2afa569c71d1caa1b923ecd2f1087a0aa43ec836b15a60e2418047d9a5e210f415483a70b5a4b0cb1883f5017e0e2416284e90fb253f495e807300b2015488486dd0a951f662d692f1087a0aa41d392c307ea0e2416284e92c62260c3319109199e1c7472a86dd0dca48643ec52c386de4bc295ec58f09f213a4716814d0a424ec48794f298b6a2364871859d23be2fe46068557182d2efe89e988e957f40a474a80c91eb9297e1d39271229657943338bbe887b4bc44c185ad157e3484ac9836b1a52030479480a12bda570452f80bf01f6569c55295d115ca006c21e84ef1d3e4ab221ec43d16a25cbc2a54f29a5e22afc6908d292da616b46da8be509da02fc55e8f292421485e57287de95ab158467e939b0a892afe97883a72f064bc469492171306030452f95ed0b26028456a8abf06de1f6c3ef86510dc12b5697883a724e2260c0608a5f0b5a22c48be836f07ea2b541c4860515c934a615292f095ab2b54a2887db0fbe152c2338d290989485e97883a72f06485a302c2390c0a08ca90bc5ad17ca13b405f92171ea14ab680f97c518424b0c7a852a5a3d65d1292cc8b122fa02fc2d694510a96459c92c84ef08ce11a40f35259898a1324716804108ca4f1a928d1b319a548de0d881230a51487ebeb838ca42f2b0405b859d18a62ffc5ef8c3a810b00444ef8084a42b15cc2b88c44a42316742d9920d91b2438c9044f2997ca02dc4138f290ae615c41468dcaa413477c6055205aba6006a901c8d921c64c52111c6590445480615397ae959b0ac40798acc999f1a8c2e385c5054e3aa466751f586da2a7a43bc6e110ed47c627c92fca3cf11d401b847ca2a716a4a1551498ac254a28a1c7650caa1f82884c2a72d114366317862508f9419e4ed9258a04713e42a2806324c521de3cc87d70cc221da800cddd1bb24de46844fd185123152585c28916153d7e3a18e4a951f0a24c6245d5951e175243bc4f90b521e6443b925922121512797c0b7183d2afe3ce8abe9e5b0ed42b084ff0fea26fc3fb4f278ef21f5a792d01f1e6a032c7314f198076485a784c037220d3b9e85386e921551ca63bb87290a892a0e1da875d15052a965528099002126960f889a49dc3) (q (ReplayFast.packedGroup 6 0x16b4252816aa40f0f5490344a589aa4bdc46c90e30b3a477c2ec93fb094a3454800c2a3139912962ca94130d2619f415188d921c616748ef88db1166437410f85712e36527c4aa940d29b2045c08980b126d61864a1390011a224d4c507877f012212942518483180d4fee2ec82a311b2438c2ce91df25ee087c9fd89cd1a654fee2ec88db21de087ca1393709a6734cc8ec8b94a6d706ac7104af781222bda908c6d32421492e0d3924b26d505be2ca93ef30b205ba993c361264d170e36085c2a7f3167456e53e791b2438c8ef8d0ea7b716742b885b098d704641e28c6a864307c43028320a7a31a3c71553c182320d4491c4d8da9f6024cb554a11879e1e841b2977524e10f2e6c6973f194d0c461e583108d4316544e045d98bb230ec6f485730ada17649788a1127821a8426e85512d714f269e48daaa78b4f1459d53c1ac86369a508d2f10bb237a42b9856f0ada4f046d08dab050a28448f480bf1b5232ac05b83571e6a0fcc79f4dcb8d4216546e551c38f42470a9e6cdd123c6340a350cdcb1382373224dcdab1b5a16a48f1849b0d414f269358da0a78b49acab446a19b421a8467c53c19b5662c45dd520d9b52517c67c51c386ca267a2ecc4d50bb2470c62a91e30ae248322ecc5d92386166c9e091d918a54f0610f8b60a76331f49f68b6ea6e315c49b793ed26a54dbebfe8d12a6a75ff45c553438b3a15c4bfe8d33191a2f7c68752e39be64fb45e852e1affa34ca956cdf9198e505c6fd4239847239c233cc6790919176626a85d90b5a13a48505259a686151291fc82718bd4846325871c934f0d5c4d3520585261a2404898c08bb3135497885ad0bb248040b4817d0f3a452a900c5ad223f13b485045d9a23e4bc41d585710b5a4bdc9f7824b0b3616cc46c90dd0bb213b438891c327b64de4bbc8c0aa38715c441345d98ae24bc41d5911f043e4bdc9f7824b0b3616cc46d88b311b2437497486010cfa16542ec91c316c24f6c04893791dd2128c0a692ff080e302ca348ae924861dda8e1d3ef0756092c1e591c30d7e0aac90045d9817e3d442b8859b0b66236c459886511b2437487180c10bb22b0485695252409092e05f85ad26063d4427687110e0a3cd47b1824b2ef24842125c24b1c112bd6047809115e9487e047809115f9481636086c32e36527ca6c80b116c2012408983f78efe0244149868904260fdc25152018cca1c722ecc5710bb237c233cc6790719176662885d91bf144bebfe8c18a23f4bc44e0859525ed101609884049f1301049a9408595220212796c4f91e591db63b685269e530a4c88f4acd8afa44ba3aac36d0ea9289e2d293c88f2f1e5c5134a9f8df22a7a31ac39b15990bb61769640807700ec31a48678f22219a66ac3ad19a93b561d693d08bbf1f8c2ef4ae9879e2ba256bc41515ad333e1e38cce900b18a4402432d865a55b24d4c3b51351383610f82e89aeb11949714a4783e2291a3e7c7cf27cd27661ea89d893130a6cb72434787aa2622127c347049d25be1ca896e9a530efca3845cd85421732667c11d29311f261a887c890ef21dc52c4c6b81e64a020b7c3b102de1fd2612c5710ade36c243bc9770d9a21da603c40d081631a25c6c1190ade604a5adcb6118a644d45844929872624a2552cbf30d0a2fda532cdcd30ae374a513ca27184a0a4c5ad4a27851a0a145d049b98d8a355242cd6cf184d1e9eac98765003507ee24581fa8f2f0a54144828f16d11a762d592e08c431d4c293419b833600fc01d85268b5700c4513407b821601ec29344f183a218320d8c1f10361134e3138544832b062ca88819503c2015c80c80950fb10656019897b03290876a6583ed27de08743cb44a9806e10a21bfd62506fd0fae4ef814d28290a5e3d397d084fb4694a818234844326e4334421f843e08842d6827d128e05a213ed2f1074e088453d829b2ef20f442d6821f29c2454c373823f07ba07fc0b48fef049a5cf4057827d0cca0fac14b84cf27810a5e14b847c87d707c4b3981d12426233a14bc05f242631940e897ca84fb16b42748a65248a407c8448ffb052e21649b1424da9c207c40dc81a9119e59e44ef97c10609087e12692f1044229ec1e8829b03e20e9c2d6889f2ef20da40b495ed014254dc632869d043e4d6c8cc93c4813f0e9c14d81f1013e227c1e884a92e7a4ec431681b92f824f3400d424d8b5a13b49788221049a0f440f883a7102a0e3453d8369074e0a6cbbc83d12c4a09f49e2424d874e0a6cbbc81f107a229ec1b4921f09525cf431681c5037238b49e686db0b520934a2197ba86034fbc2ca862085c71b349ad42db8dee42aa11cc2e31f6908862d6816904424bc4152823905b613c41e980c1074e02841c48233017e49841f583012a6e027caf685932ef2532cb04900b00de06ec26784ad154a043492c96e10efa134a278c22125e20a9411c80bf074e0fd41b480a12bda0a9416d83a72ef2532cb04900b171a01c40378469038a133c552917d0a9614043be854709a7165c60382018402134a16dc6a92f2109364058ed5101908e61108239017e4bc42d68169054a0e9c16280a11c2a0e241fa81d12c1108e697882a5044216b40b485ad09de02fc050900a844316b40b48d2925e20e9c110836930020c02110d2f1074e34a42d6816905b6502411c84f1049a3fbc33292010e3a) (ReplayFast.packedGroup 6 0x383426a85990b5e236487194752a5602bc4b68d0f17864dba604d53d1812314a690c3a70b5a32ccb8c932317ed32ce7bd89a497ef15c470684d50b3216bc46c90e317ee15c426a85990b5e236c87788d921c63026a9e8bff282e31425fbd53d18a52f0e2b8859930620dcca2c4ab7856a0d7cb6e416fa5d21dac9f783a522e62af4339816f0e0e14624c4c3691311065e1eb83ad056a0e340f995d306ba58e40cb9019003a01848d7494d8db252ba31bc5ad2d022f9488f461f83ee481a2dbc2b506be062c17996d5274d12dec188bd48497062c6324195a332042a01dd2f107ee32cc97b80e5032a00ec12585710b3213542d788db117a0ea425b961124d64ba470b87352f0632c491f44b78ae2166426a85af11b643bc4328ab728b20dec1b987eb17ee3ca4715424ba5ee00ec1fb80e50752065426a85710b3216bc46d90ef096e4fbcbc1824a896f16642b884b72ffa0a8c9388d32807718dc01d857107ee4bdc0728195129a16dc5e185710b3213542d788db10ca5164bfe837b06e63ca45ca45b786d20ad457496dd03d60f3c2b8859909aa16bc46d886511b2230c871953d28b2046c1b9861f1e522f6c2db8b6e956b0a7c3be8ab48c3f046c1e785990c3e38142dbc29f0b6e2ad24a6c59909aa1ae455b90b68c6f00ec2b883f725ee039426a8195075218dc9f790a10e222af44a683692c6118de26a85710b3216bc46d90ef096e5ff41518abd1a6500ee1fb92f701ca065431b8c090ae213542cc85af11b2438c70b8d21007604a4a9e8dcb053e44ba70bc5710b3213542d788db10ca2e14670920528b100ee2b884d50b3216bc46e88351a420d5c70b83630ae2166426a85af11ba20d446d886511b2438ca9e945902365e2c1bd8373027a03c479480670a4e2dbc01d829f2881385e1b1861f02365e2c14f81a7027a03c403385270076077a690c5710b3213542d788db10ca2fd471482930d1202441cc90d528b1302697b83f701ca0ea412f8bdf8252237e08d8fc48d1b046c09e46378ae2166426a85af11b643bc95642ed8efa27620cac3f725ee03942cc85710b62236c46f90ef10420bb4800868d06d63484b088bdf09aa15c45e192e1225e0a94342828d0fca1c0439a863703292f7e1b583f707520f3c15a95d12ba605fc00e85dd00c248d476a81268d1b15c434682a52686385c4c2468d879e1a342b885990b622364871953d28ea02bc523861f18122f7c63e500181ca2a5c70bc3b928b10bb617685ad26450bb61fb92f701ca15c41768d6102520a946e5c5990b62237441a88d921c6046cbfe9475191a0d5c09e80c91f510bb62b882ed2ffa34c2176c5990b62236487182ed28ea02bc4b64db181e25e2a659ccb325ed33b61fb8cec9ac30a944e64d018752097a676c34701c932ce1fb80e50ae20d1a24bc4970a192f0ebfe8d2e896f15c425b494d824244ba30fc12118ed17666b0878319d912de09093b0868f0f34a2c42ed98f6385c090c3c928b103fe3d083d5075e0d841a382b52b264c9c91b927f0036048430f96cb01fe004417a81f705d912961df894c87ef16b41fb816a880b0e542ba859d077e16c40a584052461126e1c9924087ef12dc24d8983043e12942ec83f71b9a2f242ce8f211db6374a25bc5d907ee129424d8da70b362f9490698291db636aa24dc3f7094a087c9b592f7096e16745f2849b0b6a236487191df26a6341c790900089370fdc252936b25ee2f942ec821f096e167417f93cd17863c8424d4bc38b6a236c8778bc90d421eb45e3857313b232ca25bc59d1b9a37246e58bc30b5215cc4a183a11f225ff446d8db11a0243bc27c858f271e12dc2b593492aa14dae1fb85d91b52525ca138cf8a41b087c5dd50018d423412659d857228e2dda25bcdcb282e32ca252d2f707521764bc19001094a17648a984b692070a8c90644a58b5a17641e8890309494d4e8ef8b88894b4bdc2ec915305460fdc252859d0b6a483646c90e323be273468344a58bb24bdc10f83f7241a15bc9a992e927de1a4c34f9001094a36cca4b8cfa894b28a40cd84a4a6a715cc6e79497284e3412906c3f72002483292ec58d28e622ba446c4f3111946de27f9490920746dc4e4464d85421b4cb7844a585460f44055936b0da619340f1827904ee014c92e81f7021a149a1fbc5ad02d616742b884d50b66237c41083f70b52176425289030d120a4cb6486fe9207087c1fb91e31205345e3508168920716742b884d50b66236487191df171512962d4942b0ae2167426a84a50b6517064c1816a894b478c9f343f7894a2f9425285ad07ee05ac2ec821f0ae2167448185b287ef0fdc25285d90b5a05ac2b8859d0b662364871949f01624374b8d8113022e53648ef88df104220b446d88b310ca1ef429593fb01224d4c344829309461c041098d170b8205c4017881aa7f7087c2b8859d0b66236487191df27b7509c5c55353a84e4f9a1fbd3db0b5a05ac252821f0bb20fdc481c4d511b2438c2ce91df1bea345446f8821105a2f5c04886890526036c37f80af0d7e240a55bcaa523b21a2471543f791b2437410f85d9281a5364a13861911b2438ca4f80b12e36044c08b859d23be236c9f386c109aa22cc4328d1107ee2e2a55ac1a7285a0cec0888ab71569129625292f70bb216b40b583a92f05129625293daa0034bdc80085d8894b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d524b3ca8b15e202ac34f896702f52a161c58eca8daf152c67e89ff0fed0c86148832086670f648ce855f2842202c36b833294cb13e492e486d876a22bc34d886c92cf176c986417789ea259a0bac17502ee222249dc6851ded143e27a850e8f8f5e5c3c1893b103e1f1a190c7490a6d090615481f107a20e9c19090570481288ea0c98510ea205ec32493e306de0aacbb1863105a122362d1888d2a0d28662c1852292f70e8c88547d9831644643ec986912f52836273978e940b078c4d9d645258923f647e843e935305ec3fb498b8da23f52485c9b314311fce1d38cb28d4f07c415483a71fde1a9c4d487f32c623c64bdd8241121525b6bea979892836144a0c86010756161c1e8829b03e229ecbf8872b290a2054b4e47f9876a1ab42fd87f892070ed43568ea891fb472c3c6486b902a287a3cdc1f107aa262a3c6c62b230609e23bdc39d1e3518de3a2835512dd188639a8ea08ba70ecc4d245cb8f320ffa2b6c1111591092e1d6824a8a67046c6999392843b28349c9407b80f60fdc97b8bdf01c905be67685532ff9052e2e2878c80f74bc403d835d25ee10141d791730296096c2998ab702de08742e9425b86ba1e6c938877b04b619dc26a4533829600ec20292f700f60d74310856d0a66236487194db07920ebc5468c45188226345af4533832e336c39a85328adb5dcc2da8573257914ce46c88db21c643bca6d8373079248543f48c44829701ec97b83af04bd01ee978840525ee052c03d8be524011256b53971f024d01ee2ca83b711fa01ea0a5d2f700760fdc0a584951b4615b41fb803b25ee052c6d184952ee62364871803b2e5a350a24ac00b120612541d481212f0630ea24ad77311b643bc46c90e307525164090947506e602bc24a853313623112299c7eb119628144b68bfc892b373c6e48c4330ae25b45e2414b880a00ec1fb8495029614cc2b6c5731f9a26ac65b4533aee6236487185330f36531c2b645338b9614cc465972d1921052e6de8d47195e15cc1cb83bf0b3a0d4c0a54495a5ee101401d86371446240cbb988db21de23648719475015e125460447fd8ffa2c5407b8b328ffb03cc07a8cac8f1b1b4428c45cbae5a352a2b6d72d02423072299d72d1a91125615186d50f19101601d856d092a37342998d4d080a341c1a685ca880b00ec2b6849507ee36fc29987fd1a9a0efc4d5840528b232e459e8ab710d51ff66e68d4d0b3216b46e9894111b62394877882514ca2a145e48c4705322c842768295203d14ce1fb803b092a36fc2998d07023a1ff468383f71b7e4e242a9886b19da49ac6e847fd807612542998dd30ae64e222bac3c927e114ce1fb803b092a15b42ba8dbf02360f3c2cc8dcd0ffa154c26e85b511b2438c461953d0a660d8c55a8c468ffb36fc1d583cf0242311c1b191548aeb0fdc01d84951b7e15b46e985732ee6236c8778a6517920e9c2b9977311b6046c0908217188e02bc14d913312da2cf224ac49500764d646a144958ffa15b424a803b166a15d259dc93d109a294a59aca5309ba51522bac34711f230949358dc8892b385c01d8637068e15d49e284948ffb00ec3fe89038ae636aa3fec34707ee039459d856d068e2cec01d83f7166a36f46dc84051a8e0e8cc578a570d8a1ff4ba98c3c8adb00ec2b692f7120615cc6e9886b289237441fb8dbf0aa6046c6768cb51a0d33b61e28787239d32d61db8dbf156e32e44d5825f1a9915b667689030ade154c2b692f700760fdc65a91a7289232b48ee811b14a60f348e790e30f16224c67d92db1a02351265ad2f719da240c1fb803b01ca36cc6da8d05196a2adc6814cb591f226ac65a4db59b6a340eb2388f91a0536d61db825e9b6723e46d94d0591f23522676c9030ae636d42a992f707ee00ec6de811b14a60f3487191cf11261e0c3c58dcf1a0a523465b92db1a9600ec65b83f71b7a0ea452988491106333c12f8d0492070fdc01d8ced1b7e5dcc46c90e312065cb46a64903a5ee33b401d83f71b7e5dcc2cc8de91206311a70bc3f701c933b667692f69b97372c41c4b898cfa43ea59cc08d1711286e935800a941b03cc1ab96d689330d8450d449591f22ce21efc35307220f7a248c491028a126424a8a0c9b97230c88744919072124441e4d3381e65b5a573c3a721e901ee9f7869f15165a041d483d30a321b4481c8e2102f6490c0fe800500f524363cd836128711e3695a890d15cd124645f84908ec31d84a6983610d3e1a4c0bf878c97ef0e141fa4ba38ece1f824c4c35f2cbd23f654588fd0d3e1fda310c3f7001516be1af93ca8ae30a4c5d144d5a94a1b7c31685dc81370014001809b0c4112de1ae930e807716b40b585710c6e13542cc85af11b2438c01d83f70b5a12dc88f83ab02d24ba4a9e9475015e262436a94c7054658c419482789313097c904463787ee0ba225bc63713120fdc005857109aa16642d788db21de2194a2c837b06e64b8c79484b6931316b431b83f7001600ec0b483a913121b5415196310ae213542cc85af11b643bc46c90e328ea02bc486937093130fdc005857109aa16642d788d921c654f462991d916c118de4c485ad0c6e05a25e1cfef02d1262601d9719178626245fb4d218e6a065a5fbc03b1a4238342b884d50b3216bc46c90e32a7a5164a3a8373158260c46294bc397ee00ec97b8d210ae2) (ReplayFast.packedGroup 6 0x840c446978b5a05ac1618b5905d117360f88db70d2e1732633c453211531867498e470a5a39f262fc561277d298613c82750c462982112c4e3242205e4630822498bb3eec2969080983341440988f8c98273ef4b27904a981f57047e54c0d86be5d9a5b7d0750a5a3eda5b1c1ab0ca6079a4e2c9c50a8d2d661d28f6c961f0d646d74b0583ee4982558c5c90b8a1eea259cf6b1c8d0ba617492f1096600724f5c2c502d112ce1d283c9023604842a991cf0efa27ac1e782b506ba12cc504c5dd157a06dc17949eb8a562f7a4e5cfa907e63ed20f4c66703d112ce07883c90b3214ac090811b0aa648e48e783450efa4cdcb9391ae8077123c01d42e989660ba2495d4e917ad209e6d98b4489674bc400e84b3003a272c1fb97b7043e1674ae2884721c620ec46c88270ae6506c6a28d8502065bfa413c59d2b8a211c87783f72f6e087c2d6882709b224ac27c96ff256636145588baa939700741fb97b7042d12ce25985ad139605a210bc2171bd1272e05f83f70b5a272c08196ff1d3e13bc05b8f50896716b40b48a29096637a42b78dd72c863772259c3f70b5a05a42d489eb09f238ecaa88103096645c24f5c3f70b5228ec4e5c9cb0ae60f245578ac1289d272e1e4859d016e058487188d922f2376a4e0d339003524ae08181688927124ca304915a2ce496226ac3612f45096eac9879912ee296436687a70036096632a87d6842f15cc2b78dda832f5edc03d401d97fe065c978836b00f6628c12d801d042e09642b9859d0b625ff446c84d521c6303c5298c1884b331f4586892b18ce236448a4217803a01ec1ee82590bbe15cc08d83472606085a00ec01d0b5a05a403d82590ae627041b5850f8f4250e212dc19725e227ac00ec07b3146096c00e8c530ae616742d897fd09aa306428783471c19135646d88d906d60e941e782b509324db4587401d80f6628c12c85730b3a0e942d897fd11b622f400e8e0d2a4e0d1c62f85b7183100762ce85730b62236487184d5079a46fcb8d877d022200746098f2116b109662ce98a306d631f449588d922f2096462e96d318cd24ae87189731c2e305a287c5730b3a5ff42d8850f16b2304c49588da84b7272c2b98983074a0f742ef977311b2438c12d859d2411272e03d89833146319c1d2825911b2438c4b98c1704b7096c574450f961a28245824197a5e201ec2d68169032e31441d2850f1286236487189cb05523834354954f2d1623e498194749397143c4a188db21de23642ce8b63079e0ad41ae936d139615cc5b783a12ebe3e4439a922b18bd2d8e287857313835ff4605450faf6e314a102c3a506d25ad20cbc07b25ee27040cb8c7318f2167426e8f210ae616cc5b588d911b63834a9395ed21c622f41a38c5b01e254ac63d91111a4230520cbc2051c1a549caf685991c3a03c42d888d911b6237487190dd118622f487788352a565e5c2878e1d02365164bc5837316c61cd43e081972976317a5b1d1110fd23172287cc170a1e3032102c59d040a1354a4b8dcf079e0ad41ae936d11b2250c2da84dd18e913565b78c771e4231f2102c3a50b5a2d8caa88103010e1354102816f1b9e0d7457498a5261e07ac39a81811c563a862b98c529c5716742d8945911b60dcc43290ef0fd231d45b68293041d05be08d816e89ab2d8c08184d52dfe373c74f945512e52d8e2ce85ad1c3a5ff42d88dcf11b2438c26a820529b60dcc6298f9118b216744c68f9116c5135626a938e9c3b15cc2b78c5c9b9f305c5ac898d1825270662885ad02d247a42ce89c122f216d426e8c589383270446c90e312e6373c2b78c5f181a0d7470bca8515d1373e4e0836911b2373c1e68c549bbf1ebc0d785dc9b9f513c9be83cf056a4db498149c18b220e944e0977f01ca47343b5811b0d323f1409484d50a31372e2e897368e631cc41604b77811e02345bb4dc989ba33026dfd819047136f60f08e1d2d2136e626c8c9c8caf195cacf4db59b9659d217bc36905ed31862718c6089ab135433b8ae89b6737c46eb964d1be533a62ec8ce89b1b111c3ef4d4b8f0e3452466cb4726f62c7a45dd0090fad064e0c9860c89ef56c411591e4890b233445d84f7090a4c423e1d0bf20a21f0c85a4d499bae5f7c5e54d4783e649826a2cbd528ae2d22440c7952eb10966a0d93dd122a30dc62e951f1619090e08c825902b6091c12188809a670efc75f4a51ab8e4db23d2c7ab0f4a05e452842d386ae0b4a683c83b2e8534161df85812fbd294626391b1083a2942681d7611d0533ee020842499db5604b984cb980c6049a65bd2a925421de265ac57d12f932ce314801a995f04ac3ba4cad800604123b4c6ad0ed22b3a648c01f0c6209e2623c3cd0f0622e24a4c939108e2522622c78d232531060f68c3d873e3632612d6870a31259e545814b12cd2c861e690e321ba527cb8d80af0222511cb008b20983b13e4c3c4c0989f24b02578c11b02592aa608c8351305d1b6636c8aa90d321aac3ab85e10a3102ae24380aa8db354c45548af10ed21b6428c480fa552203a438c871248d2ff60af90e311265fd25f2c5a11bbd07e61ec977d17ca1a541c18bfd0bc207e400d4bfd8ea247125f2c5cf0db247ba5e2c38d04d20d0a59ac353222a0f7a105c35904152c861ea924a83370edc2ca93f30335007e54594c72856157c00f4ab5a5fe)) (q (ReplayFast.packedGroup 6 0x38340d7821705a60c5c00e810f0b5a101408d816b2bda02846688f1505523c64b0492c91e19085e1698217189200742ab8c52842f085c169c07b1a8a06be34b8317189e16441e683170d1a38340d78ea109ba3824983898d16c106be2d68169035e13742c8831700f6043c1db8a7701824bc49358c51292e16d460588d9079e0d8c9b68a851d7a0af4bce8a6e835f01ec3468591062e183426e859d0b5a16cc46c88db10f205a4706801d0b3a16b40cd816b16c2312407b8add0732302c1b181af079e4db462882af0e920b4a346c4dd00261642306c56f1891164618b8519821e315218bc0b730390ba63628af0859f0ecc4ef912a846f1a0cb3c41f9822228520b7c11b011504861ec87ad178a4e3a087d2f1024207e40f8829b07a61a5c087823725ed043e087816f1b9207e410f800b0b6a236c87788d921c601ec09081f1053633142b982cf2a6e19f46fe87ea859f0a6c1d391332a5626c458841f98d2e05bc08792f703f2372403d83170b6a23648718973190107e697b83a902de0b3c0fc85730d2e04844c697fd13622dc2167c16f25ee0ea408781f90ae61a5c09097fd1362321a0fcc6970242043c66f84dd0b6a236487189731362322a0b7c2c300f60b3c97b812103f2043c0b78dcf0b6a0c5c46c90e312e634420b7c07b059e4bdc35080e50236532c087835702de0ba40948d0f17160a4c4e542e9858601ec167831725ed0b3e1679719059e38344fb812100f607c414d85190ae60e74bb988db21de1fac33e953705d114661678e0d13ee1664090807b07a62d24af680a101e26084a8282b31a250b3e09092f707525e0c97b83a90a32137430682cf0ae61374090859d131a16cc46c90e30b21183628c92f7075213742da88d921c625cc68989b1024116464b989b1172115d614f89cc8a33043c48d8930846f08dc3b64317a7de1a6497486010242219c1d486d90a321ddc921825d2ef10ace0f883a724a24542090c121003a0acc08785ad00f61a5c51d81690b5203946e485b50aea2362090c31709ba0acc03d8a3b0b5216b40b480e529960b0c0cd831702420eac8e686ab0d3219f42da88d921c654ac5b08293181647ccbe64317856601eca6582c30b5a05a40cd8a3b0b5203940878c4f0243046c159807b0b225dfc1d591cd021e04841e4855329b6473c424877d106a25149549285062e23140338fe30d1a0b2c09c42e992ea2d1a159c78f003a0ba408782b30c1a337a3c7c78f2e321e3c10f800b021e235c465891b155e314246bc21f001627dc03d88d709ba16d446c88dd21c620d44fb931518f22c341ab8db12bd9235e5aa8c751c4e0f24af6835701e20a1a3c7c78f1306002c4a1857315f215cc2cc88d7155e2d8257cc10f2ee623648719315189d250e49884dd0b6a2364871931518a524c60878df2923725d46f84891926222444a1460d89ba480c2da42cf98c6505a087c3d325ee0ea44e48197021e4bdc3f980bf15ce0d14154807b2bda1aa470a80a101e2074c38f8af91eba23747798835018604fa087d2f707521a5c30686d522a60a8cb1880e5021e01ec66285732ee623648718b39015e51d2087d2f707521834b18834522a6039436a891b0ae60e74bb988db11ba43bc41a87e90fd619f408781d31fc60b3cbc5491b8c1a531c3be859d1d96340497b460da5ee1a5c3c7801d1236502435f860d16f1246e0728b9919891e3e97b83d30f1e478ca0485a90d7e202c3be8f1b1236167479f8bd918293cfe2ce860d17b22e4278dd30730391e3e05f80e50f1e31444658c529e33314c46587a28f1f1e3c6fb8b998ae604823c7c357119602dc79f83f30f1e2f5257cc4cf0b691836142860c929b2364871952b1a1d06be004865106de0f3c3cf81af067a5fbc4628055057616ac8fc864f024d21c657c8b98891319842718a4d082a3b8c23a8059012e4794244974a8c1b4c5405b83c910e1057606d936702b90c0602a8126846f253418041f3aa563442052c235046e18340f9803d0972029259cc279038e071438b871d0976582257bcb3915ed3b2e5ec8d129d7f0a748a04d6b92e63232677d435070e2c841c0879914b21b5c67e875d0fe90cf619e833f070606bc34a4c258836556a2ecc5d91ad61e1c67747f187ae2a2c4068c250a32157c34f87f082f305e4aeb4c97992e23e464c4dd39372356a674c7fb19d1176629585d886030ecc1804859ad8621622b1c5670ac52a8626b8aa0921762ec4854daf8af659b2511d3b31445351e1df8ebe98070eacb184be58b3a2f920a5c5cf02951a9ebdb86a696431e4c8db4b1d803a300a174c2c305d11cc60768730813302646a346818b461a024b4c9690fed2b5613793b484e309c49e34ab39566042255fc325157d09361d9824c8bab157c56a45638ac61752551c5791ebd201e55188068c9f0eac004977d239a1a64327921695ef2bdc58e490585422c823b9c6010ee521d60d98dae8d931a1c6e9466d8cda1b2443a89049d7f0f341e48c2699234ad41c28c909d3f138c4744e9397321a145d24e2b8c5e4ae232bc5c50cad235e26e88d69c3b00f4aeb4e178a4e3244b8f9212954b2a945e44de9812e055a648c6d519225eca388c71127dd373e26e8df0847b0bbc11e4db7a87a1c5259cc08f167136ceb8f85269b5f47048df944f048a48c26a2c5ad07f134864b98d1298ef) (q (ReplayFast.packedGroup 6 0x247114875801231c2433c00917d920760048d988fd300246bf47a9801236523c7c00919451dc60048c308edb00245d8474b873e1dc239fc3670fbd095e1a68119077e0a2405b82568adb0f342d182c91272211ca6c815f0efa15b234bc5a3077e0d3408c89fd23be0dd4b7b468d86da5442306c0532af106c614c81b10c1a5be42da83b3074e059a340cb3109a22cb2306c29903620f540f896f90c1a09448d983a729c228f415e8d1b02cd183635197ec8363291c03c868107661a343068ea903611a3634086970d1a0d9c523921300b6014c36cc14d1b7d1a5e1ea83b303e246cc14c96f9148e1784909818f1d5217e4a80468d948e4cd40d383d513120a6434089cd0d1a002c34b89ab148e02bcbe78d6d1ad23534bd6884528e91a5e64b97cf19ca629c671468d8d020ecc0f8818d148e01e414c96f91c16497c9928053226e4b3411a868d03a636fa346c05f214a2afc2a54681a0ae291a306c6a3036116d60f897e7225516ce3d495fa87771054b7f80e322fa595c1dd449181ea15ec27a85a1092116c6b9192348b5b22e411687c1050d167642685a32d75166e2fc92cc8aeb15d42c845998b0e26b22c8c3d926b915d68a294228ae70e0498e4571ac925c6a2b7c43f272a189c3ef4317862e15c46b245578012328c6ca8cf512da366228ccd030a32426422c906e8a331174b2c44dd9cb640140688ec489b3032c791448580122e7a202d375019a035471e440387662a444ef823287ef0a24af742d380120b4a05ac00901690d1e2bc97de865f0a64bb54317852a0a3c5f7430b81221a2410942d987822572169d39f0169087e00496c6842f002468641af85120ef4ab1953c832f1b146f9410fa6c25c5a080c399222501ee0048dee80774644922401d9372307a009c2812265002697b803b003a043c2028009128e1b9c0098697047e040403d857316f227941d08681099e36e444888e88203004c34b810f198d00ee34b8013007632ec2ce801d021e1014004894700261a5c8bc88e5104a26845bc403b803a043c2028009128e1b9c0098697047e167401d83cd00f615cc65d8c9316f2279415183a10d02470452b8f91099e36e435f867d065e330a03dc00900261a5c9788197198900ee2ce801d021e10144a380130d2e32646668b850752065c151856f19ca5ff41d08f91191a49c467140098b5a58a4004807b0ae6004c34b803a80f700242b980130d2e043c64c8ce10b3a13744c685b3170a23648718d611ad500ee1a38e0d198226345bc40098b5a58a400480130d2e00ec66292f124d61a5c0098dc9020216d201dc0130d2e043c64c8ce119ca13742da88d921c60b4c6b540098b5a58a40098697007633142cd8697002632ec8bc807b0d2e004c087840511b2438c649800900261a5c00e83cd12e632ec640856f10e901ee2cd80130d2e01ec97881019986236486e8697002600749bc9427190101ee009869722f216d426e8cca8077004c34b810f193233846728ccd09ba2e341698c8c80274d6401d839d020201ec2ab92f1003a004c1518197021e10144a383a907a20c5c0d789c90dce043c202801d047e2f4c54c8d110d020c2c26c8927042d06be1d489c91bb100ee97880130752040418b8197003a0f442cd8ecb1a261e144e48df68027004c1ce85570ae604042cd85b114ae236c87787e90e961cfc0d7859b0b62236486e90e300760f34a4f971b281a53640ba80b1022618643358484835f040434680128307438c5294013835e4bc40808013062e343c0c1926b1be5060ea4b8df0802706bc97884dd0b6a236487182d9002649ac690401385b213742da88d921ba4bc408086970026087c0c1819b13d1060e10f84dd0b6a236486e90e3003a527cb8d8973281a53646888b8b141e02cc05881130d861b043bf829303060a7c7e7401389ba040400980e4862f0074978942702010b6618b92f0835f4bc4080801d07ee383416c8dd727f206ba16cc101079a4bc41d4801d09ba16d446c88db21c6437443c949f2e3625cca0694d9016602c408986c30d82100c1cc81752f060e6400e94271a12344407b83570efe1d240c182d888074f6c00e43f7803a2a6c1a380130ade1374a138d18835f509c6874101803a0fdc08092f107a20ea44e4810f12ea37e2080c3f70ae6043c9788101035e38342ce8575021e5ff45ca41af873a15cc2cc977311b643bc3f5867d035e3c844a641af803a043c20284030a31040697883f7073a155c2b9810f080a00742d685910bbe383430681af0b3a16cc46d90ef282e1fa439a96eb09de15d408784052dd6164c5fa8bb906ca43cc036923702022662306c10f1c0a26345ed4591821e16646b085190aeb3c846fa4519821e2f5a1fbc10f07ee14640cb8dfa8a33043c1fb8405317635b21fbd2f1035e0c5c2da810f11b2438c4b98d14862f15d400e42d3803a0edc4d841b183e20f548d98251053a0f540d88ebe842f37dc6c185731d3d06be0878afe80f715cc2cd881c803b4bdc1698217035e1b9c18b851900f603941fb8591003a12246298b61136a30ac26c8680803b0074629897518a101ee30683cd00f61b642448a17186e136400946d9868e23e42b98c788c1b00740878c7d023626ac2b988cb2462309c63d83b9146914660d782d3062e16b4706860d0a32591c0b58eb3182e1a362b983468c1b) (ReplayFast.packedGroup 6 0x1a5c4dc4267a6120c9c42a81c504cd21562d48061122a03ac0924269a3062faa133c269064e01840df83d906d2496c09280151e4a099c7e5816684d34c242f285a9064e0f4c47183ef2842202c134962d071917960b591b513c508360c3820d10aa23ec2f247cba1ee181c05c8513090e10921a0c34112311c5e35d87168f231b9c05a44b7874a12da3a6c581072a0f9472588950e6a20ecc36985e892f15fc45e80f509ea125c44546a180be4bb22cacdd919861d346fb434b8b2a0a144b989b1069625122caca9b11b20d2c58e45738ae609d2259d3350965020e041838c8653487c4a1894c86230edca4098bb116236ca080d14d0c69007e05a816b11d2007cbdb8595043e0ca408088d71786168c188926b15ba27da188c5a317b21df48ef884710765edc188894d06722c8c57e410194de2a6c53b9525108e20ec4328339150a5a049f789730cfa0402194c01f0b2a087c2d197b7042e477c423883b06522364557898d06220ce44a28fef12351656601836918060dbc00f85a30ff61a840b48a3b0b2a2632350c2170653282c46b401f8d4205a400f8a35043e1f2c4ba401f82d24fbc34f92e918060a8c1e886a72f6e0eac3c891530daa531c648801f1c2e1c9c194862525220bac13b871d0eee07dc274860d02191a861d582ab043e31f435088cb2fb22b6451a887518e225d40b4815b05625a044238acb10cd31f608c8aff1a2e28d2350c6a1042d31e605b88da8d430aac05f807b11b602dc10f81692d021a84072812931423c1c58e8285136131361b78c4d02d131c605b887498df25d4a4b898c91130f1444481eb2b9d31b6852921297df0e2cb76478d8f1a4b525f5d2f917d62fbc73e4c679c52383c69649c38b92270a631d64914a5315e81586eb205931361d48a8c928702440468942912307fc4484b2b83fe487c0468b2a98631984273862b0c52309e912917a982f19bca1e86e49527305c5494c198c3a4a6a592c7d703b21f6a438d21f10e202345924c1793460104bfc4b4f998203cc5a74c1586d20bca5e2cbc51dce1bac37790c2937f30647e248239f72410c0998e7c8feb0a54411472b8fea1fdc39589be952341a4b1693a48f531ea440e878514ad26b607a89ac94f31db41428770846b062c11a94d72e522a42355c6ab14f10b5607b82d498230d7c9e74c01825233cc2594bed8d5e2fb25f7c4511d192fb620b924c97d711746334bcf979e369a5f4d46f14252f8e7fa8ffd0a5a3e6a5edc60714e12f3e6d686c518752f1686390c50dea42b200ec01d1ba6309a294c3650f4214a498c4bc186ae0a1a5d8d65708f507d62d3838903e207d470c935c969f330407b8b4e8b6f0eb42db4b9f86b21e0c5ccc3c12a852e5627c8501021514a69a2852897272a24c28875709f216942c394130ad612b450e87af20d210dc2754753872e39ec694875311292e3e61982891a792e368199655205d2e161b687de96fb1b1468a45d999d217646b1488f975636144478c9c96e31e0c7e449018a7a24042b54b6d9e662de25aad3e32892042a5a9c4e115852d361df90e896873004a9542e997a22d0c10f93e317c60ba4b238f3317250ba610f93e317c60ba45b64b4397a20f7404582952b72060c449489d86b22272583c7310ad52a962d183cd2b0a057a127c119049d27761a980f7316924261d09594920f135c868464f855602d414f8b0718a60a7c051864f18aa2d0c14f8c3b01222a9426b80bf054a0a041f9816501522c24a7d8839107e438c416971b01be019c09995fe8f8f506434c98510c020eac34a8ae505a1193e14f82ab16862a94140864f02ca2c22327c0a318aa0234a0c867d30a21cd405183cd0b46193c6288b4d1856136c3e38dbb126a2774483890921c6437441d971b0ffe53a4088877d159231225a6c4e10b0e16f42d288f91895193ea0c869930a218041b793e30ebe2ffc624973f107220fc871882d2e364164615864f257605fc8a54b43854a0a7c5b04b07853e0a945a18b6095eb2bd45834b43954a0a7c0b28b42960f02345834b43aa3a2c2259ec5c52dcd2ce68f48cc0954b0a7c1558c4e93d33e3c7e3813120a512ce2598fae91232c0c0468b3c8d932a9444886890d9122469e88dcc8f9753cc2cacbd90efa2c8c56e82b102320f141a491df1092220c187819d108e16541d480b505a61fdc3fa869f05561f2c505807a8f970f1415889e9112225143ab83990622205c46c81eb07a21f2a59bc19b03c52c8e05a82d102f91d4e2a893aa85ab0d24158874d05a901fe3a9807f05b92c6e10b834911ad2a7e2fe86030e3d1bce54f8d230de61bec8604b1188e200dc2134b0d8b42046c842400980122d32083c009020d28e60048a3889bf002426f4aff8012380256cc00915b12be60048dc495e300246374abf80123692557c0091b852a6e0048c10950b00245914a7780123212537c00919fd295e0048cf4947b00246754a3b8012349a51ac0091a55285e0048d5c93ef002462b49e9801237fa4dcc0091a7526c60048b7c935b00246644999801232524c6c00919b125d60048cdc92e700245c7496d80122faa4aec009179d25360048bc0928b00245f4494380122cda498c0091635246e0048b5291d300246f648e580122d0a46ec0091aa5236e0048c4c91b3002463648d7801232fa465c0091bd523160048d969123)))) (q (q (ReplayFast.packedGroup 6 0x169427c8ac90f5e2a52294c68909ae62fa199c0b7079254f40ad800b02321bea0d9c395299220ec44a83c113c22564547857f1cbe33c4aa0819b8f1e33045fd8b75276606c20a3c3c107ba1c441c8835307c6224c871810f29b62452080cb2d27c6288408481b31a6e327c6b8985101460e6c2bf87351b1e051c08083cd107233c4bfb90e3263214a414d819a83672cb40d983331a6a5cfc41e88bf1072438c2bd810f28326144051867d0e6a04046588cf126320a042948d9d1872533c6bc4529aa4a5c6c2948c2e86674f8c0878cc1191e326c5fd80a31952168c55041b3a7c606cc76d8c8e83672cb42bd85872e7e20e441e90e3117e066c9de8a83076a1664a47894106661cd46a081011962527cb8d8cf11a7202bc088879f03661b5c898475f99365cfc6b84711a7c63272386c165144119565d788f917690ba61ee8d8701161c341a68cf105d209a41e694db108e0e5c8d590e3112656e4426893d275243bc946898f0caa360c388873796ea3ccc5ae471185021f8c1ee87370e2233048818b8e8e6f06c4614471189ca3842174c70d069a33c41e694db109a24f49d490e31126046c09689a10d7e360c388964305d22dd4b7c8bfa85d30ba49f18c368e231c441d98737194e366c8818663054e5724608818b186e1c741fb91b9029a279a39bc10f29961e42388cbb3176a043c5db470d879a536c87188931cf6213449e93a9146e4dfc1f3839319e20a543868bb3176a2edc3b08b748e1b0f9c73d83dd0b46299c14a97cf186e30d40878b8e8e0f059459645ed81ea5a5cb3a4499908e438c24c88931cbe33c212acd9d04ce35e208bc39707820f8c44990dd281a168c87195391a522254877883b21fe527487c94c30bda1cdc0128255022e044c03b87810cd631a232ac5a1077e15f440094d9131e387c30c866b0f124152324c421084e3874a7646318ac2601a188c5a513e507f690f8b14821f1f8c324801f1446043a0cdc0a9110a3ac20bed21f166602345de410f82ce07f43f18649003e4ecc9f198bb27de4ba40cd817d2892059434987510faa262c087864d03560c44150895e8623139c3888a04821f0edc08741fd8fc6192400f93b327c607f418893ef25d205f4388870d0fbe18c4bb1431182ce1f8c3248a23003d07f63f18649003e0c4432a8a230cc645ac15087150fc21d7c0b386930fc6192400f93b327c60edc9748fe50ea2043e1ed87070a4e26540fe810e8e0f5a9c55a465586221a9432a87148c931c1c34f869302fe24c40be86490e7d24c64988a2302cd24c60b582ab2631246e48d87f68e0f1c1c48dc5872cdd1c1ea0993ef02cd195632486550622252caf48751070a2702188c3112cde1f8c188801f0e0e4c640b54009801226b4498491999da556a188c91b0e0e1a7c48c93b3062255243a88c2314464f8c59b816686230c441db83ab02cd0c464a1891b0d4a4ecc9f18dc71446059c18892a72ff5250e48d86a52a921d7c3a88c3102f5246e9f7986692331924381817d30cd22165958afa8f23369c6c0826784ce0efc4c38d8485d31b9c07f836122060b6417442678f22099c37383bf13c22cb4357879104ce22149f186e707ba32a44d5891591f6022a442d643077e278459683b704ce0a543738abb19e224541a98a3927c62fec44297cf16d924561df83dd07ce224c87194db011605ac47dc4eb3109099e37380b51b0623ec1ee83bf13c22cb414a835907ce224c87194db0116437426b898709d6361c6c28a4f1512168ca4f971b27ae50341db8a6d1af602cc05881130f021dfc360826691f70efc4f08b2d130e23641ec88e392c6361246ccd83016a0d6461588c187ba222e53385410b42022a442c5a309ae0a541df83930d12280416c90eb126a225405786bf10ca4d940f58f2890cf2d749d98c3690ab2304615470b932e262c2d3942b23b633c42c4817d13c618244338257186d1826a15879914b2096c30487090d9a1c2c42a925b0fae27b48fc812503c6018ca1d818f258d18263cc8a590a96152438486cd0e16460c96a84ff0fae006c30481e290cf169ca1591db19e20d3407283971a660a2461546af8b12278c27585050d2e476c678834d185650dc2ba80e50d5e3e1c43346af869a1abc433d117225234ca282c58913c6476c2d393e325d251249f7875109d612b425d856b0a4e039c4588505024a33ba40ecd851b0234145d54529822204642948cf08f530eac12f46fba3c633c22a0d1e30a811a5e8ed854184ae33c225fc59f173d0fbe15a83af276e5542174d1db05d22ee2134c3dd01160efc1cb972d21c6224c8864267980e41b20aac6712dc1018613481c7038a099c23e93090a824bec0e381c504ce11f4984832700c2049440a85410d2e06e40df91811c5a4b0c0aa96a702a65b8425a9678862b1bec8614269838e0714133847d261214ec2a0847f04d212fc193806122fa05a42c9815707de05aa134c1c7038a099c23e832700c21a5c0df9181064e01848bf8125102a05ac1f7957b071a07c4b538e2c84cf07140e3826904cd0c3e21298370845099e8c1832700c2099c984819d02220c3c3be83150ae233da18ac345062a2214426971b1b0d1a5e0e282672612071c1938061033a5c3c319863117d60c3e0888345024a03ac2a285970b4a207452b8ad923be21244418315061e1ea4158878f06d6) (q (ReplayFast.packedGroup 6 0x2a8a009d629035a264c00981ff01f61f8c0a3881d1659051e07d9629035a264c00981ff22520efc1c983dd028e022c0d98b4319e106ce0d6962923b6629c6c1414781f658a40d68993002607fc89483bf286e360c5518d7b077e004c07d81ad2c5250dc6c18959112a43bc43287e3132607fc89483d9072636045128687111e04641f78cf081f706b41ec962911c64aba009cbab2c5206b44c98013165a3604b1483d91322361414a83bf072e261c1f28893112a438c43c8d6f0ba60eccb1483d90b4e07c41ee95ed014203ecab88cd52e5a334c2d9808a81f703c415796290b4e03ec6c191db27fe202a07dc35901f61d1464e40fba43a3272009d629035a0f644c8899307ba0efc0a3808b002603ec44990e32a5633c48ed8d83036609a46c241b39b3618dc6524013877e0e541d6972d108e438c449908307ca004c6cd4147ac520f644c894371b0606cc0a3889504160b240fc4147923e051a105d629286e360c44a90ef03f253546bd41f987b226446c241b3ac5250dc6c1899301f6225441d90ef036626ec87c83ca836758a44c981b301f7420c07d8cc0836758a444a82c91b0906b60118d868337008cb1494cb276609520a3d10319e103eeb148e851dc2360c8ed8cf0804703ec01194d9127e20944d08baa81f758a43be80fb028e008c88b81f90782168c4c7819b2aea4a3444988951856438c86e82d313fa527cb8d88010b4a33c405780b102221afc30c91310cda2b248c18d7b0a9e13cca30419b80462eaa07dc1471b09008e0a38d8503360e5cb148023165a03ec1d982d903fe07e42d19431094a082c67885a529da0a2a0cdc023165a03ec1cb82d903f232944a385a328622fea07dc023165a0f040cd818b1d0e33c415a835f182258e49d380fb02061cd40d996151c96249c1408403035a3af20d9c5790afa35c20cdc3970f020b640ff81f9131e066a011c2d92c52008c678838b1b060e6417481b3054e198c0a083ad06da5724a8887d900ae021cbdd95db0cfa08d21ccc02319e20e2c6c182d903f20f041ee8cc1075a062c3a6836d05022e3c7bf87d8871716041e0962907ba0d3c798896f223a386c2cf873501e2022cbfc8d7a80470e6416c9629054e0e2c0118d830cc60ec40d9c1b319350ec6354884080470e2c01183c12c520f74449889521ba43bc9d490f901160b249d0439985b207e4660838b86be26f2174c4e50d52442216cc1471b0a546c1c896291af6099e1e08401112643741a983dd0b4626aca6c83991a51082e1cb83dd011612fc6c183c10ff658a4a6d849905d22cb20a3c20b072a2cb4b148391072607e42d18267028e0e2c6c191d719e20a2c9d9873685172ecc66091031865082e0fc8d812c524ecc10581470b0e0a2c1d887f70cfa2eac6b785a3071650c44d08091051e33c46158895056a0f544329582851758a49d9820b028e360c14592e927de1cd433e8c9d175635bc3b88091051e35ec07b85368517221464e8b2d07820d541458d6e841722dc1054267b176082e6c081f983f2099ca658bab0782256444990dd21c6168cb21961b2a72057ca6c940d1856082c67842679b0a3a1c67882952b72224c86e90e30782168c4c7953902be5364a068c2b041702bc2ae41f985b2099c6bb83970f020a54adc889321c60f0413485a30416263c0af87a103f230a216cd629028e082e6c1838b19e20b64105826718510b66be782d88717525c6c142d98b460f041ea8f33034e0b6437d889321c64374b8e815f29b20e2cb0e42d9868a0d5416c8b748f0327f4678411786b2045a3b8d629028e0b1a3b6d0bd216a1efc85f47619f2a3e5c3df8f8e8e23043c79347078fb64a943ef46fba8f25e641c98b748cab23e4650455796ea4ecc66042d394a635f2163c7070aae0b4c16385a30caa169427c950710721bea383c55705a60b1c6c286550ada1c1a37dd1e902ca2cb42bf939316ea25049d98bfb1542330232acd8311f2002c32a93b312823644b218c2e8aaf360c2ab949719e1155e6c182d3058e126c49388930aae1becbcc8b972c8634f49d989c71a7d1bee2d180b727321df43c1808b0b4a408c8eb8c8f172e059c99295508aaf360c16982c70936224c2ab8c1b10aa2d747708b2d17f6040c6084557858e155c37d8c8f22062e5a37dc48f04ce3ccc0cd455785a60b1c6c1849b11265e64be78b968937168c1e690e321ba5c6c3ff9797073304443be8ac901150b4e16385a30ff6360c3b68a3905860b4c4dc80b51dc20e442ab94311126266c3b842d39472168c16988c50afa451c49390e321ba527cae2940d015e493c3b842d38b1a0b4a163c5a31b060b1c49c8847112a0e6451c97992b8a26e432785a32b8a1dc46c193c312aa069c6784399858e211cb8d81111272168c1e68d832f2e1ffca06877d0f0a1afc5648cf1011657145228c2e858f123c41d94fb165a360c87793ed0df6438c449871103fe126c51c9799012226e41ab8a0b19e21d84293971f14720e6443281ff079a0d8ca13877114f2489c05b81ed1596083c1638efa8ec3360c41d94fb165a123c37d90e31126126c51c97991372282c678835701220534274957d06c63b3a24dc83b29f62cb40b28d830df6438c449849b1a691c461e688c502ca256469f46fb8df643bc9f68d848df720eca7d8b2d0fd20edcb8d81110b1e294cb0d80e519e2) (ReplayFast.packedGroup 6 0x532c5d6973f16e9083e3f4820b014604040d68b2d24d6083c13480f319520b1c64d426980261fa40d68b2d2cd21d2c6148941175108d66c181ad165a361c1e682c7193635cc10cc0f31781083e105926b1b061fa40518101002606b459694cb041e361c1e6821901e6195210cc1ad165a1d2c5ba8bc1175d083e3f494190b4a2a242568e3a8417040464e8013035a2cb4ba18d848203040400987e9035a2cb410580a3041e363c07a94e92cd22ee4a658d78841f0f342d187e90b0e469c6c198510eb2506400981ad165a083c07a94e9028a311c9e08cf10432532c3558ddf175d086655e81ad054a2212107c7e9002606b4596820f1ae253ec5d693b31282362cb218c2c841f1fa42c391a71b0661443ac94190d56525c47c8cf11bbe3622105c101035a2cb40098d8529ee35ea0cdc7e1039e0bd2080c20b020247a455e8013035a2cb40cd820f096d066e08091e904162af400981ad165a066c107c0f10e9608d20cdc101314a1d6c1d2835d056a5b2c10591e9157a1fa40d68b2d0336367c107808d176e0a6c1548c372c86366a107c20b020247a46cf83cd03022af4140835d056a0f3c0d68b2d04322edc1cf8ae903d6083c5288862846b0a945db420b82022af41ae82b5074a004c0d68b2d21fe03c4c5296cb0eb626043f48d870337474c2f094a1296a3d72080c1ad165a004c08080f121fe47a46c2410199e20f143f4819b041647a4005952b109a24f40808d872752360a105c19b0fd25fe43b3858309f21484bfc85a5151208d4bc4862f04164e9211aca890b0613e429085a51592082e92d830f095638ea0cdc7e90b06169c96b91d30202066cbfc84f90ede51bc4ed419ba5ae0e9493b875b05720bda080c5830ece0dac57590f30fc20be40ea8c008027004c64e8b590fd20404a0c867d014620ec0d68b2d046a4ecc08797b71b0609a48f4820b03360e7c6c78c391af22aa40f68cf1187a0a0455e4269820208d4bdb86e70fd2506433e80a3002620ec0d68b2d19522fec2ab8c9b1292310211ac7e90202028c009883921c608d4654952517f508d63f481010b0e469c6c194190cfa028c41d81ad165a08d40cd8d9d187235e412ac28d299d08d63f48101283219f4051883f10d206b459694cb04160e7c11a8c39011a43ea11ac7e90202161c8d38d831076066a105c7e90202161c8d38d83014620ec0cd8bb8820336144218933035a2cb487c883921c60404005953d002632745ac8c2a82031cd43f48235041604046c1883d106a478cbfc8cf101e20d4449042359b0e08d410581011b06004c41c90e310761fa40d68b2d14a615b40cd8ca0846b08d46cf420b841609540098c9f1072438c1998b59185909560d68b2d1b0a04049ea8d82841704046c18013107606b4596820b046a59340cd8c9e846b04046c180131076066c653420b835a2cb44fa8d9e83073e9c3b641018fd220e487181011072438c00589830306082c678418386ca1e843ef8183157a070c2ee41838f42260c3f480131072438c654971b02222b2414540139072438c3f48183046a004c0058101aa56294c67891db1b0d004e11a81831072438c3f480a31b0e49ac1d581ad00265c6c0888cf302020f3c1b286950f3e0cf211ac1830fd220f441a8d8304aa08d40518d871072438c1694255908624cc0d69123165908d60d68b2d1b26046c4d34183835a2cb441e887b030633c411a8d830c6a1fa439a874530a2361211ac983030608d467841838fd216940c182c304aa0d943d087db0fbe17ec134858506ee15a427c87c72e2109a61b283cf058606b459680f304d20d943d087df035a070cbbc83a7110a02a414b81091d5d0a5e8c1906884d31e843ef87db0bf60a5c13482d789d62a22134c1ad002604043bc4255858606b412a81090fd21c346c1835706c63df212ac4f923c61fa42d288392a0e361a0c1c1ad165a210c49987e904aa09a40c182d90b4a13e416b837786ca1e8497e87de85b309a43f1800b04aa1fa441c90e305b2360c8ed8a531b0d0b660d68b2d2e9209a20c1c2690fc61fa416181ad0e1a04240c18d830d7a1d147c5418385b209543f491db1b0e09a43f1800b030620e216cc25505b20d9428742d9835a2cb4134884312660b5e8918d82851716941b287a128a233f4383426984aa1ea46c2425599e21fa441c887f046a4b5c3be82d6846b20e4871820bac36361a0d9d7bb2fb5066ea4b819a835f164ca1d946728a506b607d81650fd1066e7638cf0828f13e495b40fb802634d2011d1eb2be5004e0118d87255e03ec37396290d5e360c1ac8013118258a2009c013185503ee009962901f606b40a389971865051e1ee9629028e06b46c18359111503ee0a38d8307ba58a40d98b2d06b2004c01183bf046a03ec6c3808b314e5cb4871889329d6219cb96884b10de58a42d383bf051202dc12b81af19e20ddcb0f801881f70efc6c183590026008c1058255187235e414480fb1b3e066c5dc8393012224a444c886917124fba07dcd832c521f8c2be80fb0c42446a12ac359002658a448591e30a8233c461b8119219a1d4c3108c2c846b051c009802311b23672105c0231b0e004cb14890b0a8230a461b8cb517f507e68f1808a8367004c42a8d6e828f4abc0d680130366051c61941b3835a1a5cb1441478e1658a207dc013004630e46cf8d8f077a))) (q (ReplayFast.packedGroup 6 0x21bc153887f98f257c243dcab9034921be273816910de3de442042d386c6069c169487789fa148a437c4e7042e139c10f886f11ad12761d483d1093a0934546486f89c6139c1a482b1003e0e744378841043e0a0455f886711b615f41e888892d9921be43788410752139c10f801f11ae219c46d874507a22724465486f89ce05a2434c2812d1e05a2433c21711ae2c6c430c2b1073a090a42ac9cd02d12076637881c9083139c0b5481d843e29da3ffc0eb2cad1fa61ea81f12ce51f662d2976e8f971efc06687c798ba427a3dfcf5b1e1a14b47a347afa1b21f4c95c82968f532a7cb8047a591d636fa3ccd3330e1209e23c8c10f13260c2433096a32422434c36792d9227a1e9c37095f28f1f248c8f04573957207c42b947879e9a3d1c2288f528f033d047a3844d1ea51dc67758ed7089a3b723afce7f08963a223adc72f0f6106b62c184f9274a06b42b5473798ce1cdc3c18d2e8e7705c430e804b0cd6216c430873b26351d5e17588b08eab169471d474d8c62621a0d9c14d0365109e00184268e6f1e1c633472d9f5e410c296904e8e1b330407894e48caf195c847470b838a071c14b46fb89ce6212379cdbf260a0c32377c0c701a238e2362c3ef1c851abe3f087df0cda1c72354caad1d6647d2337c3092d46434c337866d133d1a5e26d863d0e311a561d183a115f919fe8c584308cf313848f246759676200a12cc6cf0da60944370825881734bac05c8a188cdb1c9c65940b98c5202e232bcfc12175195601b863f08451906847909d089641ca31fc58330a914162d28505274916fe5b7905c88931124320441188921042207c449081d10ce224843288631124218445f889216fa009c45f0025116e22d801280d701ac00944d189a2004a26dc4db0025116622c801288af115c009445588aa004a229c453002511462288012889f113c009444d889a004a225c44b002510be2178012885b10b4009445d88ba004a31ec63d002509c614c8270897f12fc84544099606102216bd19105ad0d0630b834085670f44159463789c6195a319c1971bf518862d28a908b1b0e9460a430b85260c2a1bbc58d06ed012e0258c188b371c0c2cd453d8a7a1cb2305c5fd16210b6616c96e28c134f8c10f42438786090a2eec391166917562c0897a8b970ecc56a427187b209c22e0c5a3120916ce4c7867e8ae349d4bd0830c8aaf17f467d454f801e32b229bc9650ee9146650d808a8a0b160c2d28ac909f25fe431785212326000c3e541cf8116028c005406d8f32260c0e785c10b9650dca1a83890a6e153c4cb90650a324aa495080130a0a1de43ed87d7164a4a140ee95370f2e01b4731454f8b8214dc2c4943507020e1ca1b85cb23b616a42ab854f29024ba49f78cef0a0a2674590875d12d2256c94285011761155e2e085a90a6e16242de91db12ee2dec304454f8b8250dc2e581cf0f32153c00986670fae146465b454f8b8216a429b85890b7a1124275454189d60c3229bc98302cd14662e094370b9616a43cc88770b0641a427c92a117d1073e0e7821e8a1f110c99f83338666411a12dd26309f242a20e7c5a90f32476c0e7825b0baa16f212dc799039e2e7412d86670b9650d41c08387286e16a427585852542564c1b68b850ca21f6c942801b0ece4a5c33a84cb2dc25ca494741cfa86a0e041c3825b286e172c4c18799039e0db45c282f3250a1d540ea87971b81073e1b68b85039e0bca26ec08b2826002a0b1c163281913663c98b18897f3efc29690b2896f07c41d383d1071912ce5858b28894b15c436444998cf215aa23cc4791b1a11fc3f0447980aa038c092923506ce5e8a202c0e30cce10141b781652e762e8ca514405880a11e423fc47b052e1384982447981c6111c03187df06ca0492202c7e106ca0dac0b28109195e160c60443ef80da004a11ccaf5243e2d7a032c6f31a46315c69186ef0dea40c200bc63300ca005a0dbc40526ea136472d407980f20fbc043918308c206e4319863f036e411c23c82391cb511e606a900680f3460c23086330c7e06dc792807907df460c23081b90c6618fc0db8e2d05520fbc199833d01a60354319863f1c690fbe96e88ea85530aa426e42f785ee3702154c2a92acd0bde1f780d5019e3b7a03cd183037218cc31f807905ee12ca11cd18308c206e430586330c7e06dc2028e3108fe105499a823908f2295223fd25f266a08e203cc0790c1647b452a841508f3062c9ab440991222f221f7d5972f8d07f65bb81fc879700dc17a43ad8d8a2d2a1cccc510d8a37e21c5c35902790dde3ab9546867b39840998fa486674e0c741430d8a3211fc00942f7826204cc72242f5a20e2f6c21242d98b0e087a16bd169257209d2169c3d504ee09e40fb912517dd0b1e14293f48587198461342b994760d244c642a981aa033c767429788fa2fac009428b953e109a134c06325d908d623c960b0025083e74b80128417102400941ad81020c3207dc7a529dd004e00980fa82031aa4272927280271fa410580a3020209a493580132766532c16b8234802706b459680130fd2082ca0c867d041e0a5c051810105162dd4bdb833917510a5e1cf808d289a43ec2a8940b10c50a2e5d99643177109a63f4820b0202004c0d68b2d0e1a59a43a5828b0ebd083e3f4820b0202004c0d68b2d041e1c343a582690517) (q (ReplayFast.packedGroup 6 0x3f5c830933b10a21b8c907925320fe0bfc89d41a3808e05cc2279095208a3f6c30e866b2676214442b86e31022468c0d1826b88261cf4319419d8cba197c32c8019126e08240cf819d0d8a17fc2fe85fb07de39c474d8e9d1cf2394c0258201805e239a0cec9370bf217ec2ff85fd0bc6076c7e9819d04f23cd4819900f206e080481a802f0e76314200cc019033e41420acd3071e5e386c751401984d6196432f84ef033a0b642fc85fb25e608242fe865d00325e8499f89a323c605641818fc482b334447ae8fc51a1205646898aa319cd006632f80190bfa0c5e74a88c520ed006613586590cbe13bc0ce82d930a617ec104819f0bfe19740ed8f2b200e0c5c9508019101a1e8c79796bd06aa0d3c1008bf8862f197c0cf865d03b6401c0ce85ff0bf60f642c582752b36059c539830700aa5d9a183d2a7253a5fea135c6590cbe13bc0ce98530bf213ac2c2819f0bfe17f4a60880d2542099413581df2ce6091a16cc19f0bfe196432f91d325420a7c546830703bd082632c865f033e17fc2fe85f904120b62183c9b30b150b660ce828103be13bc27585851eba014c123d21322ae132a104c19d0cba02bc10487a30502067c2fc86590cba0b642c58a8d062d08260ce82470dfa082405785c50cbe067c2ff828103be4b5432c84eb09de17f42fc85fb25e60c1c89b92a105b2162c1ec8275151a566c2598295174a2dcc3a28fe920fa49ec84b44b397e22e8466083552e690c1e12380af050206742ff85fd0bf209e41838b6918ea4e444e8938d014233049fb84b2860f1bb484a907b30fe3f9a104c0af033e17fc14086590cbe13bc2fc85fb0cba0824149828f127e09e42c5913714e20f6441982752b36330454683071acd1bf605785c50cbe06740cf85ff0502077c96a86590bfa17e42fd86fd052624fc13c913707b209d4acd97ff198124fe1498ac090670a4c0ff8281062e31cc3afc58b15191bf6846907124f63f7a0cfc5f903ba1bf43af819f01923a620cfc5ff1fc61d7c37e865f127e071c7ff883331022144371819f267e04647e2475f8ebe20cc9998f5c927f1d7c37e8833266617f40ee8e7901923d12419c5fd20ee197c41988c5889e4242419c1dd1cfa071c0ee88c51066395a462c8510dfa07742ff85f9118a620474748c583ba3942419c6fd00a21b8c9b19265047e077432c92a11d3510d602884348ebf07742fe865f11151be637c90628dfb076481444598a724e5216cc58b1d510b3649f86590cbe0b342688da6859b17f432f85c5059a0b6496a83ef1cf10b6616685fd0cbe0b6480781db11890b66166865f127e19642fc85fd099e131c2ff80cd01aa41e416c8bd10412393498f8f1685b324fc32c82810cba17e42fe84cf016a197c6f884c7010e17fc2fd80a1224e2d146f983a329861bf4421883312664e2c8918dd71982268c4e8835f00160d14687811d11090b3632e85f90bfa133c32c893f0cbe37c426385ff0bf617142f1845908960b34066875f05b2250c96a90928ebf3f6c96a92451c710b66043848f005e0824c408bd110ae028489391a3168a37cc20995d9270d0b3632f844b08b219742fc85fd099e196449f8df1098e123c2ff85fb0b8a178c16c82cd1fa6076c72742d988b202d496a843f23064cfc4d18dd705b2076473142d985b233043a483571cdd0b6616c96bd131237cc68787431cde39641818e48859b00bc4a281d903b6399c3af82cd2676330442b82d9234637cc3a18412928b404c72e81dd039200c48fc90031fd63e84166830319822924687494388b23a6249fc65f09b524e61aa947912fa224c2a8953a92631f7c2a18dbe925322dc6d5868917a9248e67d851b1243171448fc891001a464a48ad5071b59241627c85a51526268c2e28891001a464c2a385450f5a45f222ec90508ba116422b8e6c920b40ec734845b20911176732845d207d239608d85a1073e36d4a74877d10724d748718b2e87230e4469948e38dd604b232dc5c50cb6309246cc39527f907ce0f98de2918b231422584531cf1231674088c188b241823afc75f210e3a24227906a917f3a64849844f20f122de343868517751e166d38df30d1e2f42041c0830ad51d7e3af905f08a639da3afc4590ebd1cde39b8e1287c30d3c3c283e09123171c20e848c911f42d422e90a0911741dc85084591d292226806901708b23982309c7a10c25060e8cd8183232522161f7813c90ff06ccab9486f855602d2420c3570571002635e800902123e2a22ace952122115485a46f99d16113c844408189c210547718475061a01640388097002247940408b04862b1be418a419583e20f5488181948ec30a6c1e881f1074e439238bc4ab0a351a9e31e90a68b9b0e9c93845cba042403422690108b170e0494f43fb8b160fea274c36f11950ca627481b389ce05ac15581b3139a17320d9c2ab036621bc27384e30b9602a419445cb8b96139c00f87e3055606cc332886f09c65a3c43f91530daa531cab597030e2d172e155886f09ce172c43f45cd89ce06cc271886f01520aac194c3291d99172e273816907a20ea44e4849d919601eca4b82168367199443784e709c60a9c42083a7110a0f4435385cd152e06c4444849d0e0a1b3c8a88ea92cf20694b1885cb036612dc0e888cb2e7a4e8cbee872f1cc63ea40978760911345dc472488589ce) (ReplayFast.packedGroup 6 0x34541218241848229ea121c04b0406067cc1c4239878a54ca0cfc15b040606cc02584e507de001c04381cf0812487c2d1949f109220d411c942715ee02e41f48aad03fa0d245ec887d27721df400580f10ffa13e40cf8ac88473080c04381cf243e06cc02584e507de0aac60182a3068a02e409e813f15ee044408d80f1157a234428287fc82b70aac0ad824304720eacbbc4239840606cc1f78007099e08e480e80d9105620ec5a594c31bf508e6155804b02b6090c55e82030366139400384cf22b2102490f823903fa168ca4f8047050a211c57e8d07178d0a8e9d9810f07d1056e0d9804b09ca0fbc10183c50232056c423883b099e212c41680dd01b2212441a80b904d62c245988b47243e043c3548b49162e00261ce800884d702340478da91776043c3548dab2e8632aa121c2030366012c27283ef000e133c68a901d163e023c67c422d825e3ae2101c165009507b61d382ab036607c49c08c4504fa1c2410741cf874e58c456f87050ec1067e92d863e831f34040b4404b8556215410f8007065253cc155801f15b2063c423804b13d607ac1c4819f0ef6085a0cfca971039012e00394f3031e211c025895c831f477c10b404b803e0e840038ad9043e012c40b82170562235a025c01f02d20ea443c81b307de087c00384cf03da012c101818f2f0631e480e8874831f207442093eb0e8a232a025c1b307de001c56c94f30556133ca6e8c7900f6085c1e8949709d20fd2004c2b10692090a003c0071326002400f87e3036605a40b582a30752454cb458aff00160d14442883121c654ac10b4009800e264c36a816b05460b4a003c009000e059405f81b300960ebc0c7806d23c6242c0e78b0f033d073e1f78f2f19ce04647208f0d00aa0c1a0cfc19f18a2095c688419f87de067c08c98771815067e1df813d106220d4871889702b602dc98383fd1815063e004800701ca046c0d9804b02ca02fc1f7822d016e3cbcb968849106a22141c5834d0f462434605404b8012001c0b280bf03660fbc02580e5023608b405b8f2f17fe5cb41a9958480970024272800702ca06cc03691e3121629cc1b8804b19ce344c6888cf9196a3202025c5a7078a04640258c5104ae355a025c3ef017e3cec7358faf02b2015402540b982325ada003c00702cd02962c389a8800f002427280b923a61b3438287090556028c05f81b3000e01b49ad82050d7a063c52e8a2f0b960294c1c80c51eb9063e27291d30e0a1c2415580a501525822052c3a7031e0292082ca2f09e1001e00484e50172474c36692d70b4e04140028007091a5004c0f4105801213940e7811b0366290405c91d30e12108c10791f91f8902e600491d30d9a13940d980b9033e073a05cc58325ae474c2d384f926b627b460e80b9091a2414002876f0209067e0cf81b3099e0fbc08d826b28ea212c424882d106a0364442921f068a2b9a135c11b033e002405181b3016e4c1c5849667011e20f4c1c883515ce0d14442422d9e1a482c720419f8012160c8e986bf0556028c05f85a709ca06cc5988c3b1b560f2405b82c717762b9c1a2819f039e54f408d8849106a22120cfcc1d268e4d24b04400982d605a4004819f1ac2007a0cfc009041205a446d821f045900260b48209033e0022116cd6110cd082663c80bf02d621bc79a419f85021214434821f139a05ee46d834b050a26c44308972801306cc00484cf003e259c8f1896d15e22f94142804682db41dc8289091089a077485a405180a219fa0a5d29d13dd00a62bd80f509ea167c08d83cd14a65fdc45c822d108e21243c4883b117a20d446381450a1a04e429884970be600a4227840f10321d3a08fc3cd1619004e2848012820f05ac1e982ab043e00240d9814b0fc608240b483a907ea047c08386bd213a409406980d5019a3bbc74896f51eb1047e15581b30cc20d94ac38aff025202fc63c8f128013087c0b5814b0fc6047c1e982ab07de041c35e80091d220ea40cf83f50daa0714b85411f823e21a40b5411f843e58a408f93e9017e31e479582ab11b9047e0a587e30412002c08f8999142e28f42d08adc823f052c3f1820900160aac10b811f02523e92004c1070011052e135801f11d20f5c0a5820915161fc436a80bf18f20b3416c816d0d4a1a7c0bd85db057a202c2b289190e6505b638f93ef055605b216cc43f0f0d0b36381966e84d70ca41fc88e8841308248f1801e8413087c3f185a900da041c35e942b033f02fc63c8f588107020c24c419d8956010428d9588825700b447a806b9142214ca5684108097160c03993470255011e1f7952e80330b3400c85fd0cb2197c05a80470392460c37c40478032067c16686590cbe19742ff8fdd0bfa17ec2e285e320da3fecc01802f03122144371804700964a8411f936321124b54445404ba84642b405f804b1ea1011e37185fb215e17e485585ff1fba05c42e285e3126e42b430e866b009620447a88721248a42c4844981b227500662fe865f0032011c7ff9183062d011e00c81c91ffd00662e2865f033a491432e8659003224dc27785f90bf64bcc104817309d6123c0cf85ff0bfa178c023806b034622fc7388e9b1cf2394c740866b005e4cec42888570dc629ac8d1826b26c5068e0ed902880d740dc0ed8e9c808f019c03588bf008e41f42279096808f011c2f181a32082))))) (q (q (q (ReplayFast.packedGroup 6 0x16c099816906e24ecc09a928b036104d602d813302d20dc409a8627036104d609a805b026605a47728209031a0a64233837114e6079c71981b6842f046c7d941e7801216242d2843903ce083e64489ed143d082602d813302d20dc40d841e7801216942c4876909f20ddca34856b0036122c08641b18532079a09ac00900b604cc0b4837114e63b949d981b10412088409a4209801206c41b88a732766189c09a41b180120ecc4ad94fd05e905a60b482090d3a06c2104c0090b3218aca24843b031a21ac1c541b1801205a42cc8ee52892256c9d986270a8105a600485990b9e3b94a24895b0b12523c9de93b300b604cc0b481950faa18945a881ad11f604a20d6c54b1046022c630844f0b7d05a600481ad0b3205a41c541ad8b565124029886a82d300242c483b30266016c772944912b616ac0b485990ca2173c30787bd276607fc4ea87df09d607440378a1f035a16944f641ad811604a425f8f990bd6190c47a8853296616fa0b4c0090b32194414c93bd310a48940458129258a172c1c5878713aa12fc5f185bf099a1f1a02dc00903e20f540b48ee500b651242cc895b035a16acb22827f0c4618ac0ca41ad8012016c0b485991dca51244ad93ef0f360f541d981f116aa287cbfd822b04ee46443f486230329016e00481690f360f540f897f1076646cc2c496f9031a291c14c890300b61cac004879b031a291cb7c8ee518fe0a641d98979276607c41ea91b302a20b5c580833f041206c41d981ac8413074c3118236835b002402981ad0b724eec2898194836300249d983b313be100c29381d303a206b4275847f277506b6004823508fa0bd202dc0090766016c9af894f143e27fc310416982d257b40d8419588f6083a0c7c2770d4209d20bdd195088a083a0b5c0090b1212b4c3a4169801207c41ea83b3236606c4b7c818d148e0a644a380a1113e178489594bd230e188c0ca8081136611520b2c89b0011054600485a5035904d6275845c82670594004410787a627e206ac7672dd102d600c866880f70be49778a4880971e54be8401f8baa211a004c01f0012087c0b583dd016a232c46b804b01aa085ca4b98a100f6454c2ef404b820e23a200fc16b189a0026004821f01aa007c104817b0012082405a816b0096087c15588690cc60dbc569871f0e3a18b46de410782d610240b440d5816a063c0b54009816a05ac15588550011027602b814a807f06ccc384009816a00240b5816905560e9c4e48389058a5e0c331836f2fb20ca4569871d0c521f7a004c217016a007c0b5821f093a1fcc46d8107013a0e9c1e1811918f205a411c803f0b1e212cac8882d01e2055c04380d70012235a067c3ef09b6037a064c0b72d6654f201fc16510de00fc0648129019e03540a6848c81ab059424c83ee819f00fc0648129026605941f7849901aa405c0678eb6819305940338363048e04d40a8814d0952370406493351e01054609a813300ce0aa40a882b3067a033c75c42a980ce37040678eae848f05941b1803f07de019c20482470572125c15482b311da06cc2c981b10d722be482642b986c6091c01f8067029a3704064983f1e750ace01f83a9092e61140ab42478266019c4e586d91da104ce0b2803f00ce04440998aff06c621bc36c8ed1200d027642082b906a229da02ec1b718da0aa2021c05f22ad00fe0b2821f10de0fbc207848500ce10241b1804300ba027496e81df03ce00fca12409d86c621bc1f780670952370409180cf013a489c3dc81a72eed027617b81b315f21ae4776405d80ce121420783ef02ca21bc10f8043081206c405f404386c6010c05080bf16c60aca021c59307520d8c0218c3f02ae025c04e805d285e4292021c363096600fc02194252d22429412344b386c64b740ef440f82ca0fbc05a82ab0366103a24bc0672c1112160b2886f090a125a254c3ef10de123424cc1b30169125e0338329081e23ac246814d2f8e035606880d51d91123603397c301aa596a242c165016a121440a8165043e019c1d4848d07de19942c98297061a017c20a91ad1bd112160b2886f081e1214246c4e307dd12160b280b4881f019c7924329865213b2204c3a90fc6059405a825f003d0ff60c681a900210fe63a49024878b0aac0b343998c0612a21c5c2992de10daeb59949e86ab0fbca6e434b8a02621a183c3b527761fdc341872716310b661cc8df085a71e8c7b242cd9d2a41dc22d90b4858f006489f40a58fee029435584ea83370d941d28767056a066c55e42b18c26070c26a42a38cc607b2121c2ab06d6450c3374241877e2ff2101c663054213940f6ce550d5d073e2648c5f098e514424388d5310d056e90f8bbb011a2cc206cc0070556012c272820301b202bc0ad819f039e07b45ac82410e0a60e4a0c8409243e2bdc0fe85a31b5631ac5984241a70209e41c281c52c6107b6101804b09ca073c05480d9015e0aacb0441cf800e012c272820301b2056c0cf80af0366073ca3f843d03d9067e05b9303161230ec605961b011e211c41d94fb29862d849d9930682b7036405b8203009613941558abd02b62c2461d8bff0672210c499819f2766173498391230f45067e12f83ab16b5056ea13804b01b2080c27280071b5a4c0c5a58241011e60e206cc2030366012c27283ef000e133c0ad819f203a036441490e30472) (q (ReplayFast.packedGroup 6 0x16240dd8c652cf2100c28084b50ad5008e00480430356016c2cc81a90532069c0c683b30b12038c2d28135004607140e481bb0fba59e4201860101cd04d600485a50b1257b48be8b9528a215aa011c05b01c601842758009008606a42c48667026a05444ef802301fa51a20a8c3b318ca06e43ef40238012199c0ca85a5008606ac2cc81a9034e0ecc2c489df0a0215248be87d7126206e4b3c84b5004504d600485a50086069c1d9846120d2078455540618012016c14c804302660ecc09a8667229e0a5c03c8c6503d24a540f08061144d04d6004805b0b4a162402181ab0b3206a414c818d076607c413e830d037a0064b3c840301cf055435940e38012039c0718043034e04a402d8591035606a414c8133076607c40d6818f026a05aca9b41359b7e04d496c866702a106b600480e700b6164402181ab034e072496c418f834e04a40d48299076607c40c780a118ca45a40de8296831f36fc09a830d229e054648b81ac826b09f498295ae81cf0024071804300b606ac2cc83b30b1207140dc81c718ca59e405080e70e160c3400b92b703c1039e07392bf22d20652073c009014216242dc92b681c7002402181a700b606ac2cc81a9031a0ecc0f885690e620e34136808509fa140c07181b9038e59e4af987d681c700242b485650b121c1a02dc04303520a640d3818d02660ecc0f88a7306e2016c09a80e70ad20e3413680850a02038a073c0090086016c0d38133031a0a640d480e72d261ed42d285d70b1205442a3917d024a57b44f641518012016c02181a70f6a16940998371031a16242a185bd122658da073c00906e229cc073812922fa16942a28151122648620a8c9570011039e0738008826b002402d8043034e04cc1b88a73035606a414c83b303e20e1c398832d026a46649ff8ab3159245a40db413580120a641d997fb13be0afc3d980e781c616942a440e38362022a02dc0090086069c1d989a50e62016cbfd94230012169ca21405b8012016c1d989a507b2169c4bc804303520a640d381f123324ffc4ef85b52379016e00483b3134a169c02181a704e257b49ff91bc8087016c099804306e229cc828404381c604d490c800900b6039c92d922d02a216948be9023172a010c09a858915c62b94a37829904f1039e09a80e32c6d010e00481510b4a04d4071805b076607c43d28ead09b24d841c682610086039c27c8ab2808700242d28589310e010c2b5415180b604a409a80e302a2391c19783ee82a304cc0b741358012038c02d83b3053204d4bfd95ed02a2063c0f181d3041e04a44a8420f80120ecc2c485b92ff6083c9a0846121e61f44834420f832a085c21c82791a3e277a0e9c0090532078c117930b0b720ecc0f8827d032a13ac47e81a522b613fca21418f8cce198c275415182a2453c4454151801257b41d997fb053207c413e81e10cce11f45448129031e0e1c9d689df00be3c9209ac13305320ecc0f88135252a08cc0e980e3061a0a5c14c81f1076604cc94a8233031a016c1078ead102a042c5f381511c561f5a107c2991c5904d6004820f0cce139c2708134842f183490941358012038c14c930b031a04d409983b30b124a542dc912b0b6a428c35982790ce220542b5810b172a145495c8194841f04cc02d8299031a038c1d981f1252a08cc89594a703a6065410784eb02d62e5447e420f801216e494a857311fa23ac52581e7972a15220f0d2bf269659e20b4c44d1f71038e14c813302d2016c1d981f103ce038c89596792dea07440ea827507b2085c0b6c05925d9038e00481e702d2016c071813502660ecc0f8820f18ca028494a96f50b3609d40f0838707b20d14bf98ab90c9a18c407789df00de10fc00486310caa05b2107c1e7031a04cc0b4805b03e207440ea820f258a49d410f420f83aa07440f3818d026605a4045805b01c60ecc0f8806f25da083c10fc27507b2085e10487df227a580a107c1f104e620541c6837f1e86083a0f3c009031a04cc0b4808b00b6038c09a83b303e209e413b8053258a5bd405d915729825fec11986052256265433c81d103aa079c2dc871d0d66428c2eb92b90f764b64107ca730e59079e00496f500a602ec4ca92c522ae19e42c4851b0ad6145c0f3847509ce428c96c820994e606da0f3c0530116244c8b68e2b0c1e428c3ee86e714e6046c7d88fab1d6a47547d641698012016c07185890b4a05a40198b950a8e244c2de4169853200241d997fb0b125bd4af685a500b6038c0f8827904ea4d241c383eb0ad613fc004805900de05a40e8874d2cf22ae42754169801209e43a684eb28fa088c43d40e380120ecc09487ff2cae0a642d280e3102a5feca218278826b002402d83b30b123b940b481350412169414c81e70ffe595c02a856b01c65fec909934904f1079e0048ee50412079c34e821683cf00242d5806f041e6024232843703cd083e00485a50b12083a10bcf2d310d0826004813306e229cc1d989792766022c14c81b18f6a04a410b81290bb21cdc08d82951f3d04d6004813500b604cc0b4837114e63b941d989790b1206dc2d281b10ff2063414c81df0412087c83484f90c4a2a5210fc0090b4a0ecc91697fb045e2b3cbb88728841300242d2834b1b7e4e9408541b7811604a43da872c836300242d28589032a256c8349809120200348c441358012) (ReplayFast.packedGroup 6 0x6aa2a0d7b7316202a229fd27d0e39144e5ea8bd3179a629c5cd4421831e06760ce8556875306340bc947e800b2a740de8541061e0014001919314b6171421085130751116629f84590c5e4e542a0919300060c3a22cc179095611622a0c9232391109e220843f0b8a109a28dc36f0fbd145ebb3983b0a2d0d465878d5706a2339a216c42d1dbd145ebb39849067d145627c96a088a7428474a8453212114367a08f4708963d32284cedf1dae112c76e4507ae465f0a282c96512a1140e28385030a09141e28190c28a0b431c37890328a07140c37486f72069140e86286ed205d13c68dd845489df188c05a44cb96821e2c58f449796e2352a21dca9f084910be1868a9d052d05460a89020885b3b742288eea884746d40d5441387962a7427c81bd037215ac490842519f6000c24b43cba376108451784230b8a52dc14b420b8416418a17ac1bd03724d1a100c00b02f60eac10082f51f120f2c4b297c284030394276834b087a26cc0ed871a805f198c1388179035606f4277843b2122123c276842f03b6132c100844b09da07740e481d509c23fdc7ee802f0bee10b484f920f10b622844298413265e4cb42838edf24f23e12216c7b50c8e0bfcc398640840310b422584ed0f8e3eec323864103ba07240ea84e11fee3f74100932a887713b40bc81ab045e159c387843b2dea403483180cd1e8113be11786a5001513b637c84ed1cea112c73e44ed8df2114c460444d889a42d2274c0b71875064e3ce8ae50f4e064a24bc1b9092e001457744e79b5237dc6f89739168d13966a184d71aa9051e0de814689a706f405a82c709a5138e300916083fb13e4245417d82fa0fa43a481fc828f06e40a344e1a086411c26ac44b2079132e8089017089640321a5c34b20c64174228906e86970d2c840844d21310d2e2258457211500261a58008860f0c1c00440a5814a0022121c2430011080e1018008839f073c004419f833e0022263c8e5001112d68ae800881f703ec00444b3b0120022258c74d0011020604080088203040400444a98df6002224ec66f0011126ec438008893319e400444978c7e0022246c6550011122e9758008890b1d54004447f8fb2002223dc7910011005e00b8008880b101400444798a0a00221e5c3cb00110bd617a800888bb126c004426784ce0022227c5ef0011111623c80088877457c004440f94320022201cb8300110ec61d8800885d30ba400443ff8c6200221f5c64900110c3e18780088787188400443a995260022188c31100110e2e5408008870f6214004437f96aa00221bbcb9300110cf65a98008865f2fb400441f583ea0022196c9630011095e12b800886532b0c00443158ada0022184c59900110c16506800885ef262c00442db9282002216bcb7b00110b261ff8008858b2bcc00442bf92f2002215cc2c900110ace4f1800885532b24004427d95ae002213dc9b7001109de363800884e7264c0044271932e0022137d1db001109b696b8008849b41a400442479fb2002211bc9a3001108d6570800884675fe4004422fa4e60022115d8510011088e9a0800884435fec004421fa9da002210bd4ef0011083ea0c800884134ecc00440f981f200220f4d2770011079e910800883c3493400440a3814600220e9d1d30011071e8b28008837b169400441b98b0600220dbc5a7001106c62728008835b138400441ab8b7a00220d2c5bb0011063e2dc8008831b1624004417b8b0e00220bcc585001105562d18de682a3403422d8e60826b2e3418a82db214d039e95c916904f101f6544800880f36244004406184ea09ec89b8a7e8087010c35a405d801253b42728178808717e430087dc8047002402181a9034e008c02e806113260ecc02d969300fa45f427f81ab2f120a640c6988701ce100c08580791345039e0048043034e008c02e806113260ecc02d96930bae16944a3858913d901f600485d70b4a251c1d9858927be5fea02dc6630dba1e4c02d4061801201742d28023128e010c0d481a7031a0ecc03097fb13be14042a2807d001206ac18294432306139ca9f407d80120eccbfd89df0b4a16242eb89ec80c300242d2917d03cd017600480231326010c0d58299034e04cc1d98061119e06f40dc81bb25b229cc104805d036617c2030c0090086008c0d38129128e06ac0d4829902660ecc0f889df00c2038c1268371038e09bc184827d02f501860d38129035606ecb3c83050a060afc94a80ee80b73aa40d240238012010c0d581a707661624011806100fa04d43dd8ab10bae016c4698c65002e16e40de81bb052d016e00480430356069c030802300fa04d43dd85d71562016c2cc81330766028407381bb319104d600483b30b12169c58389a481cf00240d489df034e04a40d583b30b12038c0dc81c70fa259e40bd92bf01fa21da03ec0090086069c0308129004606ac02d81a902660ecc03e89df096a3aa42ba9295262d038e94a8dbe80fb00242b480430356016c2cc8299076607c4632912b0c0a06f40dd86710d6612c40b5830c80c3002401180430356016c2cc81a9053206341d981f10f26039c030912b0c0a334c52f4061831a010c0d480e301ce0a640d383b303e20284030807d096a59e40dc94af070e0fac8be921881cf00242d283b30b1215acb708b9513be5fea071c0090b4a06a414c818d0766))) (q (ReplayFast.packedGroup 6 0xac72243df83660ffc087846500f2002c09480bf0f96075c813439d863e19840d98475073a18ac4b8887e873b19840d98475061a0164569916d05560dae8da8544801f19840d9800f0a8a1e745698341855646d2007d26d10fe0a040d986610e2a254c8048ab1021e002c18f877d025202fc2c881d7052e43643dd916d0bae0034007926f068229341b691ad2f8639040688ea486830a9c35d431f8cc2043c3de81b30dce1f7c89e877d063e151400592d9156249b45b290d90c5e07b44a98715025202fc14081cd1fc60a9ca1e848f0b223d341b58f3b073a3d2478f85eb06810e7602784df1ea50dae7858f111e1e1554782431f8cc21f7c0d981b902f24b7c0c6862f078a2b4a116ceaf045a38d2161caed29d23772135d091089a41da0cfc4fb13ad05260a18584828b16042bf8daa828705240b3801f0556067c161814309a236ac0a28da927ee32ac55e9320828b36ac3de8145108e20ec13594c2828b0aacb8d8a532c3604440058a1119f1050e161819f003e0aac1e685a3099e0c7c00585450ac2051443f81430d7e20e487190dd2e36200c088877d06210516267807d05560f342d1836b1b5637dc6ed808f01ea05149e088391a26438c55e949f0d7a331406683f886d706f41b5964d2a0e368441c966686d7168c6d48dd92cce2384864883918a20da62e08d10863f0aac1e694db108e2124426883b110624f40a1831f2cce4ea46d4431f9b5637dca64833906ea33144fd8abd1a25050e3de824304d6050ca6182d587363312161c19f079a052400f84cf0d022d24598857d042a0b0c5a08a5310922134441893d27522d1c1218eb3162e333c58f42c396920aac03e8b3f0432090c8e1803f162e2c7c33e839d05a9086659f8b49168e525c3a18b1f217a2af435e42158152056c779419f879a052400f84cf02f6043cc58820f02b619f4349819f0d022cc45a384a91682046c5298783188e211c42491cf167e22cc463855b0aa6388429a84a70c9610ac2038474833f05ec00f98b1021e0f340cf8bbb17a613442548bcd092208645e591e916f1067e00f817b029262c40ad83ab099e0e7c0cf8c0304be0da40a1883921c6294cb0d83871a15050ea64814301e632aa0cfc17b0a8262c40ad83ab05561fec05f8e2d00ce085412f819e842b0e7ca4f836b108e0a1441d94c9187505260a4818d037a133c0d54149826603942cf84cf031a007c0a48d4309a20854087866107fe35642be8a53079a211c424884d21de220c463893d0586539c32d8c93199e0e7467383df10061afc38a867d0fda1cd43f087d70a460c7c192817f029e545a1efc4d10cc21df439f42c38236353c27a88b90a621df421582c2842b23e46ab414981ca167c00f86e70782052408d972d108e438c426886521de224c49e93d91b522a642498df704120edc9f78bd30cfa0244147839329d650cc10a83df06a231440f592071985052600f80e5099e294c871889307fe0f040a494e709ca100465544e594a6213449e90e31126211c877811b021e0f042cf86e70802279466284938afa263c70f9615025a44049eb414994a6213449e8847021e052424984e51bb636849bf9575131e34245e59103189113962678a531092231c08d83c10b3e13d445c85310efa10ac16183cb089641da249d0ef0b3e32ac6628cbb0afa387c27a84928293294c871889325b5007e267801f029208d46fa85a5168a102427285a91bc223e46f88609289233044ee8dd68b53007c26783868b4b0524267801f02f616942a28de08b4b05246d3857f099e007c11a8df509220f346eb97f71671052626b801f099e1694598840909ca0a5411a81490b46590c5018c3b19f216a46d48609070e32ac4d58da28b53168c1df829506b2537c8738893015e438c86e971b27ae157440045a5828216946d685a78146059a2d2c14102f61f8c2a28da311f200a46d493c902cd052626b8dac803f007c26b85a5003e133c6f98b450746532441c90e30292002c2488a531bae37d40dc82b28293007c6f985a5168a0e8ca64883921c6133c2d38df5062a586cb8d81491a1e04443d083108b4f01b48f18df100fa343c5548dd68b4b133c0c685990b4a133c09984e5077e37cc1cb818d2e5a438c15988931bea10044c789fd1982313c7998d0e8b4b135c00f4149803e135c413401f9b4e0524272801f1b5236ac26785a50b4e04cc59845a7874654745dd85a71b5a590cba98c3a8b4f478c03e8cf9155236822d2cdab003e36a4267800b07fe04cc59888f92c9a046c9fb951d1b5a36847e28cab177606dc0dc8129074a298c8b9401f9b56133c09983ff166216946d081b900fa0acc0058dad003e294a2d2cdab074659d441c90e30b4a002ca3a811b019617b22d2c1bd00da24520a4cda71b56133c14a8397029206341df93fd1126438ca6d85998a8a002a0a4cda71b560e5c14a8b3102920efc9fe88951076530c0638b4d001601b415c84e7154636820a4c4d7052a0efc5988dab1b5a16042d1931302921bac4004593889e022c08781790566198c10187df03da02fc3be82810f0e16469839303283e3cba27dc4fb0e4e103a2c7c4f501ea05142bd985c8b13076c0e489b304f1161e08d81191a3916162688dac8b0735546ac8687173515d6311928286b7221c1ad4573861a06b4166456d8f460b647b14545837a) (q (ReplayFast.packedGroup 6 0x379408b8b4081b3036406ec8f91ab5036647c98a71bf503163048108813b217c454843480b70f3c86d927080630e245fb400789d6001606c80050062001c0d9805b059a06cc8c187130f31016e0d98316807b06342b54005800a010401e4005836206cc0028a9d00624b9c22a403d800a00c42824005836206cc02d830f007a06c40d9805b061e059c01882770a4e001427884f9046611e4126925b08fe48f202dc18f02ce06340d981b1000e053c94b91c919f65b0427c80fd0ad61714448891f10e600340fb93a507864b2c1c64031806206cc00381b128fa1622018c05b000e06cc4d982a10f1a09cc0d886e7006200dc12e842500e6022c30389c30352015432b90bf204e2f8c3df84bf0f1e179a018c05b000e06cc4d982a10f1a09cc0d887810b960274045803100e6015406e87e91b8e031206ec7b5097e16fc08d8168806306cc00382a113661e342e580310f01027600381b3054226cc3c685cb0f02027494e80c4813b06cc17a81bd05421e343268273036206a402a8ab904f2162c99489c50a961b3c28b8c0d13aa320c35e810480b7001c0d989b305421e340d887bd021e198c04e827104a606f406e80730352015455c82790b164ca42a585470d9e016c0b381931b8e2e540ab40dd800e06cc4d982a10cc602743c6827101ba00c601880c5818a1dc2129c00703660a844d9878d01ba002c08d825300e64a744b280c51d71094e02280551f6e3ee49348fbe813b06cc33182730362520c517803704ba10948ad85c90ec6027412c40dd836206cc2e59483145e00dc12e81b900e6137402a93ae813b1f841b38ab0800f06cc1f784cf01b2001c04e930304a6216406e8d5b18aa2f5c41683930509094e003809d260603640d983ef099e082412980dd1ab631546fd882d072e0a1644c8a8e84a7001c04e80d91fa2356a04ec00701b2351c0d881b304a602fc1428f5d04121b9c05b8f2f260e26d461d85b30afa0a0404e8893112a4374877940d29b258548808e1e813b3cbc1cb83b3031a0f8c20081c117fe198cae4809d0d190a162d1800701b2351c0d881b307de133c142952f06aa26d47978b61187616cc048930701be043c41681c1113253aa142c28517360a245b04285851e0a1460f42718cc61e0212ec2f5145d094e06c816684870c342098296845b06f400542058ba229d426c420389f2134c2b941e79aae525c67341c18f460d64797405d8236094a01fc1b3036e06ac8da8205036e09ec09981e7021209cc05f803f001e09b405184e303a61c0c36882ab036609c40d587fd00ba070454f86a30152487c7648f5d1d46033418c41e7836e09ec099810904e602fc01f800f04da028c2718f950b2a3d7498387431d4500fe332803e838306cc2a291b505c6074a044c3e906b221c203ad721018e032c71b403f83661c7c15585e4801f06cc330800f036e01b417b82d7071601741a0803e80bb560425e955a801f003c02e82ab06ca00fcb51860109390176007805d00ea0d9cb51407583660e2c0b38489001e523403e85190cb6165c0078661021e06cc1b387df03da1df43cf900905020a841539581260a02fca1d80890de611940e0807481131df42cb8447036a01d67f18075011216440a18f4c81134c0c7ab81e701123ce478e8f3d0aaa3cda0f3ceff1e063be42aa8efc81130b2c66340758d7e305c0448f2f1eaa35640708075174d03861e6859d14a5022660b86bf077e022433a8dfa8113507c9818f5517ae01d63478dac80bb003c087866106ce5e8c3ef879f227a5a8c0d9816700ea18dc1748203071e01745df81ed0e2a4a540a99301056a0bcc1c681cd066a36fa03ac661036646d42a28918805706f4ac74027802e45b40318342801f06cc00780270a8a06341e2847b06de06cc1b540278056003c0448ab103ce0a8410f85670cc206cc0449009083210540bc823f007e07b41d884c106da59dc805887f0cc206cc80487bd0dce20547158fe10f5e46b48768075004e3b0c07093630dc623cc22f8eeb01a64262070cedd01a64202013cfd31d923dc401390111f4a03847f641e78cc206cc007802b0112402455883ff045a090c0f392112b0210a4a73816683cf08b433081b3001e00ac044900915620ffc087829d063e4b6492a87bb2b0252240f384290e2a148c131825d05b90c7e3698db6845b003c015808915620a8433081b3021e00fc43f8e550d760944011872f096e059a044c661036645ec3ef8089045a560418f97310dc20a8472a431f821e002c0d9831f09820a8443f839d0d421f1c81380d31de2619476e439d9c5a11943e59026863f0a8401f422d83660a8490840898cc206cc186955b03ae4842015c00f025219840d985450056111c8f3847503ce0a8454f402b83661514330851b2369003e33081b3063e003c1ce83df052e0224155802b06d604a2015c1b3001e02fc188866103660c7c007839d07be0a5c01580898cc206cc9f2887e805706cc007917b073a181c087800b0cc20c7c1ef81cb06da02240158fdd0dde10ac52687790e8e1c5495f8eba81133a3484c80cb1ea500ae087800b0cc206cc18f800f073a0f7c14b917b0c0e1ef437385eb08be23d42158a4d0ef217443a3916d0e2a011445892bf03665c841fc885302e200ac116811523f60224409442ba60a5f0c08d83f99c8e032c786402b80d2) (ReplayFast.packedGroup 6 0x82699e88a70861080600c801e83ef14e48b741f38a5a3f120f6c49f1b5d077e0319234838f12ec6e341c181ca002c2a791e92e4506ce0a6918e836313f4245419f811608ac005409d813a494a0c1c1ad0305064e3d187832605060e0bc8544803705e400d8cd33021060623b84ec817b04cc08494a316b202f20becabd079e0ac20bbc293120d05a62f58c7682932e5424d414386a60e4209dc6010cd9045e5a390ff1bed043e255856b0e2e500a083c2c709de0b2205ac627016904063cf87de81b324a43c240d7968a0eb458440cda1463fe435c409382760de441b407b9a12386c689407982364bd2023c35906ae324a017c8f90115006600280cd008e001400c803f005e101c06c807900fa0e1c03d8b4b1bba37ec3a1851129ed01e606c8019007e011c03c8093169636b46f38cc70afe0d5c299409381b201ea03cc0d9000a01e406c802f080e006401f8b4b1b5a379c06b820923d22f5c6ee80930b1d035e00c803f1bce37ec06c8019007e36b45a596671072438c0b3952b0556035a06cc02f003200fc002804702f210542a2816705565edc00588f91bba03644b080d681b32d2c6ee8177198d00be002802f019b063409985450116033403c8019007e011c6ad83bf06b2629cb968dfb21c6082444994eb17ad03360998019007e011cc5d80d8805f00640b3802f000a05e410f81010a8a159c0e3970928b6199423a816d12a500be00281670556006401f83ff008e00bc0dc807d0a3e122c13d80f10b2e033403d8dad1bce15fcb34811b107208748718cc723be035e55e8d14819b006401f80470f7a00145a58b410286046c3c18fbb213e4bbc86c92aa805f00140b382ab003200fc02387bd005e2d2c59f8219188e0e1c5a0402f82ce00bc03dc00500f3050c850402f8556006401f80051b5a023c332830508ea0c344a9867d02da0e1caed8dfa8033011c00c81bd043e001403e83cb035606341c387bd236a0aac017807904862224313919b020e49141d4970480f31ef402c9373030500be0de81ab236a063403e83ff096201e41a584ed23f24b243e781dd03aa10f492d82f90c821424bcf817c8033001406b97a1019a00bc27681dd03b607540e4801909c226cc286807b026610f4610407b808e0d5c1ac87bd06a2324c0e0807b288e094439389d8819b035c066810f0116001402391b5035606dc06c410f800a059cc5d83b71466155c3d48220819b035cbd08005019a5edc11a822b25ce052432389650f8e0802066c04701ae002c066826d021e011c24b812902363f0a087c0050556035cbd083cf06c65de41c1833b0392114a066c00505561ef408781d30f6a0d8c01890a1219602fc7ae80cd2051043e0028133055617f438183eb037206ac0db8805033e1ed43a38abd0a6e28fa06bc005008e1ef406b81b7021e0aac4a98e550e3e49f41a58297252600dc4d98f09048e47e400581170f6a0d8c28b4117800a0a5c1a5803723f21c7c949842d204e034c3e3410f800a011c3de8167021e49d493e8571088210fc9ca853f085e1c5400685d10eda49bcc5d84272aa21dca087c00501f7428484884512169035e00281ab043e06e412183cb24ea0d2a023c005008e003c06b814101f6043cbd0927d12a6059a087c04701ae050407d81690cc6001414b81930372060420e816705560dbc0f640fb801e00140de807d00da113c1e5814901f60814083824325aa4dcc2e28b850e21041e002919b08864cfc28340fb801e001408340d7808e043c00280fb031a06ac1168047001e00142958117008e06a4295800f01ae5e849ca87d70a3a49d49b4895081af001407d818d0566003c06b81492141060600283ff001e12349a8891d260a060421d40d781ae00140d4800f083a107c0d889b323f2198c2c9878703ae046c7d280cd1f7506c6002800f08a506a6295800f02d2109c3318193800a003c14b8037051643dc0c0c1d70fc105a60078005022f15c4083c663069503ee0b380d7800a0ffc007810f055604cc1f780fb0016046c06b80f1020e2cfc0dc848b05662a7c5a58aa5068a0a8a083c0f7162e041c55e89f91696132c1dc88b881f7003c002807d00da113c59f8b4b16620f2c0a1820a81af003c09983ef023604e441890e314a654f45a582731611011e0238d5701ae04cc5a340d781ae03ec08b8169108e03cc41d8cc3299247a46d48df72a46530c5bf8bd282d3035c0238d57022e211c41d94c921fe36a4bdb8df6822f001407d807d1bc6294ca3a8df904e61e8a07dc0d71bb259d441c90e301f6045c5e981691bf2131c8f18de282d3011c6ab8dd901ae59d441c90e301f6527ca1387a2822f011c6ab82ab1bb2035cb3a883921c6465c07dcd1103e6586c11c81bd1bf250ac3d140d7808e355c1d1839f1bee2f4c0bd98b0808f045c6fc827318a20ef40238dd901ae095c68840d7a3c6085c4bf8de2808f045c6fc827318a200fc002807d1bc65cb42d0884b105a1e8c1f78289008e095c06b84d11a22021c07d8da8822f0f740b381171bee08245e9828f31764fbc6d481430cfa024480d87a302d2045c6fb820917a6024414783c107ba20a4431889301be084ca75806703020d141a881a70542077a0b4d0e32c360da208bc397022e330c7b482671bb1045e1cb89fd1a22263c7998c50820b314c6928c4881fb03645438de71aa2)))) (q (q (ReplayFast.packedGroup 6 0x3cc1f8367037a4bbc02a87df227a0cd43cf817f00ca1de434c93ee80cb57b41d78277261e303c76092bf039a19dc3cb806515823caa08ec0a701c206f4094896502a204743338296823b06b408e97310fae0cac3f04151814e03840c78476827706f424a40e1837a259490580e1031e0602070d58921ee04ba053c18f027651240de812912ca022c2b2800f02a24bbc180866706ce5bf4245801501d211bc20d87df0efa0cd40bf80e10442574c05340e1803e06dc2b3838507661ae433d86bf01c21b2484d4151837a04a444094490aca539c2af81510a46063c23e8ac5243105460de812906ce199c222414b86ce04a209fc2970072428209dc1bd0263482c105412f80761f8208ec46d237504560948fc4821f0a741d840d1831a60fc4b28127246a0c9c13a801502ae07c405340758eb64e5c09d92e91a365222026d29512a100fe01f80752e420344721403f80ea3a9a01ec03f214100ee026803b007a03ee13589cf001900f601d804d08a900ee01d9369001900ee0de836f08460014275817906ce06f408a803b09f203ec1549023024a4e6c4b584ab007903ee01d87d108b208da01dc00509d6013401d81d701f500ee01d8115037a0014275817906ce0db4026811d025e149c087937325aa5c543eb94510b8a5c42097c04d09721a440a8411d822a0014275817906da047201dc115000a13ac0bc836d0076047645882e50296043a01dc281022a0dbc00284eb02f2460c1b6804d2bda1e5c01d82210d2212bc0f181af0a721f5a01dd18307020e1401d858a822b06f400284eb040a0d9c1b6836f009a043c0eb82f503a24dcc96a86910fae17143bc94cb001a01649538a5d05ea00142758179091e06f429d88eb0ad61e3425687970a063f4c5a78f771ee63aac1068f74821f013400284eb01f706f40bc81ab001a0b3429d9508809b01340de836f06ce1f5421180fb033a08ccac4925b001903ee0ee80c681a75c6c6fa404d86ce0132063c00d267e0c5a008c07100de004205ec4f907de18f417a84d31d19004e1ac83e71132225c4558835103e0fbc26d863d027e004c3e6408982f606f41ee81ff011202f42a28183099e2d2c1db92e927de1cd4300867d0d6e175c33986710ad65b8427c8ddd1bea034c4d082911de60a0c0638899252a5c7c62a87bd105a3e343bb80df240e04bc0928fc481a702446d640c79bea37e44d082910c1222546638353030902f604483dd02ce02761db92e927de02749499297044102760de817b03564fbc1db84eb001a05ac25d853b04424b2418b4089800a0e1a03bc5a1023603d42bd85ad06e607b4c1787c11b6901ce1ea919e80d74bfc1184057818244e41ea8a6080a7145424d40518bee01aa026c1290019012600c8d54808b150c94c403f9f8a00dc848804f001a00e423890770032007c2478403045e06dc2ba90b903aa186c1048fe2807300dc258800d08ea00e401f90b5205201244df8045006e00e485a90911f8a013c08e804d03763f8c2f59267306a42e2026d0b50c2a00340288ffe809300dc84886151f8a013c00681c503a23ffc7f1933111e61b8c4529257023a10ca022c08b033e147405e403f806e00e47e290b52122013c0e680bf1fc609942f59267217100e601b800d08ea3f1485a8f5d0092424400c801f091e137c06386f51de6130485b4037801a11a42358465006a00dc0068fc5201245a43e187df067e017201bc00d08ca11ac23490a120ee00dc85a4035801a11a42a2818d02f60c440c1807d086e11ac01a87bd216a428400f803f008a41444df87c5021200e485e82ef1de6138cbc495fd04be0222022c46520ee11a4850846b006f075c0e290291ffe034c2668ef32e4a3d7201ac00d08d642d400684690a8a06340c1807d08ca428483b801f0dce117c47a88a110a6461477980a9007207fc4df94b303a23f8a019c01f2141003601a8025001a085c7e2803303ae07440e2902904d6297402c929d216a3bcc7f1934d10a21b8c85c8fff009a4992019c035004a003410b89bf0066244c1354035842e07744df821703aa076c019802512264b140e48025001a085c814909120ee3f8c7ff8f5d24f661fc0ff8207216e071c7794025801a085c7e2802503b607540e481dd006e4a9c02c8053008a00d2029d2a700a60164844906d1fba407c7fd8f5124f607fc10381b31dd1011602290611fe60c0c08d809c808b112c8484037842e00940ee800d1f8a304c221803502623e0c2258f80806b13548224025842e00341a5805900e64a9c94e8035004a304c96881d7038a0922012c00d1f8a085c1a58059254e4a740128131006e115c76c904103ae034c8074037801a085c1a58059254e4a744f48ef503ae034c81740259f02115c7c7400d842e00940ee8d75001a03ea012c9bf042e00dc6ba8073001a3f14258811b0381003610b9483006e3f146ba8073001a015c0d2802504ba469421284dd023a181c85b90911ffe3f8c92990bd10b6214c0c385f51de647b47c64025842e00dc03980571aea520c25c80250a5612cc11190b721223ffc7798fe3030e21444528434804b06940c78217006e01cc02b8045258a35d4a418fc509ba3d7425c811d022a42447ff8ef324a614b40b9807710b642fc409810f004a3e32105c4531116082c4478e94842f0fbc74a420ba3365e84001807d2b11) (q (ReplayFast.packedGroup 6 0xce00c8df4805f06f400181b71bce046c017829317ae5e7c08a402f836e000c0de8de702662d2c0c7811b006600e401e802f12ca04a455e8cc70eea03cc7b7403d836e000c0998b4b0dce159c2af8565003e136c24c96fd082a09f4043851f0cfa1cd4a588dfb299647a49694039836e000c0de8de702662d2c08d8ddd01ea3e942d88f70806706dc00181bd1bce04cc5a5818f0dce159c019801f09b600e4a3a8847107600f45eb94cb09ee37eca7b8ddc807b06dc00181331696063c1cf82c28073000c0db81bd1bce0fb40998b4b0236159c2af85652606032c14d8bd7073e17b46ee84992dfa105410d92d3047a147a019c003006602dc3274033836e000c0de8de702662d2c08d859702ba02341528bd6805f063c7d14027800606f47f882b5074a0d745044017835a2bb2001c019002e000c013803d037a022cb238d108007009c0de808b0006318a00bc027037a00ba001c027000600f40de808b036e1df43c18033002e0cfc0888cb905760cec1ea82d90f46058a019c039022200cc01381bd01161e0c01e85971aae37c4120829502862f4c8818cc28067009c0de808b0f0600cc01e81b7018215b201cc027037a022c3c1877d0066000c01e81b7285a030416c87a3007214b47a54039836e030416c87a31e2100ce0de983f00c9009e01381b7007a00cc1ac8df8806706dc6ad402b877e5cb4871889329d660ac5f94027a0a2000e0b38003031e00960de81310049000e0db8003007a00ac0c78033008a06f401f80390e46005ca5e805906be1af4035983f06460c741958279004e017a035c1bd006e516c458895080b306f402bcbdf011500e60de808b00720d7c5ef4039807a011495f855f06e2015c0ab8041245a042c01c88152c11015e1c283b3245e432c02c403f836e000c01e802b031e00cc02281bd03ae07640df8971052e48cca5e8057007e0dc4035822107020e1411482ad167a4ae413f406b837a06dc020922d1162042c8b7881500e6017e3b6856c807f09dc01f80bf04c2017c03f4057a73a09dc35e402b831e00cc022803d037a4ba401581d700ae25c495f852705d61d5ca2e916c80af076414b402b80564ba40c78033008a00f40de808b0ace256c95f89d30a4e0bac3ab9291245a51748b680a680574ba4001818f0066011401e81bd036e1c8ca5e802b0886194ca2d80e700c61d5c02b86b100b31e5c8144057803e5f0a015c601037a159c2b2830d2ab616ac03785cf28ba0d7c17582df025209dc07796f5012e021435b4003831e00cc022866500064ba4c5d869f12b600ac91289710c561c72001c18f0066011402b800303ae25c415092bf017e063c01f40038cca063c0de81b70abe395438e8059052e0c3400b92ed0d4218ac54f9477257e000c372802b021e162c173969080b3063c332871d037a05b409f40578cca063c022803d037a1594094983f06560d7c35e89af0eda165402b871d269e0a5c3918399044a0b4a02bc2a105a500ce019818f27de015c332871f0e2a075c9a7829680af063c0de8129065660fc022803d06be1af402b81d703b20a5c3b68269178a37c202bc045007a0d7c35e8f2503ba04d43b68df0806700cc0d6855f0ace13242618045252a254401cd0a10c1600e2019c045036e063c01986650e3e0a8438a81d7052e18ac37285c7005501160228059031e01d433281d70e3e0164022807500de19940c781bd0abe1594a39805725de5bf40b381bd25de075c2af871d00d6149c0ab83b3245101ae0de8129063a0c8c0a9813b01a201aa02bc059008a01bc2b3816700ae3b8c04b849880af011403a80590cca063c01c804500ea01640c7803d037a022c0b381d700de19940de81b70e3a4bb43e387b5064a18a402b407582ce159c2b28059031e27c40194059831e01140de927503ba482c09f4045808a03a202bc1b7037a1ec42eb874700ea44b2026c00508ce02d2022c18f037a2594c1f804502520c8c18e832b004e0134193803d03024b9c2fe81bd011606dc0ec8665003e015c7a68279032642c2026c1bd02520c8c18e832b008a0134013c1bd0c4e009a026c165031e082a022c1bd008a016420a93690099011602c81bd0aca0114207923500c6013202cc1bd0abe159429081df0329011628e8045009b063c14b4045837a2594303842502520cac18e8323007a32e4134802708c200540b390a1003e1c741af82270a4e372a01ec1bd023a013401e81bd008a49d4c26846920121f7a022c04d008a00f46c687e11b7e14740c7830c809b011401e81bd0ace157c2b2862708865e84231916d001e119c28f80630faa038c19991e5003d011601e81bd008a013402c862708861f54231916d00c6038202cc03d008a159c2af812f03ee111c3e880592c6d04be3ef81bd023b052c074c1bd00cb237c045404d837a00ec2b74045807a06f402297a1025d011601e8065037a022c0d4818f008a189c231916d00c601342b3855f098a00ca070c1bd011606a40c785670abe038c19984c5003d011601e81bd01161f843eb804511bd01960c781bd24ea110cc2688ba807b063c032813f00ca06f4045803d014f42440f990be807b01943e9803d2c6d01960b3818f014e03840de866712ca11d407480652e6103a605380e1037a199c09483670fc101960de811d014e03843338475082e0c0407480150252) (ReplayFast.packedGroup 6 0x2e9c6b68687023e03fc3d0812302570064001803b031a42dc02186711c761c1a091c01901fe1e840d686672b6e0204a1f909a823f04cc045811b023a06b47dd81ad04de0bfc11f813306ce069c3338445208e3fdc04090991f0a185c0d08d5f10ba03dc1ad411d87de005c08bd20b1d29043e00c8003031a0ca4a2492e9067a4fbc00b809d095a2442047c133011e040608080fb81f6356a080c26f1ab5023e04981010266023c6a181091736168c1e68293012224d480d86bf015e0d9c0d38a2b0421023e00c83d5031a0edca2492e927de2f743a8875d30b2287476082bb011e1e845cd8d430526024480d80af158d04060998117021e512497493ef0e6a19f45cd810119ce350c6498d4f05260244b8d80f706924f82087cd431ab2043c5c38b732c362114bd641178c12350c6ac8b9b021f4fb449390e30217586c67341098d123a4a049c023220604cc049810902023f12084d2950212595c1b68ed482130db490c41018232339a07dc06d00ad03b604f81331aad033e6e896431885027e0b380cf013e00145a38df92c86314416d97531bed033e04f8005168e2f4c6fc8293011a590c62880cf01520a7c76640cf8006038c088971b109620b420180ce81c73f14053811b1bc5027e00280a3013e37dc5a3951d17a5034606880c8813f0064001826d23a218a41e983a703ea03ec0bc804b2fd61b7c95492870ad6574c07680e3074e09b41e983f324764f4c160404b94f6027c00c8a7b03ea0e9c1368815134a48ec39796a5014e012a07dc0190146001427340f38e5e5a72077c295141e344c68a85b319f103a601795750079039e14a818d02f656cc4c38b5681cb579c41d889511b1038e15283f481c3440c01140d9a2425cb206bc003076a13e40bd886d14ca17444b48e3e81ab595c0ca40d1802e111c03192cf0591032607d8454815710540d696eb17c202ac24240178006005a062c0230142092a05ac1232bc502b600c8003000a0bd427c807d2972080a03fc1ad00fd029e0c1800c814b0ebc97240938496008a047c0031ecd01fe1dd812880a7014c36b407982f2073a03ac5f7025501ae1e383e080a306b4322402587aa0092016c02d00a1018600c858280bf006406c405b8372307202cc5a102a9014e0bd89d4809700140f4404581ca2d0201fc0191bad00f600c8bd08073006468740358032313a018c019168900be00c8df2805300646f8402780323522012c1a7075e26241af82b50c3e0644705400f86ae2f0408d8373012500161b780030266009400780290252496c00284032e2a000c1c581b924321c5c8f88774800b000c007838b000a00940148129004e13aa014c003001e0e2c0068029096611a4b1b4029801e49ac0144027880a07f42379218801f0094013800f00721f7c89e8035005e0f4414f8b59006226145df82fd11d6171c030402f800600e43ef8035004a009c29e8403001e04cc01e812925861e74274803f005e01140bd83ab1529011656093070d7224ea017c00300721f7c01a8025004e00f4094879d001e0bf40608ac1036a100c2238e2f2cae00bc3f082a506123b5418d8502807f000c0138035007a100c09984e900721f7c00782fd0182023c06b90b8807b000c01c87df006a009c201800f004a04cc17e92c311de03047ab80d7179e023c7524035937e00be01c87df0fc2009c012813302125c8c1788b59244607940388405005e04cc014803500a500e633380278266009cb91802522fa0032013c025001a5c5490c4025800600943d087df2296096c00180250f421f7c8a5817d0cba1f6c01381c326321de41028e02804f000c01287a10fbe452c0be865d05a21f6c1e7804b00b61de41f8817b014a0ca2012c025004e00a4017c13324d60312014c8df0015009e4df80258052000c01e80390806003cc1f802704de019c180846f08e65e7c8a5802f2bca03ac15d8101066e122c01282810c9e07342c6803f02f60eac2b18910807f0304099800b007e1ff45e78f92807f487c064403d800600e4201838b005201548a586672bca45bc9124039a41600a2017c29f034e1d7a014d219004f25940998537033602b2012d79f157a5d8a00bc4030019000e0018029079e00640de855f002e13740cf800b036e00bc65e8609157a009c15a8759031e00f4955864730821fbc3179893004a00e4acc402f802e06f4014802f000600fc41c90e32a4a509c625403f837a005c0728b4101e6002c19c874b1b46532c5e64029837a005c0cf873501ca002c017859700f22d0468583cd02be525c4238de310f2182431a8cbc802f00640c790a1003e00fc0018133008a136c01780030b2e046c5298847109243bc463801700522cfc887877d229500a600185670aca49ac13e80d52dd22d2433e8b170e6a47da00bc02f0006294c42390ef1076046c26d856500b200a4935801701aa0b5202cc8e3293900a60178a53108e20ec3de80291bb6532c3048bcb062632ea022c7bd005e2d1408d8a53108e20ec02c80451bad016601783cd0006165c2af856524d637ccba1870d250100fe01790a1007e23e46f8403f803e00bc26d88f9000604cc0178b4714a6211c41d803f1bb2011608f8028807f000c0998b470aca00fcb7e8cc301e247a408b403f87360ce400b8da8807b06f40db82e08073000c0de81cd25de1632017c02f036e))) (q (ReplayFast.packedGroup 6 0x7c07384d7000e0a541ee8a7300460f9c06c80151132022c410803718f634c41278ce2806f4ba406b93ef1e5a517433e9163027500ae0018005003e0a54974876b096a19f434d86ff0d7e419c02e8114800f00141df8037003e261c015800307ba059c0038df6806f000c6d4402b800636a400283bf0006007c4c38df7000a0efc00f89e100062d1c01580f90006008c6fc80158006005400f402b800636a400283bf002e000c5e94017803e135c002829507265fd43448091112a226443288b3105a20841098f290946037c294871902e20df40f785e908b6184432188f500ea228442988a3251205a43a085dc800f007c00283dd000e022c00183b7058a00940048015ac863142004c0031bf1001e1db82c50236001c55b8009000a5cb442388bd003e046c2d082410006005c703801517e9005e002972d108e22f400f811b0b4209040018f332c862dac62d80158aee16da004c003003e374479980ce800f000c00f80051356168467182412c862e040708c048007007c0028181002e0024001802b000e11bc4e74007806e00ac267800708da00542229218806f51244ad4015852a0d141f38897106a224c871803b009e04440a5836724b623ac814836d039600dc00a80f1029e48b48be813702ba106c0a38f610efa2b9411d8172806f0a541f3889521de021c038882f024a5c7c011806e802b08841d980d3002a3d8474c402b87ba0034230846f2c6e2544020806506da0522001c00300090056b8d8160801300140018005003e060400b80c7006e063426780090056015403187df088a41441a6806d0252049c3cf801501d606c404183b70ac6027a041c7df02520cd4198818d0176054c04140bb831a09dc04f8a2d177d01b602787a12cae01b4077406380ce044414a834507ce226444b882d106a037c09b808701e2088429383b301a6075c0c7402b818e065422387df06ce0a541a28063099e06341ee8129273623ac092853b20520054015806d00e208841c08385076650740494071852a0f9c44a90ef010e5a9c417829900df13a482d930680db06342938a7d0285013e036826f0251002600b8005003e00dc00484692c6e3f141ee804f02de08dc3e882a8809f060400b8005003e00dc00484692c6e0db44a8814d1162265405d8e9500233d740618ef280133f14002801f0302005c01b80c7052a0f740ca807100de032403292a30012048c2a584b300221e74076804f03ae1f844df944502920dfc3b287a703f6034c066829907b5013e002801f002e031c14a900f205e4054027926881db057c04780ed0cee03ec9f78187059e063e02f9032830f075c13187e1137e08f45df40c980da0192063c667006f0a5426d8007006e031c01d850e818f068c18b403784d6032401b82cc80070f740014017803e001400b83dd000605b401d82950192068c0638421243106160c68487013d06069578004819300ec06489250fbd00ae8e3809e8033006401540bd803202f204ec019013905fe00c8de08007000c21140cd803203320a3c019028d05f60018306820f0064083417380321292041c003010505b6001840282d700641bb4165803207d200ec0190039058e00c85b482c30064364415f8032461a0aec0032045055e00c8003101d0556001888c82a30064954414380065b8209fc00313d904ee0018806826b0064509413180322b02097c0191c4904ae00197e08247000c701411f803245d208ec0190331045e0019652821f000ca83410b80060bea080c019250d03fe001854881f7006489b40ed80321b6a074c0190d6d034e00c86b881830064660409f800615aa049c0190559023e00c80c0810300646d34029800606aa00fc005003e00a2021c3ef022e003200fc01f255e006404083bf021e010c01e8033005e0e4c4d085a3131e27f444980351a1e438c86e816127ae2004057877d0d7e2b1a040c0191b4e020400c803d01d20a3c04883b70c125124974891b198200fc39a867d234102061df803d00620a3c66b401f87ba007c0b34043803201b413781290b0e3f1200fc01907ba007c44990e32e5a022c03680d300660464a4f8d0f01c22b0200fc019077e10046608609003e343cc4a802e803f00641df84011982182413780e1056a0d84a468ac100660064870949f108e4e9c8778735003e263c0cb401f803231d462c85792c29001600f8043000a00a2021c167003e04cc024401f813e04cc076801f020204ccb218c1e803f0064076809f0266010c00f8003099e0ca40c682b309b6356c6ac80c50cce2e6c03080810742353c08f857906ce069c3f58ebd124d010e076809f026603ec021808b2c8e339c04f80ed01f6010c049808f013e04cc04580ed021e2e6c6ac806114a60e8408e8847109a43bc49e87e729b21cd43be95b68087024c047810f0266010c08584f901fe285408fcb9b19ce35640308d4f2c360e84ae1410b8006152407fc77d0f42536449e884d0215010e087813302225c6c423884d21de24f4a6c877d01fe048c0218ee3023d010e0018019021e04cc0c6803b2dc2121c0308043216d048e00181252046047e5cd8d5900c224246a740ff82225c6c426893d29b21df4087813301fe018408f884d127a53643be884721de356464991f70e6a56da08fc133021e018407f812a81f7027c0768093011e043c09980fb04de) (q (ReplayFast.packedGroup 6 0x60c00180010092350c3448091000e2c9c1db8293146205ec0ff80290222013404f84f309f2353c4ad90770aee10342058f4f183e0afc6ad971b025a1b0c3608021108e204443288bd10a20c2c7ce8188809b4ba49f7860100a100a60038b27076e05ec014809f01fe126c21b85628053350c0038b27076e28c402484f309f2353c4ad90770aee3d3c60f82bf1ab6168c1e6901b115a24d405880b309061b0c0108c0702263f12010c0370006079c1e685a30e721dfc3929385055e2a9a000c03700060efc1c9828f1342224c44c90e321ba20b4029805900ba00842d1810f2e36527c9eb940d02ea15a428084ff02221df430c877f0a9610dc21c802d12b600a4234804d0002030c74a4001822602cc05880df00d2000440d9077216a23dc2f485c3089100b60d6810b0d56025c03c402180b201741db818313422264416828f03fe00b4048802101b600cc15f8130805b36b415f80932051008600189a11132208441688951166219414783930d1202441858f2909462c4c294863b0e32037c01081ef0c721b2c47f88a110a600b420883210311017600189a111322084416889510ca0a3c1c981ff000e00c402f8b4b23c601740548b1f02b62cc4766834f01b63ca429480931da602bc0f586bf07b2507202fc003000e268444990dd21c60a3c1c985a300d65c6ca4f952527ae503458f8111015e15345844059899e00a60bd802880a7000c4d08893000e117402981ad00f9014e27c817b03fe027c0448a65115e014633880e880871054b7596ff030a4a5408e81e0805707fc015803b80ba017c06990b68057000c0068d5907260d640178a011126438c14a81ff1bf640a482885a300d65d5c5cc921b2e36024c0df82451a2500360038017007600ac00180070812083c5a58031001a19f4149863d09b60444380970d2e3500ee0018007002e07fc01d804108122d2c59f8c47008a060c10a4041800e00aa01dc003000e005c0158409169623e4a4b804502d62c7a015c1331691005e09980a31691001e0a0803b0086001c5ea808d002e05b40548040802f00dc001803b0086001c5ea802f00560fbc05e8017001636ac47c80531bf5001e0018037005614bc01d93f700b200f40609523226a20f4040883500a20fbc05c80391302001c0194059806e000c01d804300565474b9c8bbb00a202f400588f900a62f5a021c02b0a5e00ec0a0821502da02b4021402b8076050401582148083017c0698ef68057000c01d81790056016403194e9008206b403b859880c7000cb268bd480b300fc5e5951d1bb50106001883f108620b4499804107464e2c01f910517950106017806317a900ae29780a300b200340888041107220f487188352e3600ac6ee404180760104b8d884b109220b441a802b007e2f2c031c3ef09b6023414980de80b3000c29780a3007606b41c3806300ee03d402c874b1799018e0018ddd11f2375202cc00300b214bc41c90e323be571403b8de71896509c68540419256377201dd2b1028201042d38041007601bc0198dad1ab6083c16d867d00c501be0018141292e01bc047816700e25e7c01c8b7d181501c600180bf292e3d8c05b979f181501be001949700820b6cbe78ce68083000c01d814500e201bc02083d103e20a6c03a9753292e4634689883919b64e4c6624075806637ecb9c8dac808301d401780411bf501d603a8081006a23840194075ae7201046d6406f807601c40a0806d00dd01c60248d432e723562037c03b028205940b383a704da074c31481012f3e01bc08c8fc52586213a037ccf900725ce4689406d83a609b41d38a7b0536058cbdd80f31349019601a81312a7a08e400591e30071018e12a8c548083590c020403b8076017601b816d000d014e001803700a5015601b800302da014e002810709b61a9a01dd4cb007637ec02a80531ab501560018033077e0a548418aa3314e22546ee82b91bcd014e00180370076532c6fd80332f3e3454b2681191bba3f140b680bd025100ee00194cb0076014c6ac802f072a0a54841889d1126002c871954d014d014ea65803b00060e8c2d181412c9a03f418a80a71a9e04441ac8d288077532c01d97530006525cbcf8d12809f0444442403ba99600ec020c00318a623e4b268c4b062a312201dc0030b465714b21884d127a00ecb26979702fe0c5401f403bac86532c01740378f7a000a015c3ef01ea04e200fc0d500a5005e1cf81768013034c0848ef6800b06b40034003800a0f740018166800f041c0684003802e0edc0038003000a007c14a83dd0012532c19682bf29821e8c0498f348013005c003800329960024015811101c500ae001801f000a168c1208bd2802f001c0018005003e0a5400b83bf1bee0e5c9fe8df901c6224c2d194f8802f00141ee80170116000c00f83bf1bee00ac5e98a25068e044408c8dd91a221eb4154402b800a007c14a8003002e001c0158d110d1603143d1402b800a0f740fc4017800a0efc001801f052a5cb4871889307ca0e5c6fb4015835a010a003c0031b52001400f8295000603945a38005077e007c4c380031bee00141df8017000e000c00f8295076e00545c8868b157602dc5fa82bf16d5005600f84d7000e000c0028295002a00dc015890f104a433c6884037800e000c688801f0006001414a8abb1bf100560028003077e) (ReplayFast.packedGroup 6 0x70012000409980308003000c01b8009000a0004003813315fa002c59f96bf124e43740068b4b0b46590c4669427161100363f1803a8017001c002800902662bf414980010d2a002c5a581d30d7e43c402a8b308017000c01b8001000e0014004813315fa1a1c34a87e311f200340058927017a4fb43f38b671661003600190dd21c623e4b8d94d9001604443be82a88013000c0028001001200f402489a12aea00841ac88970102022c41a800c8013000c0b380050002003c45b8009077e0e5c14a89870f6e43f4ad683591a4a004c6d18da1187632ac02d83d92aa25b043b78011269239cc404400982ce003c100800500021f8c5cd8d4305264fb404888f10012249c497837b029a438c41688b501be2b3403385592c1a2542007c003006e059c00280010fc6005c00784f9008602f2007c003002e006400087e3000a01845cd8007008a005400e8c9315a21d14007863d003603c4043974a803b000c0b380010fc600140308b9b075e040caa8808700361cd409584f3119216bc673401b87421f9c924892706f64fc200bc003000a00645cd829300020e843f18061000e353c9c58743124e24b4461881f0036005c02285a102361f248ff910f19ce0bb46494017800600040028b9b0742353c9c5892d106a005c023800c803702fc0498f2f1e69005e01b8017006e000c000800517360e846a7938b125e20844968835124e438c0b382930fc60184012835119ce4ddc08c82390efa04f4bd980cb22c500660018167000a00041df8397052a4ff45518895113243bc4108019314e2f2c01383590026022c5128a070aa2299c08881191976312468483af056a048200cc003006e1f8c00c86970d0e02f42894019806e1f8c0d6841500324a5408183fb023e078200cc415035a5bf429291490e6a19f48fe4005800a059c00380050062006405f8b09016e435a00cc00500021f8c00380191696012c036401980060a6c1e88007000a525c86f81a7163d00160998003000a000402483bf072e0d64c538d2528f2022c01f8893112a1174459803300b6120400c802301c2040ca939551002207f410080870afa128200cc00300920efc0008d25007e0d641cb94791126117401990e30fc60192002c0050026006405f808f02663cbc00e8f62803304cc01b8023000a004c00bcd5b1e66079a009c00300020f741df8359002639ec70d89870116224c44b8835001a36b422e8da0801b060c02780a6800b001401185d307b20adc006401180060efc70d8da119f25b0408c87350ea500360f8802300021f8c062824b0532062ca6b8095295e277c2cd83fd2ce6078a002c03702660004008800506a200347978c1f19ce0a3408c8239108e212c42490ef104220d444180170a1657b200bc0030402350c34294070afa1c043f283752d89003601b8351002200040098e7b130e022c44990e3001a13a411c8cf8801b000c01b8351002202fc3f195ed013200340ac80bd09f2043403f84390935003600183970fc608e449c807b02063202002c00302660044000800d21c6224c5348037000604cc008800d108e43bc0ab83d7017e00040038f2f002e0284af6800501e2006426d832f23c6006c02281170f560a1c1a291a8803300dc0028f50802f350c342857d2f5a1f94649818b0e6a0d7c0524011877e0f2460f400d8266536c0fc40018006003401780111ab20d64009982b0116224c87180171bf60004983823923c6344a000c003001a005c6fd80111ab200bc0038b4906b260ac449800117aa07c407085d307b2344c15782992b9d005e0018011001a001c5a4802f1ab20d64c158893077e00045ea94972c86117468980e102090046020800d8002001c008800d002e10245a5803115fa590c16d8b0880230edc1da8afc801b00440068003000e0114009802901b9004e0018359052a0362008c0030022001c00680450b4200aa008c003000e00340228011076a0afc00988f90065004e0018007001a011447c8011076a0afc003800d008a16845a58d5b01c20a545018d148023000c003800d008a2bf45cd83b711f20d6415f8018801b000c0b383b7001a0afc008803d17362f5c1ac82953056525c2d190e711262e2c05790e321ba5c6c9eb855d281900461db82bf01c23b940118a29013600440098d5b052a0a648144013806e000c1a885a3292e079c6848cf9052a60ac009857721ce224c0aa80af21c6437408784812e364f5c280808502221df4af14011800600cca4b8038801b000c00685a30022007c015c049026200d41ac8ada803f000c2d1817b2c86307c1ac82953056224c87190dd08ba5c6c9eb8c4902221df4009854b086e05f2008c03d2c862d82006c0bf02ce00440068b9b01260fdc5b04011809200cc01a91e304ae00e2006c00d1ab63154981800306b202fca6593ef07ee080409780110fe900361db817b2996478c06b895b27de1a6c356813f026a419c0a89285003d0006006802b006e000c0168001000e01345938031051e02f40098b3e809b00b4000809c805b000c003804500422c9c06e83b700530b1402b40219486000a000c0010042133c10082351ab600dc0018007164e01240f39643183e0f541e685a3015600940d38d4f1926011c07b874924724e14088877d068601cca28854b016a0af421b802c8043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39994 : (runProg 6 (evenMask 217) (s39994,get4 s39994 0) p39994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s39994 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3235 u61 61) u64 64),(R (R Z7629 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1096,Z4464,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5515,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z5845,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3574,(R (R Z7769 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1201,(R (R Z4622 u39 39) u103 103),Z1201,Z1201⟩,⟨Z1871,(R (R Z5590 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2743,(R (R Z6855 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z503,Z3821,Z503,Z503⟩,⟨Z1362,Z5099,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z5676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2866 u64 64),(R (R Z7046 u44 44) u108 108),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z883,Z4318,Z883,Z883⟩,⟨(R u93 Z1484 93),Z5440,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R (R Z5764 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3004,(R (R Z7256 u64 64) u128 128),Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,(R (R Z7667 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1131,Z4498,Z1131,Z1131⟩,⟨Z1759,Z5536,Z1759,Z1759⟩,⟨(R u49 Z2591 49),Z5866,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,Z3633,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z293⟩,⟨(R u84 Z1234 84),(R (R Z4642 u39 39) u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1946,Z5611,Z1946,Z1946⟩,⟨Z2772,Z6889,Z2772,Z2772⟩⟩,⟨⟨Z554,Z3864,Z554,Z554⟩,⟨Z1391,Z5132,Z1391,Z1391⟩,⟨(R Z2184 u108 108),Z5696,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z958 u20 20),Z4366,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1509 29),Z5460,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z5789 u39 39) u103 103),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3035,Z7334,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R (R Z7696 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1149,Z4539,Z1149,Z1149⟩,⟨(R Z1813 u103 103),Z5555,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2651 u20 20),(R (R Z6741 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3715,Z7833,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1304,Z4680,Z1304,Z1304⟩,⟨Z1969,(R (R Z5628 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2789,Z6963,Z2789,Z2789⟩⟩,⟨⟨Z671,Z3927,Z671,Z671⟩,⟨Z1411,(R (R Z5166 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2233,Z5716,Z2233,Z2233⟩,⟨Z2956,(R (R Z7130 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u84 Z1021 84),Z4398,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u29 Z1557 29),Z5476,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),Z5807,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3056,(R (R Z7380 u44 44) u108 108),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R (R Z7740 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1182,(R (R Z4590 u39 39) u103 103),Z1182,Z1182⟩,⟨Z1845,Z5572,Z1845,Z1845⟩,⟨Z2671,(R (R Z6822 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z4716,Z1341,Z1341⟩,⟨Z2067,Z5649,Z2067,Z2067⟩,⟨(R Z2837 u103 103),Z7010,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4162,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1443,(R (R Z5423 u39 39) u103 103),Z1443,Z1443⟩,⟨(R u109 Z2314 109),Z5740,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,(R (R Z7166 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1037 84),Z4435,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1628 u64 64),Z5496,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7550 u44 44) u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u125 125) u128 128),Z7640,(R u65 Z22 65)⟩,⟨Z1108,Z4476,Z1108,Z1108⟩,⟨Z1723,Z5520,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z5853,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3589,(R (R Z7775 u64 64) u128 128),(R u8 Z250 8)⟩,⟨(R u8 Z1209 8),(R (R Z4626 u39 39) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1906 109),Z5595,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6860,Z2750,Z2750⟩⟩,⟨⟨(R Z508 u76 76),Z3827,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1375,(R (R Z5107 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2156,(R (R Z5680 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2872,Z7057,Z2872,Z2872⟩⟩,⟨⟨(R Z907 u20 20),Z4332,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1490 93),Z5445,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z5768,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3011,(R (R Z7271 u64 64) u128 128),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),(R u1 Z42 1)⟩,⟨Z1136,Z4510,Z1136,Z1136⟩,⟨Z1763,Z5542,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z5870,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3649,Z7808,(R Z297 u72 72)⟩,⟨Z1242,(R (R Z4647 u39 39) u103 103),Z1242,Z1242⟩,⟨Z1950,Z5616,Z1950,Z1950⟩,⟨Z2776,Z6903,Z2776,Z2776⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3874,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1395,Z5144,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z5700,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2927 113),Z7110,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z968 84),Z4374,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1529 93),Z5464,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),(R (R Z5793 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,(R (R Z7342 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,Z7706,(R u1 Z99 1)⟩,⟨Z1155,Z4550,Z1155,Z1155⟩,⟨Z1818,(R (R Z5559 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2659,Z6776,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z359 8),Z3722,(R (R Z7847 u64 64) u128 128),(R u8 Z359 8)⟩,⟨Z1316,Z4691,Z1316,Z1316⟩,⟨Z1974,Z5633,Z1974,Z1974⟩,⟨(R Z2810 u39 39),(R (R Z6975 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4138,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z5170 u39 39) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2238 u108 108),Z5722,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2962,Z7139,Z2962,Z2962⟩⟩,⟨⟨(R u84 Z1025 84),Z4406,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5480,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2508 113),Z5811,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7394 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3531,Z7744,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1187,Z4595,Z1187,Z1187⟩,⟨Z1851,Z5576,Z1851,Z1851⟩,⟨Z2675,Z6831,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z4722,Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z5657,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2841,(R (R Z7015 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4171,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u84 Z1450 84),Z5427,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),Z5749,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2989,Z7176,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4439 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5500,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z5828 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7565 u64 64) u128 128),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R (R Z7653 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1117,(R (R Z4482 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z5858,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3613,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R u8 Z263 8)⟩,⟨Z1216,(R (R Z4632 u39 39) u103 103),Z1216,Z1216⟩,⟨Z1925,Z5599,Z1925,Z1925⟩,⟨Z2757,(R (R Z6866 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨Z1382,Z5115,Z1382,Z1382⟩,⟨(R Z2162 u44 44),(R (R Z5684 u39 39) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2882,Z7064,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z923 84),Z4342,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1501 29),Z5451,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z5775,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3026,(R (R Z7286 u64 64) u128 128),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,Z7678,(R u65 Z62 65)⟩,⟨Z1141,(R (R Z4521 u39 39) u103 103),Z1141,Z1141⟩,⟨(R Z1788 u39 39),Z5546,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z6720,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3671,(R (R Z7817 u64 64) u128 128),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u29 Z1255 29),Z4662,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1956,Z5620,Z1956,Z1956⟩,⟨Z2780,(R (R Z6916 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z568 12),Z3878,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1402,(R (R Z5157 u39 39) u103 103),Z1402,Z1402⟩,⟨(R Z2211 u44 44),Z5706,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2939 113),Z7115,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z979,Z4384,Z979,Z979⟩,⟨(R u93 Z1533 93),Z5468,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5798,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3046,Z7347,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z4559 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1824,(R (R Z5563 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u84 Z2663 84),(R (R Z6799 u44 44) u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z366 8),Z3737,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1329,Z4702,Z1329,Z1329⟩,⟨(R u8 Z2043 8),Z5640,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2818,(R (R Z6985 u44 44) u108 108),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z710 80),Z4150,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u12 Z1423 12),Z5182,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2297 45),(R (R Z5726 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2973,(R (R Z7151 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1029 84),Z4414,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u93 Z1581 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z5815,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3082,Z7509,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3542,(R (R Z7749 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1193,Z4608,Z1193,Z1193⟩,⟨Z1860,Z5580,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨Z1353,Z4731,Z1353,Z1353⟩,⟨(R Z2082 u72 72),(R (R Z5664 u39 39) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2847,(R (R Z7020 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4179,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1462 u76 76),Z5431,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2331 45),Z5754,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2993,(R (R Z7231 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u93 Z1070 93),Z4446,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u80 Z1646 80),Z5504,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2529 49),(R (R Z5832 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3326,Z7661,(R u65 Z30 65)⟩,⟨Z1122,Z4487,Z1122,Z1122⟩,⟨Z1751,Z5531,Z1751,Z1751⟩,⟨(R u49 Z2586 49),Z5862,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z283,Z3617,(R (R Z7797 u44 44) u108 108),Z283⟩,⟨(R u84 Z1228 84),(R (R Z4637 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1937,Z5607,Z1937,Z1937⟩,⟨Z2768,(R (R Z6877 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3857,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1386,Z5121,Z1386,Z1386⟩,⟨Z2179,Z5689,Z2179,Z2179⟩,⟨Z2889,(R (R Z7094 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z929,Z4356,Z929,Z929⟩,⟨(R u29 Z1505 29),Z5455,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z5782,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3031,(R (R Z7313 u44 44) u108 108),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R (R Z7687 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1145,Z4526,Z1145,Z1145⟩,⟨Z1800,Z5550,Z1800,Z1800⟩,⟨Z2633,Z6734,Z2633,Z2633⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3689,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1287 93),Z4670,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,Z5624,Z1963,Z1963⟩,⟨Z2784,(R (R Z6925 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3882,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1407,Z5162,Z1407,Z1407⟩,⟨Z2229,Z5711,Z2229,Z2229⟩,⟨Z2949,Z7120,Z2949,Z2949⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4391 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1553,Z5472,Z1553,Z1553⟩,⟨(R u80 Z2470 80),Z5803,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3050,(R (R Z7363 u44 44) u108 108),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R (R Z7731 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1173,Z4580,Z1173,Z1173⟩,⟨Z1831,Z5568,Z1831,Z1831⟩,⟨(R u84 Z2667 84),Z6815,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3758,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1333,Z4708,Z1333,Z1333⟩,⟨(R u8 Z2048 8),Z5644,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2831,(R (R Z7000 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u15 Z741 15),Z4156,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u12 Z1432 12),Z5419,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2303 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,(R (R Z7155 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1033 84),Z4422,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u93 Z1594 93),Z5489,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),(R (R Z5820 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3100 u128 128),(R (R Z7532 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3564,(R (R Z7762 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1197,Z4616,Z1197,Z1197⟩,⟨Z1867,Z5584,Z1867,Z1867⟩,⟨(R u113 Z2726 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,Z3800,Z478,Z478⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨(R u109 Z2110 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,Z7040,Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4187,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z5760,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2997,Z7235,Z2997,Z2997⟩⟩,⟨⟨(R u93 Z1083 93),Z4456,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5509,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z5836 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3209 u125 125),Z7607,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3237 u61 61),Z7634,(R u65 Z19 65)⟩,⟨Z1098,Z4466,Z1098,Z1098⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z5846,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3575,Z7770,(R u65 Z239 65)⟩,⟨Z1203,(R (R Z4623 u39 39) u103 103),Z1203,Z1203⟩,⟨(R u45 Z1879 45),Z5592,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2746,(R (R Z6856 u44 44) u108 108),Z2746,Z2746⟩⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨Z1368,Z5101,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5677,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z7047,Z2867,Z2867⟩⟩,⟨⟨Z900,Z4322,Z900,Z900⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z5765 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3005,(R (R Z7264 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R (R Z7669 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1132,Z4500,Z1132,Z1132⟩,⟨Z1760,Z5537,Z1760,Z1760⟩,⟨(R u113 Z2602 113),Z5867,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3639,Z7803,(R Z294 u72 72)⟩,⟨Z1236,(R (R Z4643 u39 39) u103 103),Z1236,Z1236⟩,⟨Z1947,Z5612,Z1947,Z1947⟩,⟨Z2773,Z6893,Z2773,Z2773⟩⟩,⟨⟨Z558,Z3866,Z558,Z558⟩,⟨Z1392,Z5133,Z1392,Z1392⟩,⟨(R Z2185 u108 108),Z5697,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2908 49),Z7107,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z959 u20 20),Z4368,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1510 29),Z5461,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z5790 u39 39) u103 103),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3037,Z7335,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R (R Z7698 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1151,Z4540,Z1151,Z1151⟩,⟨(R Z1814 u103 103),Z5556,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u20 20),(R (R Z6747 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z354 8),Z3716,(R (R Z7836 u64 64) u128 128),(R u8 Z354 8)⟩,⟨Z1307,Z4682,Z1307,Z1307⟩,⟨Z1971,(R (R Z5629 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2792,(R (R Z6964 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4130,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1412,(R (R Z5167 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2235,(R (R Z5717 u39 39) u103 103),Z2235,Z2235⟩,⟨Z2958,Z7133,Z2958,Z2958⟩⟩,⟨⟨(R u84 Z1022 84),Z4400,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u29 Z1564 29),Z5477,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z5808,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3061,(R (R Z7381 u44 44) u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3527,(R (R Z7741 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1183,(R (R Z4591 u39 39) u103 103),Z1183,Z1183⟩,⟨Z1847,Z5573,Z1847,Z1847⟩,⟨(R u84 Z2672 84),(R (R Z6828 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z4718,Z1343,Z1343⟩,⟨Z2068,Z5651,Z2068,Z2068⟩,⟨(R Z2838 u103 103),Z7011,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4163,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u84 Z1444 84),Z5424,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),Z5742,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,(R (R Z7169 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z1038 84),Z4436,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5497,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,(R (R Z5825 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3158,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u125 125) u128 128),(R (R Z7642 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1111,Z4478,Z1111,Z1111⟩,⟨Z1729,(R (R Z5524 u39 39) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z5854,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3591,(R (R Z7776 u44 44) u108 108),(R u8 Z260 8)⟩,⟨Z1210,(R (R Z4627 u39 39) u103 103),Z1210,Z1210⟩,⟨(R u109 Z1917 109),Z5596,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2751,(R (R Z6862 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R Z509 u76 76),Z3829,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1376,Z5111,Z1376,Z1376⟩,⟨(R Z2157 u44 44),(R (R Z5681 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2876,Z7059,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z920 84),Z4336,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1493 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z5770,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3018,(R (R Z7275 u44 44) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3393,Z7673,(R u1 Z43 1)⟩,⟨Z1137,Z4518,Z1137,Z1137⟩,⟨Z1765,(R (R Z5543 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z5871,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3656,(R (R Z7811 u64 64) u128 128),Z298⟩,⟨(R u84 Z1245 84),(R (R Z4648 u39 39) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1951,(R (R Z5617 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2777,Z6905,Z2777,Z2777⟩⟩,⟨⟨(R Z562 u76 76),Z3875,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1396,Z5148,Z1396,Z1396⟩,⟨Z2189,Z5701,Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z969 84),Z4376,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1530 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z5794 u39 39) u103 103),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3043,Z7343,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,(R (R Z7711 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1157,Z4551,Z1157,Z1157⟩,⟨Z1819,(R (R Z5560 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2660,(R (R Z6778 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z360 8),Z3724,(R (R Z7848 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1321,Z4694,Z1321,Z1321⟩,⟨Z1975,Z5634,Z1975,Z1975⟩,⟨(R Z2813 u39 39),Z6979,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z696 u13 13),Z4142,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1417,(R (R Z5171 u39 39) u103 103),Z1417,Z1417⟩,⟨(R Z2239 u108 108),Z5723,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2964,Z7141,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z1026 84),Z4408,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u29 Z1568 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z5812,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7396 u64 64) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3536,Z7745,(R u8 Z154 8)⟩,⟨Z1190,Z4596,Z1190,Z1190⟩,⟨Z1854,Z5577,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z6832 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3769,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z4724,Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),Z5658,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2843,(R (R Z7016 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4174,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1452,Z5428,Z1452,Z1452⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5751,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z2990,(R (R Z7181 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z1042,(R (R Z4440 u39 39) u103 103),Z1042,Z1042⟩,⟨(R u80 Z1638 80),Z5501,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2526 49),(R (R Z5829 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7569,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,Z7657,(R u65 Z27 65)⟩,⟨Z1118,(R (R Z4483 u39 39) u103 103),Z1118,Z1118⟩,⟨Z1737,Z5528,Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z5859,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3614,(R (R Z7790 u64 64) u128 128),Z267⟩,⟨(R u8 Z1217 8),(R (R Z4634 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1927,(R (R Z5600 u39 39) u103 103),Z1927,Z1927⟩,⟨Z2762,(R (R Z6867 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3848,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1383,Z5117,Z1383,Z1383⟩,⟨Z2170,(R (R Z5685 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2885,(R (R Z7067 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u84 Z924 84),Z4350,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1502 29),Z5452,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z5777,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3028,(R (R Z7289 u64 64) u128 128),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R (R Z7681 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z4522 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1789,Z5547,Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z6723,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3672,(R (R Z7821 u44 44) u108 108),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1278,Z4664,Z1278,Z1278⟩,⟨Z1957,Z5621,Z1957,Z1957⟩,⟨Z2781,Z6920,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z573 12),Z3879,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1404,Z5158,Z1404,Z1404⟩,⟨(R Z2212 u44 44),Z5707,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2942 u125 125),Z7116,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z980,Z4386,Z980,Z980⟩,⟨(R u93 Z1534 93),Z5469,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5799,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3047,Z7351,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R (R Z7722 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1169,(R (R Z4560 u39 39) u103 103),Z1169,Z1169⟩,⟨Z1825,(R (R Z5564 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u84 Z2664 84),(R (R Z6805 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z369 8),Z3738,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1330,Z4703,Z1330,Z1330⟩,⟨Z2044,Z5641,Z2044,Z2044⟩,⟨Z2820,(R (R Z6991 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z711 80),Z4152,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u12 Z1425 12),Z5184,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2298 45),(R (R Z5727 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2975,(R (R Z7152 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u84 Z1030 84),Z4416,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u93 Z1583 93),(R (R Z5485 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z5816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3087,(R (R Z7511 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3545,(R (R Z7751 u44 44) u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1194,Z4610,Z1194,Z1194⟩,⟨Z1863,Z5581,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6840,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3793,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1354,Z4732,Z1354,Z1354⟩,⟨Z2083,Z5666,Z2083,Z2083⟩,⟨Z2850,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4182,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z5755,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2994,Z7232,Z2994,Z2994⟩⟩,⟨⟨(R u93 Z1076 93),Z4450,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u80 Z1649 80),Z5505,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2530 49),(R (R Z5833 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,Z7662,(R u65 Z31 65)⟩,⟨Z1124,Z4489,Z1124,Z1124⟩,⟨Z1752,Z5532,Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z5863,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3618,(R (R Z7798 u44 44) u108 108),Z290⟩,⟨Z1229,(R (R Z4638 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1940,Z5608,Z1940,Z1940⟩,⟨Z2769,(R (R Z6880 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3860,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1388,Z5122,Z1388,Z1388⟩,⟨Z2180,Z5693,Z2180,Z2180⟩,⟨(R Z2890 u128 128),Z7095,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z934,Z4358,Z934,Z934⟩,⟨(R u29 Z1506 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z5784,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3032,(R (R Z7325 u44 44) u108 108),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,Z7689,(R u65 Z67 65)⟩,⟨Z1146,Z4530,Z1146,Z1146⟩,⟨Z1801,(R (R Z5551 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2639,Z6736,Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3703,(R (R Z7830 u44 44) u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1292 93),Z4671,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R (R Z5625 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2785,(R (R Z6952 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3883,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1408,Z5163,Z1408,Z1408⟩,⟨Z2230,Z5712,Z2230,Z2230⟩,⟨Z2950,(R (R Z7121 u44 44) u108 108),Z2950,Z2950⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4392 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u29 Z1554 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2476 80),Z5804,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3051,(R (R Z7370 u44 44) u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,Z7733,(R u65 Z125 65)⟩,⟨Z1175,Z4584,Z1175,Z1175⟩,⟨Z1834,Z5569,Z1834,Z1834⟩,⟨Z2668,Z6818,Z2668,Z2668⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3759,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1335,Z4710,Z1335,Z1335⟩,⟨(R u8 Z2049 8),Z5645,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2834 u103 103),Z7001,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4158 u39 39) u103 103),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1435 u20 20),Z5420,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2306 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,(R (R Z7156 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1034 84),Z4426,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1604 u79 79),Z5493,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2517 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3566,(R (R Z7765 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1198,Z4618,Z1198,Z1198⟩,⟨(R Z1868 u108 108),Z5585,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2731 u125 125),Z6848,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z491,Z3813,Z491,Z491⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z5673,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,Z7042,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4188,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1474 29),Z5437,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2998,(R (R Z7237 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u93 Z1088 93),Z4458,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5511,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3211,(R (R Z7611 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3254,Z7635,(R u65 Z20 65)⟩,⟨Z1099,Z4468,Z1099,Z1099⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5518,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z5849,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3578,Z7771,(R Z244 u77 77)⟩,⟨(R u8 Z1204 8),(R (R Z4624 u39 39) u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1894 u39 39),Z5593,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2748,Z6857,Z2748,Z2748⟩⟩,⟨⟨(R Z506 u76 76),Z3824,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1369,Z5103,Z1369,Z1369⟩,⟨Z2133,Z5678,Z2133,Z2133⟩,⟨Z2869,Z7055,Z2869,Z2869⟩⟩,⟨⟨Z901,Z4324,Z901,Z901⟩,⟨(R u93 Z1486 93),Z5442,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3006,(R (R Z7265 u44 44) u108 108),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R (R Z7670 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1134,Z4502,Z1134,Z1134⟩,⟨Z1761,Z5538,Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z5868,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3642,Z7804,(R Z295 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4644 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1948,Z5613,Z1948,Z1948⟩,⟨Z2774,(R (R Z6894 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3868,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1393,Z5139,Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z5698,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2916 u61 61),Z7108,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z960 u20 20),Z4370,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1527 93),Z5462,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3038,(R (R Z7336 u44 44) u108 108),Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R (R Z7704 u64 64) u128 128),Z88⟩,⟨Z1152,Z4542,Z1152,Z1152⟩,⟨Z1815,Z5557,Z1815,Z1815⟩,⟨(R Z2653 u20 20),(R (R Z6757 u44 44) u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u8 Z356 8),Z3718,(R (R Z7839 u64 64) u128 128),(R u8 Z356 8)⟩,⟨Z1309,Z4686,Z1309,Z1309⟩,⟨Z1972,(R (R Z5630 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2796,Z6971,Z2796,Z2796⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4132,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1413,(R (R Z5168 u39 39) u103 103),Z1413,Z1413⟩,⟨(R Z2236 u108 108),Z5718,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2959,(R (R Z7136 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z1023 84),Z4402,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5478,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2506 113),Z5809,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3067,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,Z7742,(R u65 Z130 65)⟩,⟨Z1184,(R (R Z4592 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1848,Z5574,Z1848,Z1848⟩,⟨(R u84 Z2673 84),Z6829,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z4719,Z1345,Z1345⟩,⟨Z2070,Z5652,Z2070,Z2070⟩,⟨(R Z2839 u103 103),Z7012,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z819 80),Z4164,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1446,Z5425,Z1446,Z1446⟩,⟨(R u109 Z2318 109),Z5747,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2987,(R (R Z7171 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z4437 u39 39) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5498,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z5826 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3261 u125 125) u128 128),(R (R Z7645 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1114,Z4479,Z1114,Z1114⟩,⟨Z1730,Z5525,Z1730,Z1730⟩,⟨Z2574,Z5856,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z261 8),Z3595,(R (R Z7777 u44 44) u108 108),(R u8 Z261 8)⟩,⟨(R u8 Z1211 8),(R (R Z4628 u39 39) u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1920 u103 103),Z5597,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2752,(R (R Z6863 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,⟨Z1380,Z5113,Z1380,Z1380⟩,⟨(R Z2158 u44 44),(R (R Z5682 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2878,(R (R Z7061 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4338 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5448,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2361 109),Z5772,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3023,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,Z7674,(R u1 Z44 1)⟩,⟨Z1139,Z4519,Z1139,Z1139⟩,⟨Z1773,Z5544,Z1773,Z1773⟩,⟨(R u113 Z2614 113),Z6713,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3665,(R (R Z7814 u64 64) u128 128),(R Z299 u72 72)⟩,⟨(R Z1251 u72 72),Z4656,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1953,Z5618,Z1953,Z1953⟩,⟨Z2778,Z6909,Z2778,Z2778⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3876,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1400,(R (R Z5149 u39 39) u103 103),Z1400,Z1400⟩,⟨Z2209,Z5702,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z7112,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z970 84),Z4378,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1531 93),Z5466,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z5795 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3044,Z7345,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R (R Z7713 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1158,Z4556,Z1158,Z1158⟩,⟨Z1821,(R (R Z5561 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u84 Z2661 84),Z6796,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z363 8),Z3733,(R (R Z7850 u64 64) u128 128),(R u8 Z363 8)⟩,⟨Z1322,Z4696,Z1322,Z1322⟩,⟨Z1976,Z5637,Z1976,Z1976⟩,⟨Z2815,(R (R Z6981 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u80 Z708 80),Z4143,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1419 12),Z5173,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2240 u108 108),Z5724,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2965,(R (R Z7145 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1027 84),Z4410,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5482 u39 39) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2510 113),Z5813,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3538,(R (R Z7747 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1191,Z4599,Z1191,Z1191⟩,⟨Z1856,Z5578,Z1856,Z1856⟩,⟨(R u49 Z2693 49),Z6833,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3771,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1350,Z4726,Z1350,Z1350⟩,⟨(R (R Z2080 u72 72) u103 103),Z5660,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2844,(R (R Z7017 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4176,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u84 Z1454 84),Z5429,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2329,Z5752,Z2329,Z2329⟩,⟨Z2991,Z7212,Z2991,Z2991⟩⟩,⟨⟨(R u29 Z1044 29),Z4442,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u80 Z1640 80),Z5502,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2527 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3183 u61 61),(R (R Z7571 u44 44) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R (R Z7659 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1119,(R (R Z4484 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1749,Z5529,Z1749,Z1749⟩,⟨(R u49 Z2578 49),Z5860,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3615,(R (R Z7793 u64 64) u128 128),Z281⟩,⟨(R u8 Z1221 8),(R (R Z4635 u39 39) u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1928,Z5603,Z1928,Z1928⟩,⟨Z2763,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z516 12),Z3854,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1384,Z5118,Z1384,Z1384⟩,⟨Z2171,(R (R Z5686 u39 39) u103 103),Z2171,Z2171⟩,⟨(R Z2887 u128 128),Z7083,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z926,Z4352,Z926,Z926⟩,⟨(R u29 Z1503 29),Z5453,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z5780,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3029,(R (R Z7291 u64 64) u128 128),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R (R Z7684 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1143,(R (R Z4523 u39 39) u103 103),Z1143,Z1143⟩,⟨(R Z1791 u39 39),Z5548,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,(R (R Z6724 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z306 8),Z3675,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u8 Z306 8)⟩,⟨(R u93 Z1281 93),Z4666,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z5622,Z1960,Z1960⟩,⟨Z2782,Z6921,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z579 12),Z3880,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1405,Z5159,Z1405,Z1405⟩,⟨(R Z2214 u44 44),(R (R Z5709 u39 39) u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2946,(R (R Z7117 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z988,(R (R Z4389 u39 39) u103 103),Z988,Z988⟩,⟨(R u93 Z1535 93),Z5470,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5800,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3048,(R (R Z7352 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R (R Z7726 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1170,Z4564,Z1170,Z1170⟩,⟨Z1828,(R (R Z5565 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2665,Z6806,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z372 8),Z3741,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1331,Z4704,Z1331,Z1331⟩,⟨(R u8 Z2045 8),Z5642,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2822,Z6993,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z712 80),Z4154,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1426,Z5188,Z1426,Z1426⟩,⟨(R u45 Z2299 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,(R (R Z7153 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1031 84),Z4418,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u93 Z1590 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3093,(R (R Z7521 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z194,Z3559,(R (R Z7752 u44 44) u108 108),Z194⟩,⟨Z1195,Z4611,Z1195,Z1195⟩,⟨(R Z1865 u108 108),Z5582,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3794,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1355,Z5088,Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5667,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,(R (R Z7026 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4184,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1469 29),Z5433,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z5757,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2995,Z7233,Z2995,Z2995⟩⟩,⟨⟨(R u93 Z1077 93),Z4452,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1654 u128 128),Z5507,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7598 u44 44) u108 108),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,Z7663,(R u65 Z32 65)⟩,⟨Z1125,Z4494,Z1125,Z1125⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z5864,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3619,(R (R Z7800 u44 44) u108 108),Z291⟩,⟨Z1231,(R (R Z4639 u39 39) u103 103),Z1231,Z1231⟩,⟨Z1943,(R (R Z5609 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2770,(R (R Z6882 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z522 12),Z3861,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1389,Z5129,Z1389,Z1389⟩,⟨Z2182,Z5694,Z2182,Z2182⟩,⟨(R Z2891 u128 128),Z7096,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z936,Z4362,Z936,Z936⟩,⟨(R u29 Z1507 29),Z5458,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5785,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3033,(R (R Z7331 u64 64) u128 128),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R (R Z7690 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1147,Z4535,Z1147,Z1147⟩,⟨Z1811,Z5553,Z1811,Z1811⟩,⟨Z2645,Z6737,Z2645,Z2645⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3708,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z4672,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,(R (R Z5626 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2786,Z6956,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3885,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1409,Z5164,Z1409,Z1409⟩,⟨Z2231,Z5713,Z2231,Z2231⟩,⟨Z2952,Z7122,Z2952,Z2952⟩⟩,⟨⟨(R u84 Z1019 84),Z4394,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u29 Z1555 29),Z5474,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5805,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3052,(R (R Z7376 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R (R Z7734 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1178,Z4586,Z1178,Z1178⟩,⟨Z1837,Z5570,Z1837,Z1837⟩,⟨(R u84 Z2669 84),Z6820,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3760,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1336,Z4712,Z1336,Z1336⟩,⟨(R u8 Z2050 8),Z5646,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2835,(R (R Z7002 u44 44) u108 108),Z2835,Z2835⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4159 u39 39) u103 103),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1440,Z5421,Z1440,Z1440⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5733,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2983,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1035 84),Z4432,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3102 u108 108),(R (R Z7545 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3569,(R (R Z7767 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1199,Z4619,Z1199,Z1199⟩,⟨(R Z1869 u108 108),Z5586,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,(R (R Z6849 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z492,Z3816,Z492,Z492⟩,⟨Z1359,(R (R Z5094 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z5674,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2862 u64 64),Z7044,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2999,(R (R Z7247 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z1091,Z4460,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5512,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z5843,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7616 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u125 125) u128 128),(R (R Z7636 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1107,Z4470,Z1107,Z1107⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z5851,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3585,Z7773,Z247⟩,⟨Z1205,(R (R Z4625 u39 39) u103 103),Z1205,Z1205⟩,⟨(R u109 Z1905 109),Z5594,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6858,Z2749,Z2749⟩⟩,⟨⟨(R Z507 u76 76),Z3826,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1374,Z5106,Z1374,Z1374⟩,⟨Z2136,Z5679,Z2136,Z2136⟩,⟨Z2870,Z7056,Z2870,Z2870⟩⟩,⟨⟨(R Z906 u20 20),Z4326,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3009,Z7269,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,(R (R Z7671 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1135,Z4506,Z1135,Z1135⟩,⟨Z1762,Z5541,Z1762,Z1762⟩,⟨(R u113 Z2604 113),Z5869,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3644,(R (R Z7807 u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R u84 Z1240 84),(R (R Z4646 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1949,Z5615,Z1949,Z1949⟩,⟨Z2775,(R (R Z6900 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3873,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1394,(R (R Z5140 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2187,Z5699,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z7109,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z967 84),Z4372,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1528 93),Z5463,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3041,Z7341,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R (R Z7705 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1154,Z4546,Z1154,Z1154⟩,⟨(R Z1817 u103 103),Z5558,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2654 u20 20),(R (R Z6772 u44 44) u108 108),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u8 Z357 8),Z3719,(R (R Z7845 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1315,Z4688,Z1315,Z1315⟩,⟨Z1973,(R (R Z5631 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2802,Z6974,Z2802,Z2802⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4134,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1414,(R (R Z5169 u39 39) u103 103),Z1414,Z1414⟩,⟨(R Z2237 u108 108),Z5719,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2961,(R (R Z7138 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u84 Z1024 84),Z4404,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u29 Z1566 29),Z5479,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z5810,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7387 u64 64) u128 128),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3530,Z7743,Z141⟩,⟨Z1186,Z4594,Z1186,Z1186⟩,⟨Z1850,Z5575,Z1850,Z1850⟩,⟨(R u84 Z2674 84),Z6830,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z4720,Z1347,Z1347⟩,⟨Z2073,(R (R Z5655 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2840,Z7013,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4167,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u84 Z1448 84),Z5426,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2319 109),Z5748,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2988,Z7175,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4438 u39 39) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5499,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3263 u125 125),(R (R Z7651 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1116,(R (R Z4481 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1735,Z5526,Z1735,Z1735⟩,⟨Z2575,Z5857,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z262 8),Z3596,(R (R Z7779 u44 44) u108 108),(R u8 Z262 8)⟩,⟨(R u8 Z1215 8),(R (R Z4631 u39 39) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1924,Z5598,Z1924,Z1924⟩,⟨Z2754,(R (R Z6864 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z511 u76 76),Z3832,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1381,Z5114,Z1381,Z1381⟩,⟨(R Z2159 u44 44),(R (R Z5683 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2879,Z7062,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4340 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z5773,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3025,(R (R Z7282 u64 64) u128 128),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3397,(R (R Z7677 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1140,Z4520,Z1140,Z1140⟩,⟨Z1774,Z5545,Z1774,Z1774⟩,⟨(R u113 Z2615 113),Z6719,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3668,(R (R Z7816 u64 64) u128 128),Z300⟩,⟨Z1254,Z4660,Z1254,Z1254⟩,⟨Z1954,Z5619,Z1954,Z1954⟩,⟨Z2779,(R (R Z6910 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z567 12),Z3877,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1401,Z5150,Z1401,Z1401⟩,⟨(R Z2210 u44 44),Z5704,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2934 113),Z7114,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z971 84),Z4382,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1532 93),Z5467,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5796,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3045,(R (R Z7346 u44 44) u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R (R Z7716 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1160,(R (R Z4557 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1822,(R (R Z5562 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2662,Z6797,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z365 8),Z3735,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1327,Z4698,Z1327,Z1327⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨Z2817,Z6984,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z709 80),Z4146,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1420,Z5174,Z1420,Z1420⟩,⟨Z2241,(R (R Z5725 u39 39) u103 103),Z2241,Z2241⟩,⟨Z2968,Z7148,Z2968,Z2968⟩⟩,⟨⟨(R u84 Z1028 84),Z4412,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u93 Z1580 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z5814,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3080,(R (R Z7505 u44 44) u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3540,(R (R Z7748 u44 44) u108 108),(R u84 Z177 84)⟩,⟨Z1192,Z4603,Z1192,Z1192⟩,⟨Z1857,Z5579,Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6836,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3773,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1352,Z4730,Z1352,Z1352⟩,⟨(R (R Z2081 u72 72) u103 103),Z5662,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2846,(R (R Z7019 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z830,Z4178,Z830,Z830⟩,⟨(R u84 Z1457 84),Z5430,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2330 45),(R (R Z5753 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2992,Z7230,Z2992,Z2992⟩⟩,⟨⟨(R u29 Z1051 29),Z4444,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u80 Z1644 80),Z5503,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2528 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3202,(R (R Z7577 u64 64) u128 128),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R (R Z7660 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1121,Z4486,Z1121,Z1121⟩,⟨Z1750,Z5530,Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z5861,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z3616,(R (R Z7795 u64 64) u128 128),Z282⟩,⟨(R Z1223 u20 20),(R (R Z4636 u39 39) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1931,Z5605,Z1931,Z1931⟩,⟨Z2764,(R (R Z6873 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3855,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1385,(R (R Z5119 u39 39) u103 103),Z1385,Z1385⟩,⟨Z2172,Z5688,Z2172,Z2172⟩,⟨(R Z2888 u128 128),Z7085,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z927,Z4354,Z927,Z927⟩,⟨(R u29 Z1504 29),Z5454,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z5781,Z2382,Z2382⟩,⟨Z3030,(R (R Z7292 u64 64) u128 128),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R (R Z7686 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1144,(R (R Z4524 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1799,Z5549,Z1799,Z1799⟩,⟨Z2628,(R (R Z6730 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3679,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u93 Z1286 93),Z4668,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,Z5623,Z1962,Z1962⟩,⟨Z2783,Z6924,Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3881,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1406,Z5160,Z1406,Z1406⟩,⟨Z2215,Z5710,Z2215,Z2215⟩,⟨Z2947,Z7119,Z2947,Z2947⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4390 u39 39) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1536 93),Z5471,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5801,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3049,(R (R Z7355 u44 44) u108 108),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R (R Z7729 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1172,Z4576,Z1172,Z1172⟩,⟨Z1830,Z5567,Z1830,Z1830⟩,⟨Z2666,(R (R Z6811 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3756,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1332,Z4706,Z1332,Z1332⟩,⟨(R u8 Z2046 8),Z5643,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2828,(R (R Z6994 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z722 u77 77),Z4155,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u12 Z1429 12),Z5190,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2302 45),(R (R Z5729 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,(R (R Z7154 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1032 84),Z4420,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u93 Z1592 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3563,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R u1 Z195 1)⟩,⟨Z1196,Z4614,Z1196,Z1196⟩,⟨(R Z1866 u108 108),Z5583,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2720 113),Z6845,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3799,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1356,Z5090,Z1356,Z1356⟩,⟨Z2107,Z5671,Z2107,Z2107⟩,⟨Z2853,(R (R Z7030 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4186,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1470 29),Z5434,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z5759,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2996,Z7234,Z2996,Z2996⟩⟩,⟨⟨(R u93 Z1082 93),Z4454,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5508,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z5835 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7605 u44 44) u108 108),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3333,(R (R Z7666 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1128,Z4496,Z1128,Z1128⟩,⟨Z1756,(R (R Z5534 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z5865,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z3620,(R (R Z7801 u44 44) u108 108),Z292⟩,⟨(R u84 Z1232 84),(R (R Z4640 u39 39) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1945,Z5610,Z1945,Z1945⟩,⟨Z2771,Z6885,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z531 15),Z3863,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R (R Z5130 u39 39) u103 103),Z1390,Z1390⟩,⟨(R Z2183 u108 108),Z5695,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2892 u128 128),Z7098,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4364,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1508 29),Z5459,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z5788,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3034,Z7332,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,Z7691,(R u65 Z69 65)⟩,⟨Z1148,Z4538,Z1148,Z1148⟩,⟨(R Z1812 u103 103),Z5554,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2650 u20 20),Z6740,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3710,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1299 93),Z4678,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,(R (R Z5627 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2787,(R (R Z6958 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3886,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1410,(R (R Z5165 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2232,Z5715,Z2232,Z2232⟩,⟨Z2953,(R (R Z7127 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u84 Z1020 84),Z4397,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5475,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2490 49),Z5806,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3054,(R (R Z7377 u44 44) u108 108),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z7738,(R u65 Z127 65)⟩,⟨Z1181,Z4588,Z1181,Z1181⟩,⟨(R Z1844 u44 44),Z5571,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2670 84),Z6821,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3761,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1337,Z4714,Z1337,Z1337⟩,⟨(R Z2051 u39 39),Z5648,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2836 u103 103),(R (R Z7009 u44 44) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4160 u39 39) u103 103),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u84 Z1441 84),Z5422,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),Z5737,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,(R (R Z7162 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z1036 84),Z4434,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1627 u16 16),Z5495,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2519 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7547 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3572,(R (R Z7768 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1200,Z4620,Z1200,Z1200⟩,⟨(R Z1870 u108 108),Z5587,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2742,Z6853,Z2742,Z2742⟩⟩,⟨⟨Z502,Z3820,Z502,Z502⟩,⟨Z1360,Z5096,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2864 u64 64),Z7045,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4316,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5439,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2338 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3000,Z7254,Z3000,Z3000⟩⟩,⟨⟨Z1095,Z4462,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5513 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z5844,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39994 ok39994)
