import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29780 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3309933) (lf 548875) (lf 548875)) (node (lf 8191210140077751713934) (lf 10200924184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115490054320) (lf 10403086356) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 918817891968114712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 7084369466302363254814) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012041) (lf 1062939682415673380) (lf 15638012041) (lf 15638012041)) (node (lf 130307430383788) (lf 8781478923887937257494) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 44533509398541) (lf 112161125400622) (lf 44533509398541) (lf 44533509398541)) (node (lf 103916265447589) (lf 7822320306140008218676) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329702032) (lf 1130538759688732742) (lf 123159329702032) (lf 123159329702032)) (node (lf 3260675) (lf 134156257230956) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 1144030864524427348) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 828747552714588168) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 8781397851398063046664) (lf 1810587) (lf 1810587)) (node (lf 3506491) (lf 8707800059272789360708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 7896107267041817853976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 747682760361295894) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 8707908115977032499214) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 918841536836894748) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060967) (lf 117658348077086) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 1130533259983028262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13724904574675183108148) (lf 127554355527716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 792713258540826760) (lf 12080021539) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424633159703) (lf 7896107283534492270646) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 1130537662861443182) (lf 14295802005) (lf 14295802005)) (node (lf 3490065) (lf 8781478931584518651940) (lf 3490065) (lf 3490065))) (node (node (lf 1253401) (lf 5756068777307456864272) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 8560172030501967134728) (lf 761941) (lf 761941)) (lf 3375433))) (node (node (node (lf 13221601413) (lf 711647910458277904) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 7527046286976412385308) (lf 7046832167) (lf 7046832167)) (node (lf 44535120453701) (lf 11141341222) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 135249863294996) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 900806791725080606) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 7822338316140471222316) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 1062946279485440048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372058511608756486326) (lf 114361021104176) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004497941) (lf 954870336271843392) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 116561118134336) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 82472499068936) (lf 135804116164759) (lf 135804116164759)) (node (lf 3440927) (lf 8707908129171172032550) (lf 3440927) (lf 3440927))) (node (node (lf 10268876937) (lf 900799095143514128) (lf 10268876937) (lf 10268876937)) (node (lf 12953559213) (lf 1044920335097200652) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 9003056017858387312648) (lf 778327) (lf 778327)) (lf 3375445))) (node (node (node (lf 11208351879) (lf 1144003925214478352) (lf 11208351879) (lf 11208351879)) (node (lf 3020251147) (lf 112160655638556) (lf 3020251147) (lf 3020251147)) (node (lf 110514274869385) (lf 15838961772) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 9076897043945958047764) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365063) (lf 107213926809644) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 918844280247222318) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1130517868833275972) (lf 6510223437) (lf 6510223437)) (node (lf 2089087) (lf 129755526299716) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 954875282128011340) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 123159664394326) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101141145) (lf 130851011411976) (lf 15101141145) (lf 15101141145)) (node (lf 3506479) (lf 7305793459875714990136) (lf 3506479) (lf 3506479))) (node (node (lf 990878240020267148) (lf 139647641436176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 1130500273023090702) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 8707601870102859120652) (lf 123709958095056) (lf 123709958095056)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 7379508360984463310872) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 792718756500865044) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 135249460641806) (lf 1990819) (lf 1990819))) (node (node (lf 900803498022609030) (lf 10939990040) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577765) (lf 100066161770526) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 1130500274633703462) (lf 15772262603) (lf 15772262603)) (node (lf 139654017663206) (lf 8560172038198548529174) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10035389090457605750792) (lf 1335342) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 6936804533563976614036) (lf 7896161325630509187124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1071971070926241872) (lf 14430134419) (lf 14430134419)) (node (lf 3482023) (lf 135256305746036) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 891797947497889800) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 7305703361494888349704) (lf 1826971) (lf 1826971)) (node (lf 3440961) (lf 8707800060372300988486) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1130511268676403222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 7674521155976508391444) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017453136398098436) (lf 1008892084880957468) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91276186993368266130636814) (lf 864785690750468140) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 1130537658029604902) (lf 130305886871749) (lf 130305886871749)) (node (lf 1103514964915290292) (lf 135250937036836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936845489248239752) (lf 954863187500105782) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93696104703966975552176150) (lf 7896161326730020814902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003847) (lf 8707493781512778776584) (lf 65426781003847) (lf 65426781003847)) (node (lf 3375385) (lf 9003056033251550101540) (lf 3375385) (lf 3375385))) (node (node (lf 31337759285257) (lf 8264825971336519286800) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 16845471756) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 7674737322161552801800) (lf 761885) (lf 761885)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 864770297789153296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825606693) (lf 7084360458003596869660) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453641) (lf 12349300792) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 7305739396888977145876) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 954852741804097566) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477585) (lf 117659287601196) (lf 4362477585) (lf 4362477585)) (node (lf 5436399631) (lf 1130538758212337712) (lf 5436399631) (lf 5436399631)) (node (lf 16577798329) (lf 134152230699056) (lf 16577798329) (lf 16577798329))) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 7674521149379438624776) (lf 15101255893) (lf 15101255893)) (node (lf 3309861) (lf 7305739412282139934768) (lf 3309861) (lf 3309861))) (node (node (lf 253979) (lf 98965710602256) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1071941932861472780) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 81373255860236) (lf 778271) (lf 778271)) (lf 3490133))) (node (node (node (lf 13356032135) (lf 711652308504789016) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 16375513115) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 107762206408726) (lf 16040943819) (lf 16040943819))) (node (node (lf 86871083442314) (lf 864785690951942188) (lf 86871083442314) (lf 86871083442314)) (node (lf 31339638579221) (lf 14362001454) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223377) (lf 1130533261996294212) (lf 6510223377) (lf 6510223377)) (node (lf 1148555360443678910) (lf 127556637229126) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6641530511650192507012) (lf 963882483530252364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 1130480481410842632) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 6493992579054663139336) (lf 778333) (lf 778333)) (node (lf 3424565) (lf 7674737348549831868472) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1130511268139532302) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 8781713105571002810380) (lf 876611) (lf 876611)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 3557138469) (lf 7379517368183718068248) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 1044920335634071572) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 8560027918612425900046) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 1143997876692082712) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 7527172388865490616350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710789) (lf 1130511269750145062) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 8560226081394077073430) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697059469) (lf 878301994975412276) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1071984265065775208) (lf 64327135043605) (lf 64327135043605)) (node (lf 3211529) (lf 8707610890496253411364) (lf 3211529) (lf 3211529))) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 1044920334828765192) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 7231952413996934955016) (lf 1663131) (lf 1663131)) (node (lf 3178821) (lf 8781713137456840015942) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 9371954879332323426328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 1130531059885998102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 1144000075715338268) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122137102) (lf 7527082324569524437036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 882802294390292528) (lf 114912724033677) (lf 114912724033677)) (node (lf 13798732086116386390102) (lf 114360350015526) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672278) (lf 6789041405042750504968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3375389) (lf 8560081975002093977638) (lf 3375389) (lf 3375389))) (node (node (lf 1261038683667218440) (lf 86871082516496) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 532541) (lf 1130494775330652172) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 9002902895471056437256) (lf 14832804045) (lf 14832804045)) (lf 3539277))) (node (node (node (lf 2617319431) (lf 954842291477438480) (lf 2617319431) (lf 2617319431)) (node (lf 7046897701) (lf 7084369465202851627036) (lf 7046897701) (lf 7046897701)) (node (lf 57729259970569) (lf 16845930564) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7674728321559367811092) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582788) (lf 963877533244899358) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879678096) (lf 12080021550) (lf 11879678096) (lf 11879678096)) (node (lf 12322920488879407054918) (lf 1130512370469748792) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007225) (lf 114361557975096) (lf 2007225) (lf 2007225))) (node (node (lf 117108257235091) (lf 954873083104755784) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 139651399532616) (lf 1515577) (lf 1515577)) (node (lf 15101255833) (lf 91268592222216) (lf 15101255833) (lf 15101255833)) (node (lf 3391789) (lf 9002839867066505691184) (lf 3391789) (lf 3391789))) (node (node (lf 1269899) (lf 109960827043856) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 698140415144149006) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 101164465455116) (lf 15101321375) (lf 15101321375)) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 819744752580083736) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 819741997224280094) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 747687708499165220) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 129752439291926) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 954857689941966892) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 17046683694) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632368042000) (lf 1130517868967493702) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1040481) (lf 127557308317776) (lf 1040481) (lf 1040481))) (node (node (lf 7822230220957683957892) (lf 13690830915) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 1130485978969063432) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 8707601867903835865096) (lf 680011) (lf 680011)) (node (lf 3408183) (lf 8707908139066776682552) (lf 3408183) (lf 3408183))) (node (node (lf 10551960982613777399830) (lf 7379409281792660979736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 1130517865209397262) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 7305586271203111387150) (lf 1925349) (lf 1925349)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 810742502000967812) (lf 7822284261949826400280) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 1130537656821645332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 6789149494732342476814) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 878307490923020316) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 112160789856286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 1130517866820010022) (lf 59928820162573) (lf 59928820162573)) (node (lf 16309182643) (lf 101166076067876) (lf 16309182643) (lf 16309182643))) (node (node (lf 97316510998665) (lf 918833290969448500) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424767508531) (lf 7896071254737473241142) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916741) (lf 1071986464089030764) (lf 14295916741) (lf 14295916741)) (node (lf 3375377) (lf 9002803831672416895012) (lf 3375377) (lf 3375377))) (node (node (lf 7895918115861830975622) (lf 17046683683) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 1071941932593037320) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 8707691939896383438856) (lf 6510321741) (lf 6510321741)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 878285499884830736) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 7895918118056491204636) (lf 2617548809) (lf 2617548809)) (node (lf 1035937878814244998) (lf 1130537656955863062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 127553281785876) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 819744752982736926) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 936845489918836784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114783959) (lf 135251071254566) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 7231790284410349322248) (lf 14430134423) (lf 14430134423)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077))) (node (node (lf 10268893333) (lf 8264916043329066860560) (lf 10268893333) (lf 10268893333)) (node (lf 4094009373) (lf 1130511268005314572) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 8781587002582412951560) (lf 1826911) (lf 1826911)) (lf 3457359))) (node (node (node (lf 10134560903) (lf 1008885487811190800) (lf 10134560903) (lf 10134560903)) (node (lf 7046832137) (lf 7822284264148849655836) (lf 7046832137) (lf 7046832137)) (node (lf 12101532530700077006856) (lf 13959913552) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 8560181044298291658772) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 1144003926154002462) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 12214255662) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407022094) (lf 1071957876786708536) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2056435) (lf 135252279214136) (lf 2056435) (lf 2056435))) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 139651667968076) (lf 4362543159) (lf 4362543159)) (node (lf 15101239449) (lf 108860778528776) (lf 15101239449) (lf 15101239449)) (node (lf 3522861) (lf 7674737344151785357360) (lf 3522861) (lf 3522861))) (node (node (lf 85837127663780156267462668) (lf 116557896908816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 738675560569667598) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (lf 3391835))) (node (node (node (lf 84122371432583) (lf 900809545872900120) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421184014633310388236) (lf 10603577374) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595131529) (lf 882795697320525860) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 6789149499130388987926) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44531361898505) (lf 13087637548) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 100067638165556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085524113) (lf 1071965573368102982) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 129757942218856) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 1008922871206674499) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 747682759421771784) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 7231871349203642138632) (lf 1827037) (lf 1827037)) (node (lf 3359035) (lf 8707755023276515573828) (lf 3359035) (lf 3359035))) (node (node (lf 855771350710796430) (lf 8264916047727113371672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 1071941932995690510) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 96766553096206) (lf 1925351) (lf 1925351)) (lf 3309929))))) (node (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (node (lf 303139) (lf 1143997876691910680) (lf 303139) (lf 303139)) (node (lf 565315) (lf 16845537300) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 127552879132686) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 918841536568459288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 7379517371482252951582) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 1130533259848810532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 9076626829067826954262) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 117660831105070) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973625493) (lf 7896107282434980642868) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1044949473161969744) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 135255768875116) (lf 3318163) (lf 3318163))) (node (node (lf 87421443301511) (lf 1144030862041055299) (lf 87421443301511) (lf 87421443301511)) (node (lf 516139) (lf 1130504670667014152) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9002758780282980319240) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 9002947964452679057476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 792718756635082774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 8781713106670514438158) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 123155906297886) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 1071947981182058534) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662517) (lf 129753378816036) (lf 16443662517) (lf 16443662517))) (node (node (lf 936828446616682632) (lf 12080930868) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 109963377180726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 1130538762373087342) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227925) (lf 8560181053094384680996) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 5829855753602429288464) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 698139315498287116) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 8707745983091911983112) (lf 6241820701) (lf 6241820701)) (lf 3424585))) (node (node (node (lf 11074183301) (lf 878288798419763216) (lf 11074183301) (lf 11074183301)) (node (lf 3825524745) (lf 94568469331996) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 16845684774) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 9002758786880050085908) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 900827138461597726) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 112161729380396) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 1130533260654116912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896681) (lf 127555160834096) (lf 16577896681) (lf 16577896681))) (node (node (lf 46731190542357) (lf 963877535526600768) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 117660629778496) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 6789077433839769534472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3473695) (lf 9003056034351061729318) (lf 3473695) (lf 3473695))) (node (node (lf 12416393353) (lf 1008885487811018768) (lf 12416393353) (lf 12416393353)) (node (lf 12953559197) (lf 1130531059214909452) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 8781713103371979554824) (lf 8523604055) (lf 8523604055)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 1143993478645571600) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 7896161312436369653788) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 16846258284) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 91269531746326) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 711647915559436422) (lf 810742501865848876) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 13422362670) (lf 16308936883) (lf 16308936883)) (node (lf 5436448785) (lf 1044942876092203076) (lf 5436448785) (lf 5436448785)) (node (lf 8523800687) (lf 130855037943876) (lf 8523800687) (lf 8523800687))) (node (node (lf 99516339626117) (lf 954875276826345539) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 139652339056726) (lf 3825639449) (lf 3825639449)) (node (lf 1843353) (lf 134149546344456) (lf 1843353) (lf 1843353)) (node (lf 3522863) (lf 7674728341350577111096) (lf 3522863) (lf 3522863))) (node (node (lf 990895282651873428) (lf 6346382606463792283672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 828747553117241358) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 7305739392490930634764) (lf 843877) (lf 843877)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3228021) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 7896017195049270280216) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 828747553519894548) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 6125057700878335901710) (lf 1597603) (lf 1597603))) (node (node (lf 900803498022609028) (lf 10201096216) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511117) (lf 7527136360068471586846) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 828753601303609382) (lf 13758980235) (lf 13758980235)) (node (lf 16040935654) (lf 8707745990788493377558) (lf 16040935654) (lf 16040935654))) (node (node (lf 10035389090457605734408) (lf 548910) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759972) (lf 116560312827956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1130534362313244752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 14362894422) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 1130512367248523272) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 7674638242969750470664) (lf 2056403) (lf 2056403)) (node (lf 3473729) (lf 9002947965552190685254) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 100066766635142) (lf 8265105198911463276568) (lf 100066766635142) (lf 100066766635142)) (node (lf 8412670172895966150788) (lf 891797948437413910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9002686729286012026900) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 918828887084220460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 1130538757541249062) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 96768163708966) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 954863182198366262) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 116560447045686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 78074452492296) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408153) (lf 8781713118765142343716) (lf 3408153) (lf 3408153))) (node (node (lf 10330428896601853558792) (lf 83572547584016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 738675560435449868) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 8560181037701221892104) (lf 15101305045) (lf 15101305045)) (lf 3440973))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1105927) (lf 1105927)) (node (lf 3288637449) (lf 7379508363183486566428) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 16845832248) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 7674674278363839266836) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 954849988058832926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 123156845821996) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747471) (lf 882806692436803640) (lf 7449747471) (lf 7449747471)) (node (lf 2023609) (lf 135251742343216) (lf 2023609) (lf 2023609))) (node (node (lf 83418980840614172431630340) (lf 13087801408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150857) (lf 8559964864919107715080) (lf 14430150857) (lf 14430150857)) (node (lf 3326245) (lf 8560118009296671146032) (lf 3326245) (lf 3326245))) (node (node (lf 1286299) (lf 8264961079325340647440) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 1130534357749841932) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 90169349013516) (lf 8523603999) (lf 8523603999)) (lf 3539285))) (node (node (node (lf 7305658333200028598407) (lf 774708756306296856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 139648446742556) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512009) (lf 16375832692) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 108861718052886) (lf 16040943787) (lf 16040943787))) (node (node (lf 86871083442310) (lf 878307491996762156) (lf 86871083442310) (lf 86871083442310)) (node (lf 64324987412517) (lf 1144031961552699438) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 1071964473856475204) (lf 44535388905489) (lf 44535388905489)) (node (lf 1148555360443547838) (lf 129755660517446) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7822122132367603810436) (lf 1008918473160097859) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 698136016694919176) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 6789140484234552836104) (lf 761939) (lf 761939)) (node (lf 3506485) (lf 8560181064089500958776) (lf 3506485) (lf 3506485))) (node (node (lf 34636696838159) (lf 85772107743256) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 891797947900542990) (lf 17114325151) (lf 17114325151)) (node (lf 942147) (lf 81373390077966) (lf 942147) (lf 942147)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 8264961083723387158552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 1130531059751780372) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8707601871202370748430) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 1144021517937393688) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 7896107270340352737310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 891803996086911014) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 8707908120375079010326) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316511015049) (lf 864790088998453300) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424645268) (lf 7379562420672666271798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 1130534363923857512) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3326217) (lf 9002758795676143108132) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 1130531058946473992) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 7305739390291907379208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195205) (lf 8781713142954398154832) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 139648178307096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 1130533258909286422) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 107762072190996) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 774706001822973982) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943849737030778894) (lf 7822230229749414133804) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 1130511270421233712) (lf 130306960629957) (lf 130306960629957)) (node (lf 13798700558169410289718) (lf 127554489745446) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 8781289765007005958152) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3391773) (lf 9002803832771928522790) (lf 3391773) (lf 3391773))) (node (node (lf 1261038683667202056) (lf 774698303832293392) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4094074925) (lf 792718755963994124) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 9076689871766028861448) (lf 14832803997) (lf 14832803997)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 963859940119330832) (lf 4764803079) (lf 4764803079)) (node (lf 7046733833) (lf 7527091322972686172188) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874249) (lf 13288128539) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 8560172037099036901396) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 1008893184392585246) (lf 1171471) (lf 1171471)) (node (lf 105564995944592) (lf 864791188308672558) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322848423588385046542) (lf 936849887965347896) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1908921) (lf 127555697705016) (lf 1908921) (lf 1908921))) (node (node (lf 99516339626131) (lf 954873085252239432) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 116561923440716) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761481) (lf 96766150443016) (lf 1761481) (lf 1761481)) (node (lf 3440941) (lf 9076626843361478115376) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 112159850332176) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 1130485979371716622) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 107761535320076) (lf 17114587351) (lf 17114587351)) (lf 3473751))) (node (node (node (lf 4899086345) (lf 819738699561877528) (lf 4899086345) (lf 4899086345)) (node (lf 59926403915789) (lf 864777994169073694) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 792723704772952100) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 130851950936086) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 1008900880973979692) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 7084369478396991160372) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 1044943975603830854) (lf 123709085556937) (lf 123709085556937)) (node (lf 1040449) (lf 129756331606096) (lf 1040449) (lf 1040449))) (node (node (lf 7822230220957885309060) (lf 13691805772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 10402988040) (lf 106115288703129) (lf 106115288703129)) (node (lf 679963) (lf 9002749773083725561864) (lf 679963) (lf 679963)) (node (lf 3424567) (lf 8781695115361749106744) (lf 3424567) (lf 3424567))) (node (node (lf 10551960982613777399822) (lf 8264852997332330070040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389105) (lf 1044920335231418382) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 8781325797102559870990) (lf 1990885) (lf 1990885)) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 1026919682631049378) (lf 8265006119719660945432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 10403102742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 6789194530728616263694) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888523) (lf 900805692213452828) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189349415) (lf 9371864810638310735902) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 1044926383417786406) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 107763145932836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 954862087988478004) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638441930791) (lf 8265006136212335362102) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916693) (lf 1130534364192292972) (lf 14295916693) (lf 14295916693)) (node (lf 3408145) (lf 7305739405685070168100) (lf 3408145) (lf 3408145))) (node (node (lf 7896026205551489900690) (lf 17046986878) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 1130534357481406472) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 8781478916191355863048) (lf 794717) (lf 794717)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 734172510832263184) (lf 13221568645) (lf 13221568645)) (node (lf 7046750245) (lf 8264852999531353325596) (lf 7046750245) (lf 7046750245)) (node (lf 8486466154191170060422) (lf 11007123492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 129752305074196) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293082253) (lf 819741998096760862) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365777) (lf 105564659515436) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 1130517867491098672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783927) (lf 101166881374256) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944596496403) (lf 918839882200670272) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669463) (lf 7896125303430559924288) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038151) (lf 7305577260705321746440) (lf 14967038151) (lf 14967038151)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845))) (node (node (lf 101715094462601) (lf 94567664025616) (lf 101715094462601) (lf 101715094462601)) (node (lf 499757) (lf 891797947766325260) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 9002947931467330224136) (lf 6510338135) (lf 6510338135)) (lf 3490127))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 7046897673) (lf 105563585773596) (lf 7046897673) (lf 7046897673)) (node (lf 114912455614661) (lf 16846028880) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 8781541973183208931348) (lf 7047258185) (lf 7047258185))) (node (node (lf 25840603750407) (lf 1144001175226966046) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 1144014369366392878) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879004368910) (lf 1130534360702631992) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427))) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 117661971955796) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745097) (lf 114358336749576) (lf 1745097) (lf 1745097)) (node (lf 3359023) (lf 8560181059691454447664) (lf 3359023) (lf 3359023))) (node (node (lf 103914386137229) (lf 117657408552976) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 747682759824424974) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 129751768203276) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440987))) (node (node (node (lf 84122371432581) (lf 900803493190197272) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238059478307651596) (lf 1144001175226794014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077641) (lf 891802896575283236) (lf 15638077641) (lf 15638077641)) (node (lf 1067481769849749676) (lf 8707610882799672016918) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398543) (lf 1144008874291871788) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025196665124454420) (lf 7822284277342989189172) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 1130534361642156102) (lf 123159329734856) (lf 123159329734856)) (node (lf 3187075) (lf 130857453863016) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 14227767331) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845495992472) (lf 1130494775062216712) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 7674593206973476683784) (lf 1810643) (lf 1810643)) (node (lf 3391803) (lf 9002902928456405270596) (lf 3391803) (lf 3391803))) (node (node (lf 999886538786652302) (lf 94568200896536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 1130534357884059662) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 101164599672846) (lf 1990887) (lf 1990887)) (lf 3195245))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 581699) (lf 747682760227078164) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 129751902421006) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 954852741401444376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 7527091324072197799966) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1071946881670430756) (lf 1663051) (lf 1663051)) (node (lf 8523735147) (lf 7305793441184017317910) (lf 8523735147) (lf 8523735147))) (node (node (lf 10035244958226898321416) (lf 123151745310766) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 109963242962996) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1130531063778312272) (lf 14430150867) (lf 14430150867)) (node (lf 3350935) (lf 134156391448686) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 1144030866671910996) (lf 100615985504407) (lf 100615985504407)) (node (lf 417835) (lf 882790748243132424) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 6789194527430081380360) (lf 1827019) (lf 1827019)) (node (lf 3375425) (lf 9076734940747651481668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 3691372583) (lf 9371846792941266337816) (lf 3691372583) (lf 3691372583)) (node (lf 7822338331541218279556) (lf 1130500273559961622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 82473304375316) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000833945388945089052676) (lf 954870333855924252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 9371954882630858309662) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 1130534359494672422) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547829) (lf 130852890460196) (lf 16443547829) (lf 16443547829))) (node (node (lf 936845489248256140) (lf 1144013272338382900) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730989123407855654) (lf 7896125297933001785398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 76974940848136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 8781541981979301953572) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301653) (lf 6346364587667236257808) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 1130484879725854732) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 9002893888271801679880) (lf 761933) (lf 761933)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 810737552788455440) (lf 13221666949) (lf 13221666949)) (node (lf 7046897703) (lf 1008892084880785436) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 11812429872) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 7231916391796985692180) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 918823944785068062) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 9371864818334892130348) (lf 3288702993) (lf 3288702993)) (node (lf 5436432455) (lf 1071953478740197424) (lf 5436432455) (lf 5436432455)) (node (lf 2023669) (lf 129754184122416) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 1008911876090257472) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 7231799291609604079624) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490079) (lf 8781713119864653971494) (lf 3490079) (lf 3490079))) (node (node (lf 828746454143238280) (lf 9664053264) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1062934733606715404) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 78074720927756) (lf 6376054815) (lf 6376054815)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 734172511369134104) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 116558702215196) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 15973179502) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 96767089967126) (lf 7449976939) (lf 7449976939))) (node (node (lf 711647915559436422) (lf 878301994438541356) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 13690830894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 1130531062973005892) (lf 6510223433) (lf 6510223433)) (node (lf 14093884494345342271550) (lf 135253084520516) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108525670533) (lf 954875284275494988) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543129) (lf 139653010145376) (lf 4362543129) (lf 4362543129)) (node (lf 1646745) (lf 135249057988616) (lf 1646745) (lf 1646745)) (node (lf 3375413) (lf 8560172056890246201400) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651873420) (lf 7084252369413516525592) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 1130504671069667342) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 8707691942095406694412) (lf 827427) (lf 827427)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 891797948303196180) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 6789140487533087719438) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 8265006123018195828766) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1130504672680280102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17047609578) (lf 7674737329858134196246) (lf 17047609578) (lf 17047609578))) (node (node (lf 79724190736521) (lf 139648916504622) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 117659824472116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1062977065811017832) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 6789149506826970382372) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 1144031961552699459) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 936833943771676680) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 8560081958509419560968) (lf 1728667) (lf 1728667)) (node (lf 3506497) (lf 9076734941847163109446) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375714) (lf 117657945423896) (lf 126456052375714) (lf 126456052375714)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 90169885884436) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 10469531676) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957880799342247591950) (lf 1008900880973807660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301381) (lf 828759098861748272) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826975260759) (lf 101166210285606) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10134659219) (lf 963870381587324982) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 8265105215404137693238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248672326) (lf 6051171642093026263048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3424537) (lf 6789194543922755797030) (lf 3424537) (lf 3424537))) (node (node (lf 1261021641035644936) (lf 85771570872336) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575917) (lf 1130493675819008012) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 8707754990291166740488) (lf 15101305037) (lf 15101305037)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 918841536031588368) (lf 1006706695) (lf 1006706695)) (node (lf 7046832165) (lf 7896017197248293535772) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874309) (lf 13153894427) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 8781478922788425629716) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582794) (lf 963859941058854942) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 9371954890327439704108) (lf 105564995944592) (lf 105564995944592)) (node (lf 5033746447) (lf 1130511270958104632) (lf 5033746447) (lf 5033746447)) (node (lf 2007273) (lf 107764488110136) (lf 2007273) (lf 2007273))) (node (node (lf 86321931657363) (lf 1144019866924638272) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 117661166649416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761493) (lf 9076473698983914684424) (lf 1761493) (lf 1761493)) (node (lf 3326247) (lf 8707691961886615994416) (lf 3326247) (lf 3326247))) (node (node (lf 1302683) (lf 100065222246416) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 1098963530625744908) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 91268860657676) (lf 15101321431) (lf 15101321431)) (lf 3359063))) (node (node (node (lf 1122313) (lf 810737553325326360) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 7084324430306089467934) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 16510050422) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 114359276273686) (lf 1941613) (lf 1941613))) (node (node (lf 86871016292486) (lf 918828892922937388) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987412501) (lf 15033172014) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 1130534361507938372) (lf 53331750395921) (lf 53331750395921)) (node (lf 1148555359906676926) (lf 130855172161606) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7822230220957885309074) (lf 13690830883) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719513) (lf 1130481580922486792) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 7305649318299359805448) (lf 761883) (lf 761883)) (node (lf 3522869) (lf 8781541992974418231352) (lf 3522869) (lf 3522869))) (node (node (lf 10551816850382935736334) (lf 711652307095502872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 1130512367651176462) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 82472901722126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 100065759117336) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1130533258775068692) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 8781388847497343172622) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 711654507528044572) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 109961766567966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 1130512369261789222) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 900818892459933748) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 7527136373262611120182) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 1130537662458789992) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3195149) (lf 6789194542823244169252) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 1062934733338279944) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7674674271766769500168) (lf 1810525) (lf 1810525)) (node (lf 3227973) (lf 8781713156148537688168) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3211649) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 6715326497336932417564) (lf 3288653861) (lf 3288653861)) (node (lf 1035945575462789314) (lf 1071941933532561430) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 108861583835156) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 878296495940796446) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450033) (lf 98967589650476) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 891809493645049904) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783987) (lf 129753513033766) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 1144014371850010678) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 7527172407557188288576) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 5534689829625983565832) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3440925) (lf 7231952430489609371686) (lf 3440925) (lf 3440925))) (node (node (lf 84122774184073) (lf 7084324422609508073488) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 1130500272888872972) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 8560226073697495678984) (lf 14832738461) (lf 14832738461)) (lf 3408207))) (node (node (node (lf 4764917767) (lf 963849490866397200) (lf 4764917767) (lf 4764917767)) (node (lf 3825606665) (lf 7896026204447548293148) (lf 3825606665) (lf 3825606665)) (node (lf 12101424440460528091144) (lf 13288824902) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781927) (lf 9076680871163843870740) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (node (lf 12886352016) (lf 963870381587218478) (lf 12886352016) (lf 12886352016)) (node (lf 12322920481182422974478) (lf 1044936279022436408) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 135256306679992) (lf 129754720993336) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108525670547) (lf 963880277192015939) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 117661435084876) (lf 3825655861) (lf 3825655861)) (node (lf 1761433) (lf 101164197019656) (lf 1761433) (lf 1761433)) (node (lf 3457325) (lf 7305793455477668479024) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038606868) (lf 9371864802941729341456) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 10403037198) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 108861046964236) (lf 14967038111) (lf 14967038111)) (lf 3490135))) (node (node (node (lf 4899151881) (lf 864780748853870616) (lf 4899151881) (lf 4899151881)) (node (lf 90671650296583557193433100) (lf 900806791724908574) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012101) (lf 1130500274499485732) (lf 15638012101) (lf 15638012101)) (node (lf 130307497500845) (lf 135249997512726) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 11544059948) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 7527091336166825705524) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 1130531063107223622) (lf 114912724066449) (lf 114912724066449)) (node (lf 794689) (lf 130855843250256) (lf 794689) (lf 794689))) (node (node (lf 1237015) (lf 1144026463994478659) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 16845438984) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 6494001586253917896712) (lf 614427) (lf 614427)) (node (lf 3473719) (lf 7674737355146901635140) (lf 3473719) (lf 3473719))) (node (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557171377) (lf 1130531059349127182) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 90169483231246) (lf 1876163) (lf 1876163)) (lf 3211625)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 105563317338136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 16845553686) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 8781478919489890746382) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 900827138327379996) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189349391) (lf 116558836432926) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 1130531060959739942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 108862657576996) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559501) (lf 963869282075697204) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 1130537662727225452) (lf 14832803989) (lf 14832803989)) (node (lf 3440913) (lf 8560118002699601379364) (lf 3440913) (lf 3440913))) (node (node (lf 7896026202252887867526) (lf 17046683715) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 1130537656016338952) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 7305793433487435923464) (lf 6510321693) (lf 6510321693)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 702640711203520528) (lf 10000375941) (lf 10000375941)) (node (lf 3825606695) (lf 86871887822876) (lf 3825606695) (lf 3825606695)) (node (lf 1035945575395639430) (lf 16845668388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 130851816718356) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479126669) (lf 864777994370547742) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 7527172396562072010796) (lf 4362477615) (lf 4362477615)) (node (lf 8707800064226900869260) (lf 1044931880975925296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577650871) (lf 107763951239216) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 918841539252813888) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 112163071557696) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 7674512142180183867400) (lf 16577650887) (lf 16577650887)) (node (lf 3359007) (lf 8781478932684030279718) (lf 3359007) (lf 3359007))) (node (node (lf 10268893321) (lf 819734300642885648) (lf 10268893321) (lf 10268893321)) (node (lf 499741) (lf 1130512367516958732) (lf 499741) (lf 499741)) (node (lf 794719) (lf 9076734907762302648328) (lf 794719) (lf 794719)) (lf 3539279))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 7822320292945868685340) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 15570526312) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059760200) (lf 8560226080294565445652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154370575) (lf 1144021518340046878) (lf 3154370575) (lf 3154370575)) (node (lf 3691405331) (lf 1008911876090232878) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 891820488761327684) (lf 1712209) (lf 1712209)) (node (lf 958573) (lf 114362363281476) (lf 958573) (lf 958573))) (node (node (lf 117108525703317) (lf 1144024264971190339) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655833) (lf 123159530176596) (lf 3825655833) (lf 3825655833)) (node (lf 1745049) (lf 127552476479496) (lf 1745049) (lf 1745049)) (node (lf 3408175) (lf 8781541988576371720240) (lf 3408175) (lf 3408175))) (node (node (lf 121506572181645) (lf 123154966773776) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341871) (lf 1130494775464869902) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 130851279847436) (lf 15101321425) (lf 15101321425)) (lf 3473755))) (node (node (node (lf 110510650499205) (lf 900827138058944536) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238057828838834188) (lf 7084360459103108497438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399305) (lf 1130512369127571492) (lf 14027399305) (lf 14027399305)) (node (lf 130307833036972) (lf 7305739397988488773654) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 26939175837705) (lf 107214597963822) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 8265006135112823734324) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912656949392) (lf 1098987171132375110) (lf 114912656949392) (lf 114912656949392)) (node (lf 3195139) (lf 135255500439656) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 792718755695558664) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 8560036922513145774088) (lf 1810635) (lf 1810635)) (node (lf 3440955) (lf 9076689904751377694788) (lf 3440955) (lf 3440955))) (node (node (lf 999903581552459926) (lf 900803493190025240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304816) (lf 1130537656418992142) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 107761669537806) (lf 1892547) (lf 1892547)) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 7084360455804573614104) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1130494775867523092) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 130851414065166) (lf 1990851) (lf 1990851))) (node (node (lf 900803497552822404) (lf 963853888912908312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390243469) (lf 8264961087021922041886) (lf 97318390243469) (lf 97318390243469)) (node (lf 630859) (lf 792724804284579878) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 7674728322658879438870) (lf 8523735087) (lf 8523735087))) (node (node (lf 10035389090457605750796) (lf 376867) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 1062963871671484496) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 135255903092846) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 14362632278) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584834534455200006170) (lf 1130511267736879112) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 7231916385199915925512) (lf 2056415) (lf 2056415)) (node (lf 3408193) (lf 8560226107782356140102) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 3691307015) (lf 112160387203096) (lf 3691307015) (lf 3691307015)) (node (lf 8412634141899923931268) (lf 828747553654112278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 7305586274501646270484) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 963856087936163868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 139648580960286) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 1098969578946330662) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443416757) (lf 134151425392676) (lf 16443416757) (lf 16443416757))) (node (node (lf 936845489248256136) (lf 900819985864613942) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93696104730989123407855638) (lf 112162400469046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 6789032397843495747592) (lf 1761367) (lf 1761367)) (node (lf 3326229) (lf 8707908128071660404772) (lf 3326229) (lf 3326229))) (node (node (lf 31337759301641) (lf 684626311284719632) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 10403020812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 9076680864566774104072) (lf 6241755165) (lf 6241755165)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 819744752043212816) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 10469359644) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 16845766704) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 7231952420594004721684) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 918821190502998046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 116559775957036) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747527) (lf 1130534360165761072) (lf 7449747527) (lf 7449747527)) (node (lf 2023657) (lf 130853695766576) (lf 2023657) (lf 2023657))) (node (node (lf 29139004465157) (lf 12886237248) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 7305586267904576503816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522847) (lf 7231952435987167510576) (lf 3522847) (lf 3522847))) (node (node (lf 237595) (lf 8264952072126085890064) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1130533258238197772) (lf 12685058205) (lf 12685058205)) (node (lf 1040479) (lf 8707502790911056789516) (lf 1040479) (lf 1040479)) (lf 3473749))) (node (node (node (lf 13355901063) (lf 702645109250031640) (lf 13355901063) (lf 13355901063)) (node (lf 1053936882281627786) (lf 117658213859356) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 16846274670) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 101165136543766) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174434898054) (lf 864785697394393132) (lf 79174434898054) (lf 79174434898054)) (node (lf 1482805) (lf 14227767342) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 1062957274601717828) (lf 5436416017) (lf 5436416017)) (node (lf 1148555360443678942) (lf 114362497499206) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117110136348821) (lf 963882476215304259) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 698134917183275016) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008923978503880856) (lf 6125057697579801018376) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3391797) (lf 9076680890955053170744) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 7379400274593406222360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 882790748645785614) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 8707908114877520871436) (lf 942183) (lf 942183)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1130512368053829652) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 7305649321597894688782) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 1144003925751349272) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 105563719991326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 882796796832153638) (lf 1679437) (lf 1679437)) (node (lf 17047609574) (lf 8560181045397803286550) (lf 17047609574) (lf 17047609574))) (node (node (lf 97316511015053) (lf 819754092724666420) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158293) (lf 1130533264412213352) (lf 64327135158293) (lf 64327135158293)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532435) (lf 1144031966183538774) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 1130517864806744072) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 9002803816279254106120) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 8707908146763358076998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 126455045701766) (lf 123155503644696) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839069255) (lf 1044920335768289302) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 96766955749396) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 13087506460) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 11543101484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 1130504673351368752) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975031351) (lf 107763280150566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 1008906378532118582) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617996332616565440534) (lf 6124958618387998687240) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3490073) (lf 7231916401692590342182) (lf 3490073) (lf 3490073))) (node (node (lf 1261038683667218452) (lf 7084261372214724771856) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362575901) (lf 747682759690207244) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 8781541966586139164680) (lf 15101304989) (lf 15101304989)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 954852740864573456) (lf 1543577607) (lf 1543577607)) (node (lf 3825508361) (lf 98966515908636) (lf 3825508361) (lf 3825508361)) (node (lf 44535120437257) (lf 13154607172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 7305793440084505690132) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 963857187447791646) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886352044) (lf 139649520484396) (lf 12886352044) (lf 12886352044)) (node (lf 7449665551) (lf 891813891691561016) (lf 7449665551) (lf 7449665551)) (node (lf 16443580601) (lf 108863999754296) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516071190675) (lf 918844288233209928) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 123158724870216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843415) (lf 90169080578056) (lf 1843415) (lf 1843415)) (node (lf 3375405) (lf 8781478938181588418608) (lf 3375405) (lf 3375405))) (node (node (lf 1269907) (lf 105562780467216) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 698139315632504846) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 96766418878476) (lf 17114603743) (lf 17114603743)) (lf 3408215))) (node (node (node (lf 1677860873) (lf 810731500307120152) (lf 1677860873) (lf 1677860873)) (node (lf 59926672416805) (lf 94568603549726) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 16846340214) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 127553416003606) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 918841537910636588) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1144037459110920238) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 936857584546742342) (lf 53331750363153) (lf 53331750363153)) (node (lf 9408965512754617893054) (lf 135253218738246) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822230218758660702340) (lf 13691543628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 1130484879457419272) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 8560027915313891016712) (lf 778267) (lf 778267)) (node (lf 3359031) (lf 8560226100085774745656) (lf 3359031) (lf 3359031))) (node (node (lf 10551960965571011592206) (lf 6641539518842936737816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543153) (lf 936833944174329870) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 6789077437138304417806) (lf 1892581) (lf 1892581)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 9371765728147973521432) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1071941933398343700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 9002749776382260445198) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 89620667023388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 7896125284738862252062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 936839992360697894) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 96768029491236) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559503) (lf 900818886352986164) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772796967) (lf 7822284278442500816950) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262509879316) (lf 1130538761970434152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3244301) (lf 8560081973902582349860) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 1144037459110920259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 1130533257969762312) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 734170311808974864) (lf 10000343173) (lf 10000343173)) (node (lf 3825524773) (lf 7526983236581629083676) (lf 3825524773) (lf 3825524773)) (node (lf 963880284776317062) (lf 1130534358420930582) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 114359142055956) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 810734798842003486) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719405) (lf 100067101294636) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1130512369932877872) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783975) (lf 130853024677926) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 1144014369366499382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265042170506912530496) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 81372987424776) (lf 14430134471) (lf 14430134471)) (node (lf 3473693) (lf 7674674288259443916838) (lf 3473693) (lf 3473693))) (node (node (lf 101715094462613) (lf 7527046280379342618640) (lf 101715094462613) (lf 101715094462613)) (node (lf 499765) (lf 882790748511567884) (lf 499765) (lf 499765)) (node (lf 1008927826794610844) (lf 8707800026287440527368) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3440975))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 9597689991) (lf 9597689991)) (node (lf 7046897713) (lf 100066027552796) (lf 7046897713) (lf 7046897713)) (node (lf 12101532526851584983048) (lf 16845946950) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15503777959) (lf 7674737328758622568468) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080514063) (lf 13087522846) (lf 2080514063) (lf 2080514063)) (node (lf 105564995944592) (lf 1008906378532012078) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322920488879407054862) (lf 1130531062167699512) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2089211) (lf 130854232637496) (lf 2089211) (lf 2089211))) (node (node (lf 117110136283283) (lf 963880284506996808) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 123158993305676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843413) (lf 107761266884616) (lf 1843413) (lf 1843413)) (node (lf 3506477) (lf 7674728336952530599984) (lf 3506477) (lf 3506477))) (node (node (lf 10478164998020038606860) (lf 8265096187314162008080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 16845488142) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 114358605185036) (lf 17114587295) (lf 17114587295)) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 878307490654584856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651620) (lf 1008893184392413214) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490495625) (lf 828752501791981604) (lf 13490495625) (lf 13490495625)) (node (lf 130307833233612) (lf 6789140491931134230550) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 26939175854089) (lf 11543273516) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337380) (lf 8264961099116549947444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 1130533262130511942) (lf 123709085556881) (lf 123709085556881)) (node (lf 211114689036352) (lf 135253889826896) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 30238650343447) (lf 1144026468625399884) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 738675560167014408) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287955020955674) (lf 6789149491433807593480) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3506487) (lf 8560181070686570725444) (lf 3506487) (lf 3506487))) (node (node (lf 105014031999119) (lf 7527046284777389129752) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305118384) (lf 1130533258372415502) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 91268994875406) (lf 1876131) (lf 1876131)) (lf 3228009)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 1026919682161262724) (lf 7822320290746845429784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 738675561106538518) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 7674737325460087685134) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 918820090991370268) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 8265105202209998159902) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 1062940781927301158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852433461) (lf 114360215797796) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844559497) (lf 1008905279020490804) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424767508503) (lf 7527172402059630149686) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416773) (lf 1099009161364930670) (lf 16443416773) (lf 16443416773)) (node (lf 3457297) (lf 8707691955289546227748) (lf 3457297) (lf 3457297))) (node (node (lf 7896026205551489900678) (lf 17047249022) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056371) (lf 1130538755527983112) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 7674728314962298044424) (lf 6241820749) (lf 6241820749)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 734173610343907344) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 9371657643955939688476) (lf 3288653833) (lf 3288653833)) (node (lf 1646665) (lf 11140382747) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 134150351650836) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 878307491057238046) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 109962706092076) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 1130531061630828592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140204310192311) (lf 108863462883376) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190509587) (lf 954868679756505152) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418967) (lf 7896161332227578953792) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430036119) (lf 8559955857719852957704) (lf 14430036119) (lf 14430036119)) (node (lf 3408159) (lf 7674728331454972461094) (lf 3408159) (lf 3408159))) (node (node (lf 101715094446217) (lf 864770297587679248) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 936833944040112140) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 8707908112678497615880) (lf 6510338079) (lf 6510338079)) (lf 3244369))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 16846225512) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 9003083046053221351444) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365067) (lf 94568939110444) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282405043) (lf 12885426222) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1130512371275055172) (lf 5436448841) (lf 5436448841)) (node (lf 1711431637323710524) (lf 127556503011396) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99516071190661) (lf 1144024269602144328) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 139652204838996) (lf 4362543157) (lf 4362543157)) (node (lf 1843401) (lf 129751499767816) (lf 1843401) (lf 1843401)) (node (lf 3457327) (lf 8707800048277673082928) (lf 3457327) (lf 3457327))) (node (node (lf 846763051944411276) (lf 9371954874934276915216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 792718756098211854) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 135249326424076) (lf 15101305041) (lf 15101305041)) (lf 3539291))) (node (node (node (lf 110511187435657) (lf 918823944382414872) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 98966650126366) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 1044925283906158628) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 7674674279463350894614) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361882121) (lf 109962102112302) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 1130537660177088582) (lf 123159329734800) (lf 123159329734800)) (node (lf 3219847) (lf 130857722298476) (lf 3219847) (lf 3219847))) (node (node (lf 87421443301523) (lf 14228676692) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 1130500272620437512) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 8707610875103090622472) (lf 2056413) (lf 2056413)) (node (lf 3473723) (lf 8560226106682844512324) (lf 3473723) (lf 3473723))) (node (node (lf 999903581552459918) (lf 1008889885857529880) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624272048) (lf 1130538755930636302) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 108861181181966) (lf 1892515) (lf 1892515)) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p29780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec23b90708f331f843cc50b3833a006407350b1812a039a857c0810012039a856c2090672195411650ab841208ba340c5b50d0108c61048230a1531f943e1c8230f851cce39983f0a14f40cc2c981350a15106e201841a86871934844423380ca08241a182328fa315dc3e888190fb5426e04885928463195411841bf837e426a852c74d0bda1e0c3f8451b8a36164a2a2c40d00ce151421d4439881a017421c50a38c8a198a3fdc81d0ff5428630e85110d41427e13886190936423284ec1c1213700dc04350818c4a420284cc5cf0bc1420629090808ef320b43bc8386a117188484550978c021a2a84ac1c1006e020a849c40d0c9211b421c4fe384123f8a214c40b085142462d981e0a11f17c434544b58816010425a508d8cca19c225bc5fd0bfe008a25ac4b7084d12ae25a84ab0b25117e22f86628fdf20743f785ec8e071c0c3cc48139036204a845c6670cf508c619c8230a113199c3455005836e4012840c40b2101421e390873ea10b19242068469087142060229080a107192c808508188ea10a283fc1c3011141f61f585d703f941ee00380170c5e147c21450798a4205aa83bc28b05060e9a3fcc7930f391f8632e87e10ff13fbe0348feea0eb18bc28f903c8d1f102c34750738c8214ac2185071837a0164043434d8ca6017421d434b86960e4c1a6506f8016001c0cb506d800e066221ac40d086941ae2408088a0d3018c21c43138d721aec0cd430f86260e2c1874fe380d23f8a358c5ed0d621fbc40e8814833f15fc2bc83e90dd5066e0cf80130335403e35d900ea0cf419c8348ea1049e3b4a834c25304b63a62833cd5d1aaa09446a750659a6e358c1798d4ea0c7081c01f8218941f0d8c1aa835f141d418609681688d0300640598fb28cfb1a042f8867ca0bf209c3aac8070ea91d663c78758a0bb097c15742218c66088219ac08f018d07fe1c783890ba207fa198c33506620e9a82dc12d0331416636b80eaa0af138c5ab5055825a05ba829c08f01953f060e68fc10b25412e0aa904a84671954119505181ce098c0478296a09f0c9c417877390321dca826c40b0c5e10ac2d985231f2d412e2d98f9683cb072c0f240c9811e0322824c08f01c9411e10582630045411600a860c901b19443454805900a2032821c04502d5410610486510c1914e609a85390a1540c6328805b045d1e6e02b90308e1f1e6c40d870ea07f20943e2c8190f8940f62058477007610a281dc60d0db21a542c944198806106281cc81b0f353b0e76190391d6608d47505039849a090474a4ec39d2e3b0c11d8eaaa06f16042c884baa0671b648195035880618542268418a0671a4c2c950318126038a817d02f020203cc700502f9b8a03ec6eb502d825a05aa068c5d707d61bb2066c0cd00120342815c4ed020d1fb61f387eca0531b5c2e986bf0dd5409e0e483d702ee07c2812c1c907b603740f9502387ca1b5c35a86ea83fb07340fe50218b9e407e36b83e50dd940762e281c902f207bc80dc53120331c1c3a04401968a05ce3798b6482db05b4005817287ff081c01c8631060a087a045c40107120ffa044c08b000e022237fc04508491bf600286ff0df9405e334848c887b019c21e45838dae1ad437585830d351cb640c872c887b10342a28653087940563128422a027189c331501184120cdc118500f87d21ba2806c2090c9608ba805c5b1097d402616f8346a00f01140b75005825a0672377c6d70ddd10de2068436a007118c7fa50018816081c0238022901f18ac25984228e071c0c4074bf997f62fe42c94fff8c66011c2134ffd8fc21e6221bc53f08c610da232c4650e9719247fa412f825e0e9a382c7050e951c9e3828726812f074404b4ffb881a10da7fac40d08713fbe2068ff48e7b3fbc39e4ff989a620c638487428f7320c43dc4ff78dae08cc32886550ddd3fd632b84389fe708241194ff18792078a3d9c7b31fdf20b43f1416582ca055401141e38b66078a7f6c40d08793f6e0e58fda9fd70f0c1fe4fe987820fea7f3c7950e2f205c38b4fd983963f627f2c82d0f651e5e0a587970e4b201439247fd902e1ff23b6c5ad09751c36386876c8f2720743c94fe38cae08c23e6c82d0f993f3e7e787cc9fc31c843f247098e121ee23a8c8230ea11f563f587d48e0f1c1c3e84fdf8faa1fac3bb4fdd8ee620643db4fdb8b6a3f661e181e49f3b16d47ce4fd78ed2206439a46e98dae1ba27eac1cd03a203927e9c6670cf13f463b4881910493f3e41687649f9b17bc2f886889f9701bc6a94f9f86e63e7a7e4c20b041a0e9a7e3c9d1058e2afa7e2c23b1d513ebe1e68fae9f871c2438f81068e671e1c390c8230e651c2e38587209f8304d40fe4fbf8f0e1d9e41187669f7b103c20885929f77140c28b4fb98a0614c27dbc1c70b5207527dac3c702b63e5a7d9c1e503c20f1c0b74fb1855e0e141934faf85b60c9a3f6c1cd030a07f2347c62f08511a3604c810681d71a342fc868e81d303a400880ea8ec71c343b146fb8df61fb42f64831900e20c27d6c2af10621d7e403875e8eb720b43ad4fab825a008a7d4c1cd03fd208641188209f4f1e147d2c82d0e793e8e41987458fd61d127d0c38b068d3e7e1df83f69f3b072c06283c903c91ce638587389f37071c04e81d71f33041c38dc73310461c6a0f1c1cb02ba078a7cbc1cb03c5) (ReplayFast.packedGroup 6 0xb2c08f811709ee34bc7098d3122e2380a698c11d0596047c1f084f706de0fec1df867d1a6245d46f08d2901ba2b92694c0a30cde34a26f0c0dd155d34a66948de1049e3792698c3e109f20dbc1fd83bf023e045c27b8e2116922c1c6988563144d38861f084f906de0fec1df82cb023e045c7108abf156a158c4fd8d3186c601d46984e21823a045c0518dc49c270f845218a4714c20374710836f07f60efc527867d042219bc70991758c4e086a8b9c5af1fb138865218a610cfa19bc7105171a2e645b48b85173878645c633e80dd15ca2abc52380a31bcf19bc6f34d2f87c20dbc1fd83bf078634bc06e867d15ca2abc52380a31c3319bc6f2825b1a51371e051866f1b8d34be70c825b04a20914696916f1a5d38666988253048e383470c916f843608642f78007215545b62d781e4a2d7019c7fd516987c20db41fd502b8142035415d81f32056269e38f87429347269c06e89a2a2cf189c01c821ca1bf11b486f445f8c4a117a0b8c03d02e2072c0ee8592a2cb04b40dc819c9f57017c7d550cb80c2432a8b1c5d503f94586157875f0ef5457e2e786eaa2bb018c85d4a938a222a4a8adc0610e4945663bc874f04f5425e2fd9096a2af00fc10e515588ba10a229dc6330a7544fe021913ea2a717547d45151800e087a808c06520210c1e0218631060e087a8a7c7cf0a5945360208424a1e31174878442b8c66011c215514b8cd6099a8a4c593228f04c42855145860a087a29dc047085114de29d85370b25450e29086fea28318cc23787de8a47011429147df80821f7a3ebc7ad0fad44fe313913d8606087a89dc61f083111c62388662a2730b7c1a4513780d242aa89ac11701cd44ce89890ab0bde087c10e82ff05020e9c199822aa2630a141808218a25f195c855512d85020e9a387c70f00ed44ae02d8086a253120401c9070a24f145c892c7c50fb1448e318821ea24318cc81e511f8bde3fd288ec0bf097906060c08136a237016c80651198c4e087288bc633043d44561ca8294a22718cc10e5111850e0872887c05903760202886c0390431424e02e9092a21700ec23c80848987056c1e385b51f2d12f625e857d0985432e3288ff2a0b704b4865905a8a3b0f9c1a4451b8a3a146a74ece9d1be944261b683f6a20f123c33b51058efe1f92803c12d200d440e32a90aaa20317e433b50ff87c60ff287ec64521113f9e30c808d006209c40538fe70831439624a90349d3b439474e438d871a079287dc6110cb943e63fa865ca1ef193c7f650f587d643ce2eb8fa8a1cb11ac87250c38b5a12e20abc157026d2c8601890c29527187420d4a8395062a4c0bb8b20950705ec0bc8a82a1e3148421450ef8076189421350ed8b0a178274ece9d1d3d43ae1e18f96a1d30f8c0fc4f1585c204da40ec81d1e3a3c341208f14a1cf16d40f047f98ff210c23dfc7bf0f2943966fa8e9f21c23a72871c5d103f5148e291868ea1c301747fd50df80ba206286ec64b0cc543562eb820098fb31ec63e8592a19f188433150cd9bea03d46e54fa19f420fe2861c49720693a762648e9ca14f18ac21350738156008a7fbc3e71f6717447d44faf80b206f40414f9b8b5e0782416c4c9098e3852411c5cf0b5a178240ec81d1e2e08f4787481d848a095c78547258ca242aa002c7250009206e32b843a9033192421d48179f7a429a403c1cb1f651fc61dc8f9a8fd708247fb47df881643523eec061219d1f6e01a90cc8f93015c8614213880a41ca0eac1c703a907b60e481ec83e707240f942038406084a0ebc1c703ad07660e381d8882f100c20b478f86a63eba0fac1c903e907c60e481f083df07240f74229840a08a2218c40508611d1e3c787468e771e3c39d47bb8fd61f223d7c7eb0f751e0e3f587ae8e5f1fac39747138f061c4a3d6c8070f591e9640387a48e3f201c38f47a390321e8a3b4c8190ed11dfe411877e8e03208c38047a990461ea23c0c82d0f011dbe416876e8f7f205c3df4715903a1c5237cc81b0df117b63f885ec8aef1f7c2bb47d98fb615da3ebc7dd0aed1e063eb85768eff1f642bb43878f020e1a3bec77d070d1dee3bf83868e031dec1c340058e02001237cc6f90009436e3008678a123072c848506b8c9e10d2834c1c320d514e620690688443081c1104411882214e280bc40f202d40962e490248dff102c37f443780ce10da407c40b101d40562059014a1b3192c8094137839e04da34dc6d90d35099e10582668dcf1b5c37346eb8dae1baa376c6d70dd908b6104822c891b103c24641df8396077a0f0c1cb03c1079e0e581e6843f081c10f421b840e086a10ec207043908ae104822a884b102c212442b881610aa21dc40d08750b9610682e48a1710442854219840e08620fdc1cd03f508060e6820083f307340fc44278816109a211c40b084515163298544a107019484150d780c24032814c3e92051034636b80d09fff102c7ff50d58962109a869c39b072a0d1a117c0230bfa08ba868c17f0045433e0898084a19b046404050cb81be008a14cc05b21550a4e149838d0531432632b90c788d63fd2862c4611fe9430e0898080a183044c83f50bf8032031a85ec05d2177193c7fa434d88d6103429e834ca173199c33b44b58c5612d2818c209206142de3f285daa16b016c118474d8f061d32245c48b097d0cbe19783a68fc3)) (q (ReplayFast.packedGroup 6 0x12822e6c5cd0bc144261f09108a32713dc7105191816e02b4011518f85be0c328c6c585097d462e20984baa31312ec8c3c62b085146163888076a3073f7c19351818ee61d028bfc651045945f62d78f969f9f0f247e7517b8a0e04da8bcc2391e610bf63e5870d05f93f7639d87ca9f9f16bc70c4f738176077c14a828f02b23db23ebc5c90fad3db6316821e9e7b0de41fd4de982b60c326f2c2250649360605d81de9a63121c26b4d2982c20c324bdc379011520c63af87748faf03740fa47b99062135a3dbc3e106de0fda3bdc2db044a1dec3af82aa8def0f841b783fa844f194c21a413d8bbe1f5c09e83c11c320b2c4138d2909ee13e426e86f707fa0f2c1138b5916a22ccc5788aa7090e0374299854f16c514ce2e4817d085e3fe40fa422787820ff41e5808b104e089c2a787b70a662a2454a8a79154210bc24385c70d0e1abc3dc84d08a671edc1bc85cb1402285451684870d0e03740be8f7309ad089e1e083fd0796209c075897b0a9e06840cd822714fe28f41db81410b8e3602113c5cb1a621cfc3a087210e0e14cc1db8dc714ae089c0bb8e729b8f05040ea45338b962c1457c8b0d02ee10bc35785329b0307543988fa50f9a34c45448a95154210bc357817b0a6534c681381f102f22cba697d08703a925ee2d285a914c120d67e882f8905341bc838482787ca0ff23ebc13d0596143a3dcc7b90dc91ede5ac8b2716922b945aa8a9907ae171c343842f0d5e037437287b909b11ec60b38f968def0f8c1fe81171f6504f62ab813c844f1a1c523413d827a0efc69484f709f2153c1138b2716922b945a98b5507aa17041ba83fb07ca2d6434386f70d5e1f54372450f86ea022a113c54f09ee13e4694813d077e19f41ba808b07f6045c08e83e307ca45cc07582270f622b1c573866f0a1d1ec63eb85a50f6e19bc55b8abf1592121c2e387b08f6f16943eb84870b8e143c56c8ae915c61ec628187d10ded143e3438e231bd203746f24227954e2b3c5788a6b01ba371a0ecc7c50a2504f669484f709f21edc09e81d9164e2d245838b5905b60d5428782270eca1f342ab8b530dee1d662a78b548def171c21786af0a0614b2287c69f04fb155c5a942278766089c17c8a61027209862d790ea83b3121c09e87b709ba169433783bb04c22c442e3827d149e071c05184a10f4e1ec43d687810e76209c0ec86df0a1e0bb62ab8b0a84fb1edc09e826109ee19f42d783c303ca044408e83fd07c634bc53f4261877619bc2d284871a5213e426e82610dee09f436f88270f5a1284051882884fb09f412f855715cd09f61dd866f0b4a121c1768835014612843d8873b0eb20764179827c906b295c1ea8a4685db121c17688298aae2992176c3bb0cde16940e380a309421e9c3d887790e760bb40ec47d7838e072451e47bd85b61de2130c3bb0cde169426e85af078607947cb8099023a04e425087ab0f621eb43b48759104e1b7c0458261070a1276175827c84c30d4410882f4827b051c1f285cf0dd61aac37087b709ee34a41f684f90bb2137435c855704c2121c24e8b2b12fa25ec532813d16151276243859f0dee2c145278b0d082a071c33785c10a061f5c24e46f78b3e0ecc337869f0dbe209c41487ad0e72127437b841514bd1bde1d9859f014605240ec4261964e2d245308b0716aa0b6c21785c106aa2d4c34f8503044e3f3c29642278772084417b414787ca16bc1e181e5023a0ff209ec21106aa19bc2d283b305b6028c25087a70f561ec43b787690eb20bd413e8147027a0e0c13086f7064a20d411386fc8f6f2ad41db8d29156e0b6c27b8ac30b4a13e41aa87b70f7a37846988d809bc33f348514d819a522adc55a82db06aa1ef479e84f9157e0de44fd80751eda34a455b8acf07b2171c27b8ac3090e137455782251b020f8c5378de102ee45ec7b9c83103e9360627c8abf06f227ec03a8d2922f229bc2e88fb303fa04548418d809edb045c08f83f31f6603ac6988a6f1bc234ca79ecab7155e03ac69882251e7a366e325822c8f7b40841f285cf0dd61a0c35586c91b36022a3dbc4f909ee2b0c6948ab7156a0d5416d84dd0f7a40841f285cf0dd61a0c3558d9b0f6e022a6cdc4f71586121c6948ab709ba045c7d98aaf14de0f6c11285c91bc20c947ee84d68f7b13e427b8ac31a522adc55a8355090e2afc26e8acf07b2366c3db82b5022e0fcc7d98aaf1a6229bc1128de122f60ac43b1c7630f79366e55b808b023e2abc0758d31044a3dcc6cd8f3d08963f8c7b647b7956e2ad41aa82db090e1edc53783e30ba23ea40fe80d302ea2abc1ea822506461dd4384917b20421bac34184d70b821ae4564517b959e34c42e384d68f6f2adc55a835505b6121c1eb85c922f60f946988de1155e135c11287b70ee60c8c0be8177159215444fd517b956a0edc2d28abf06f245e655b8ab506aa27ec03a817707fa0f0c521814103aa45de39581aa90671eb439b47d58faa20ca8b8c6310435388624685929c3302ec0f2472b8e421caa709c043043134a66948de786de022a6f2ca6f014628f2697c0eb16222b4455a80dd0d0e19bc7114d2987c213dc08b811f059604747d991731a5e28f45378a991bca0dbc1fd83bf22ea19f46944de594de45cc51e8a99014637941b7867d1c31379654c8a6f0cfa379a698caaf0d0e2b3a697c11d22e6) (ReplayFast.packedGroup 6 0x11965fc8b9924062dac26784651711327e1c7839d22ea2e54021830c805700ac0138baa97f32f3462e86c708e2199c2c483970dd619143444beb887e2fac22290a319e52fae21f90a319c52f36622825916e52f1608180fd177d2e8e07e8ba68863014c2184b67839e072c021816a958308ec639470f8e1e084a558c1cf039a14fc0cc4aab8c5611bc520c4af084d27de25d867a896f073c0e884b6936f1b4c65648ef8d9a0c32238c471188922d60808497136d11c62388c608c37023407980a688e30e3c1d0829508e2186c5b988b50076313c2c08591007613041388bf891c323bc01d8039006e23840e58a4119ce456c55589f70282050c55886a715812aae03d902f136d23be01d8039006e1b34470c1cb14820e3c2c0839d0b1a0c442928ab102922b0245acb67007600e401b8bc5175609345e086cd17462eac5db838f0b020e742c68bcd06221494470461b974e186c238838f07420a544778beb116a2aac12c920317e52aae12c8aab19c6011c640c24b18fd2aae07e8445155522d645a825919e531e624d8451083122d62c8858103a207343278ff5087e116c26088b501da09c45f38bf989362b0a45ac0fd155622d25f5c8ef17d6126412c8d0297d716442c084bf01fa09c4036838f07420a5409489b691df092c4774b8581da2faa477c8ef00da341c1388471071e0e8414a8591039e16042c681d12002010c31384c104aa2e148fe8525047e323c6028ca7093614445604b85847e322a477c2550c36191407e838f07420a540e781d122b63fcc477900122ea43641b5843f17c6332c555c49b1fcd23be3698c76900320047fe841891c314441798ab28c37238430d8c3a90072ddc68382592156192c63f461b8c362384683824b049a42ac3258b908e0b480c090461b974e16042c88471007613041c783a1052a23846328bc50076186c63c849b15560a844778c708c3700ec12682350c36126c671900d191d186e11a861b006e199401281cb1556290433882bf100626dc382807b11de080c4fb814118092b160768bf891c331942c0859103a2073c80084c108e200e41c783a1052a23845b3823f175e42ac3258259178123860e881cd04e2238424d8aab11de03b45ed48ef955616241cb90ab0caa1bbc3438ac491c32e1411f8c8f2156192c45ac25919c511c61c783a1052a2e54238838f07420a544778ca3178a073c0e888e1116a34641508c9f045f082411748b591c207440e680ed039e07445ed82090046102c45a4bc5990247fc5e24ca391de11c41c783a1052a16440e7858103a2130420580230412480c5ed88e1190248045e24c8184da09c46404bdb97b60a8c14f8ca297b716442c485810b1a2f6c1508bf891df11c41c783a1052a16440e7858103a207346608bb3198a31cc65882730982102c0118209190e238415380ed17bd11c61c783a1052a16440e7858103a223bc6608bb3240e31cc65884bf0982102c0118209190e17fc2fb823b08e232f2658cc7304e6073c0e888ed0932126c65c8cb10816008c10485f7190e109c239823916f9481e1c783a1052a2e52900cbaf17422eac14f826f11c12e560e781d1240123be5ca81cf03a223bc13782711756081c01192058c0617f4345520383a207340765201843a081c2fa802291df0e3c1d08295039e074447a88f9004523b60e781d111da23bc01148b5839a23bc45a80dd17ce126c5d04d0d99ce11e4683cd07046a092c5bc4d0798e208fc5bb4ce799ce09341208c7099cf31fc11a8c9a972b073c0e88bc5172a008c1038c8104da0e3c1d0829511e92e561c783a1052a2e5464f8ce7046a3202673c5f504392e562c881cf0b0207441048023081617d42609201178a2e5410e8c80972b102c67385f50ca209b447784971a0e0934686824b0cc611fc5ca5201a40209bc47c52018bea480413888f8a40308745d548e1839e074447088df004547fe1378baa83df05e40f751378cae44da8fec305043547d605181d6906713842cc80a303ae20cc8fa47898ee61e228fdc6db0cd2164a8fcc59d1b8d064e0c78193004547de205840f097147d62cc84a0a3e70f9c2ea819503f947c62ce91e8a3df0f9c0c281f8a3db134c8f5c7090fa5061e2ea818703f909fe1f3819103f109e613f837f04f147a61dc809d03ad479e28084bc9eff3dfc6da84451f0d4796220844f1b25478e2d0869f0dbe40fc7dd51db875a0ae48ed51e19ae23c9c1238f10a3bf1ae42e986eaa3bb057484851bb878e46ea8edc25f04f54766281878083171afc0c551d78a9e2d328eac5af1f69474e06e91d18d0e0aba8e7c0bd03c147361f291c49f5b1a1c7d686e4a397195411651c98d3e0be28e3c37923313e8e2e583df0d5e3e8a8e2c3bf06e60fea8e1c0610455062e0c58348a3831da417b51bf8ba6407a8dec09904e946ee0ad81dea37318b410e4763855e1d8c26b51b7856a0ff28acc25f22b146d609891b38d2a142a0a3c5af028e42628d8c3bf07f53e8e0be86e51f4607d23a7c7790e9e09da8d7d1a3055d46b61ba83faa357019411551a98c5a086a8d3c6bb0dd5469638087710645468e3a28760a3430894154519f87861bda8cec3bf22d13f467e882f6a3370e1417b519987860fea3b2c0bd1fb515ce17c87650ed61de43dd85730a2d465e33785a50dbd1d4e3b48752a32b04e428a44a1890e))) (q (q (ReplayFast.packedGroup 6 0x7ca45ac00701d91efe3df8418912f07440e6806101d9213665e844b1969200e64282531a211e766228c5d0482310237ec1cf039641e237cc397073a0dec365834e8d371a6c643825919351a6e11f82471979178e12a8c8a88e7005400b86450d350016002814a88e3193c84440f380a231145d380f301fa2f5402b8b72882f158c28040a98bea17dc011409b8c5600ec2398a4080a3026c6228051040e0824673407d88fa0222028c05100fa00e405485e3188901f60548c4503a2073c01185f500fa014423e8241049a095c04384b718763104624821f06d23fca054cc5d013701f4028847107420e3c310847f0cc617e425b8039051e19e203ec05108e216442c0809b04121c1425d807d082e1be40548d028df3014404d841700fa194462284711fe61be43168039043e095c1b58cd28df3105c622824d1d3d105e37c809b00fa1a0c02882090e0a088c20b8cdd09921bf220bc1d1039e026c10484170046311403e915b174e04042c8858100a21c1425d8497024a213220bc6f9188a105c04d805100fa456c01c824d17b2132463d46f9988a105c04d80510412073c0e8840d004600e42f1c24d1875105e238809b0b22160402882090e0a12ec03e80a922b631145d383a1039e0e3c0e88ce3092e105c2068023007200dc1478c7f182209b4470441797e6132467940a98cce188433b407d98b2014404d8209039e074403e803900461034389407d988a014404d86f9082e16442c082090e0a12ec23883a1071e0a3c3ce912f0b22160425d80a90bc6125c45a807d157a11042268cf28bc7178c66e479d839e074401185f50c0619ea20bc2690f3e105c3ce479f80722e5220bc79f2192105a3cfc42d015209b42638c848f3b2efc1368e9e8e97192c86746f980a2120437c471398b231542638c648df3026c32590cf08e1186e0a291e288cb050c600409ba406026a20bc5910b1216042c68bbb04da31f204dc09b188a11c420b8bdb21fa339a20bcc4508ca0e8420b838f01360a3c02881cb0c3617fc46f889704da028c63d8901218a40da30dcc45082e026c02887050df210fc67385910b1216042c6874b0c351c160e781d1081600ec01146f9988a11941d08417071e026c14780510b2216242c0858d0976339c37c846d0c37186c64946f999ce16442c485810b1a1d2c64b861b846a31f2232c09b188a2ebc11a8baa882f316490184170742480c2c8861b071e026c1478c5900a231142c086f90e0a12ec23284970f3a1c4c1368abd00fa22d23cec79d11d91c1637c81cf03a200ec25b80230c0a1c143458bda8f3b09b4389c4c917b11c1668688fe8df3073c0e8844108ca00ec25b80230c0a1a2c5ed88df04da20b230dc38f0742026c14784710b22160420585f50c0627da232c4c917cd105e2648ba0813731640e881cf200216442c084bb040e014401c8023013631145d381d1039e081c01c80232002313c24b8441129e3104120848118b9026e2068c5480a307440e68465198201446778bf91a1203b42678bee80a301445e684651982341c23884170c36125c04d461b99ba131c87e8cea882f0144232848f179a330468384710742073c1c781d1039a4004147908b082e33e42658b84882f16442c485810b1a07440e684c709922b12054c0a9177500ae0e781d100564004382405188e22f342328cc11a0e014487e8b89098e2e6209dc6211fa501466228cc10b22073c2c485810b1a07440288449089e3374800824b18f9014666080510137026c5dd40a9898e2f2204dc4c924062e82028cc45049611945e68cc11a0e11c42c883a1071e16242c0858d00a20a3c63e8621098e1be2028cc4508ca2f346608d0700a209543698cce80a311940e881cf200201440138c45178a2f346608d0700a6026c3ce879f0f261c54389861b015201dc11f82550342131c37e84170a1a050c5b3813a8dfb33ac37e8be6827704ec602915b179d026e2328051188a2f145e68cc11a0e095404d46fda2b6323a04dc6d30135178e2638cea8137014c013823f19161bf438880770bc61e5438b809a8bc706840e881cf2002332c0e68419082e178c286843116ce149c60581990346309a37ec7150137186c5f1915b098e3362028c027188a11942388bcd1982341c3108591039e16040e8826904da014438887930dfa026c80084bb211607440e79001172a010c40184c7199e337460691fd152633f2401cceb0276336454991fd1a3d026e2c885890b02163404d8c7c8dfb095462246f99fa6321204dc4c924062f62028cc4508ca2f346608d070136014c028804f192630ac8418255199d026e622826d004e11945e28bcd1982341c03b823f04aa026c6498c7b199e420c89f8c2b0346303204dc405188a095413681cf03a2131c04d90011005026e622826d04d22f342328cc11a0e11c42c885810976422c675809b0277321466c913f182d026e01381cb14c2026c0a1813b082e1e444b686f8827f1e4c37e813f082d341e6818cf303a2073426480ed17e533065e6908518b932e63698b808d3718841ce858d0cce183436786c90d35325e64b8c8f18e2125c1368abc88cb2f342328c5c976f095466a4ba38c4244043314705804e00b45db4465988a11945d18704994f313c2228c548e0b2fe462287052406329a658c2b91375329e4e2900d17b5328e125825518ed) (ReplayFast.packedGroup 6 0x309e5b38abd01a1308e17f83a69843175c1f586ee983f2d5c27f866f09c63d7a60bc0d909c604225d7c5b3175d128605084e309412fce3378bf2982317140f94c0d81aa05dc0f64ac18e8e2b02605c03f22211ec61e387b0981305f42e281f0980b16a48f44bf987360a5a5f9c0a104f51e0e3c187568a3b0b7c28e4bef878e3e5a299c3d70a652fae1ed902a97cf11fc86e4833877220ca340c0090d012dae1f18b6a97c716ec7dc4bdb8c6e43ea5ecc2c11961062e1f4818a8c370edc30d41ef8b8a07ba5e8c3c71bd12f3e1da8dc697670ee45d949b7877a26da3a4c05d0e912ac60338ab0952700cc5494bcd8776465a5e4c3c91c311ec62d987b084270114878405580aa084a5e2c3e31f652f061e181e2977f011c8894bbb88f243ba40dc069103508860238220976f466c13a4bb38b4e47d25d7cf9703ca023c0b24bab8b42050c1de81d49743173c1f486ea97330eb416383f09723168c8f4484d8b4e21325c6c0bb23752e2605e91dc970315fc0f34b7d8d760d225bcd01b03e100be0f989a702110016046802f00092dde2e2817903e12dae16583fc96cf175c1f586ea9583121c2cf8576948306141f38344936f16a40eb48978b6a0792426c09f03ad20b62e486eb0dce0f2c34187b903e520165718b3905822742401c3eb21a912ce1c283cd062e0fc2254c3cd0572097c1f88387062f0c5c154432b895212cc2c9432986560e04194479d8b82140c8f6852e8e93119c47f46898c9e1a2237cc0bf0ced1a6e2fc867888b7005c82240f38c2a1062015c45b095e3ffa012cc6100560094560869b0e92080c0288069004a2b043a4862d04060144003821d04d21be410f83030d360184032804b01e61e7412c8c11178230bc5f9802903460234679862d099e13246888d030cce19dc24784af014e2fac38a91848f3b0094560869b0e92080c02880610c5a001c10e82690df2087c1818065009603cc4268cb517be30245d98c23011a133c01481a3198a01dc33387110e2a441c05347498e9232f41298c728e93096464046f98df2096c12c8cac8df32edc65e45e386d60ddc0cd40258df200945b9864b0da61d242f18c868e9308fc1218cac8df31be41018051000e188410f86d3071e0e74366830d219e156c2b28b66840700fc10146f9804a1be45be8b77004a092465c46f98df231cc3698ca28df3093c12589b68c3f010c4fb4591808e27da015c02b18c112de40286a088e701847ea441788e6105c37c4473970211cc5c8402b8b2200ac2c0861f096e00ac0128749112e1e745c68b6b170211cc5c8874b08d213245c4479d8056009425b8749112e1e7437c8be319a61d2c23484c9199d1e760158025096e1d2444b85910b1216042c6824f082e3a7c3a5846918fa2b1441647498e922ddc5bc8237170112de01580250f3a1b4c25b479d8b22160430fc9f7051200fc023879c896f12dc44b8b990e4a187c4018bab099629025ccc4b700d22e645c68b8909922daa5cccbab17421324520ce9f04a6340a3cfc0ed02451bf602286fc8c3f2e345b584cb173112de30f84b717211c4e3898b7280572b045d7802b08f61e7c30f8a410bde42aa520cbaf005611ec560879f0c3e290427a910121551e7e520802b09ea0a2433e402b975e2b04520811d0f3e18b44fb8289008600ac36986cd193d00ae10d82e703a2073c800802b189e3174600824704b611446208c49046247f46368c6b0d222a4c381c70321411e7e3cf8ac0975f2b0400389f7175e1e7e38986d30f3d2ebe5608a41000e27dc08b847b08c6187c5d08ac51006133c5d5cbf304a62f625d0ccf304a631ea562c65121112b060128b72948300945b98a410c5a27dc144804304360b5c1ba838f073a0c343668c4904b63172520c7130da611ec3cfc74b0e931d24127824318e11d26645823918ed1c4e61d825318b91be666a825318ed105e12d84168c3f187c64d823918fd187e123825318e112de5bc823b16ed11ce128825b16ed105e5c8824f18fd0a3620b8088836b06d404042038c5a0a3410e402588e600943258481219d00966208025189208f411b820288e700946248c5d04a2095c101cc3b00fa3112012c1c3004a080c25b805700b6017402c8c2118462f44615824108e512de101802500a200d404384b70c3e12045609011183e308c1268c2e8c3f0a343cf4473985e11cc2678c34840701f401281cf039a306c02c8197066e2b1203ec03913ed00963898007004a00ec01c8035006e014437c85f10bf229041348ba71876313c30f807d18b2125c5d082030e923ff489d8b21087e198c62e4ba198020bcc3688c6a9483290438946f98e261be4520c5910076160401a800700a201f43cec4bb0cf901f608f807c8df31c4c37c8089000e11ac23e8c551faa31642648bd48df31c4c003803500a200ec2c88581023e0b2c25d86f90bde19da37cc713006e00e40038175071e0e7485586770c520c4437c471394821e74043846b096e42243894b9582d60c42054c1cf03a202a25c2c1cf03a2180c30280228f3b016c3ce8ac58da630ec620823b18b92b066738cbd1582321a3cec62d13ee0874146879c957b19343454a4180fa046c08f879d80a2016c369879c93ef0a248dc496d8c624512480c6d30619117e324845e91ff046c01a808491db156c21548e180ca0cdc11548df8b96)) (q (ReplayFast.packedGroup 6 0xd404140e3a0f2038c248837506d62b7411180ef0456470c03281f9151a03545eb847305fe321a071d07906d6038a5c0c3c505fe0a1c1818b8081c741e4248837515ba2c6c11280ef06ee286c0378d51215e2a3407180d51bed42be857910f00b2002400590f10339038e02b80e300121f22896c65500c242aa889c50b0b251c6e4db871b020942161ea8c731546237c8428742a223444412782431d2944466a882371a9d441e883824504863572883ceb304b6354287ec3bd22ee3eda83cd079078a0fea879c76f0e6141468449050a1e3175463850af83f2015c8574bd584a23a52239c47317a942163af9084a1df0b7c35d8346a1bb01640ce50d587ca0fea868c0650e49432e8bf91cb0dd1432611591c300ca07e2248c3ed09211ca63b78728a18b1aec5b350b3a0de443a850c175040133ae3ad9084864b0c941c282a90556034c3718ceb04010c96191832502ea1b8c10080d3056142163439084a11f05dc193508b82ea07f2842c0d90561124624886e1080141e607782d4a08b0aa41c283228923062c51782e701de12445a78501011201c42738d5a9997175c1f58ccaa06f0b841854fb18bae03445b381fd1f521a0c355817501a63ec2815c37f07e13f0e3538161061d37d61e28bf9061133668438c2e99832e445ae4c87990e366c6fb4cb1872a0a5a656ccc107e1062e1bb818a99371e147d28c2e990b083465a4c7f82ea0d225efc5792319062e0c584008fd71b6c13283a68d4b0f1410b86a506151ce62e58c7e82130fc464d81088cc3060c86844a980ae02120c5ccad031612a45768acb0d76403c12f8b670d062a8c6398ca2895303bc0c582d3195a0ec4642866115da2cc45518acb18e6072412f84a904c6056c39c873f0eba32c435c8df48e730f1c3a8870117e60b647e18b5689530ec439887210e721d6c3c384a88cc303bc0c582d307d6175c65680d10cc23362131cacb180a29a20c5c0ef0fd6098c63980ef195a098c5ef82df03160fa48078aed15462d8435d868318220d1c3a182230ebe0ac264fc0c5193d1fae07787eb05ce1b8424880ef01d231cc2808e0109ce2d3a3f5d02b0fd540be2178ee6a0570fac2eb866120551fae61083eb0bae1fac815c0ef195a0b5466c501b8d562d9a7fec3eb01a643ca7f3c2170d4a0c3a131c3c505be098a7e1c3090b6a083c8de81e68eaf3f0c3a1470b820e1c2c3ab4fd59ea210bc2b885349ebf139c3f84a45955a30145224f5382fe45ea7a8c4e7085e134a7a6c2d90ef1386e2488b449c330f6c0f94df587aa03540f682a906420c747a9432d85520e141964de9842a057c1874dc79c36470c7964c1181aa0f6c608426387d21b5c0e68a41030a0e9c401826300c2039a68fcdfb23863ab268cc2251d59344604e8c0523b634363aa87369a13340c8dd4d07842a0322681cfa9011e31c267ec065215533e62eb87ec99e70e9c7d4809318e133be0a98163004533ae0ba832899cf17248134ce39f4e07b261ac5b1186912862d2866f09412f7e1e783d114ed12465b2849117bd33760ce81fc8fd708cc3f580611005332e3f5806121e533063c28cbd9f4a4092658caed15462cc45b080d518f932b61608aec97bf403c64280d107622bb45518b31058203545ef86b916c217140f98fa50f0a307e1ac83f097bf403c0688aa30dce16e40f98fa50f0a332c1f84b998bde423a248cb65161e32b42484661a1961fac03282008923124433086a519621ae435d856517320b4c6158cc1197204e47a8830f0dba18b47a64b99842e0c3c09c8c85076228bc5768b61166232e40bd82c1197a0fc2248c491173230ac3418acb15462bb406a825f19452e6616983eb16ce0b8c32686bb0f173214615868315962bb42c1825f0cce307c06c82af0eba1d7c390878b180a2e6453484c319711246248865f05aa338c16a82c915462bb406a80e91c362f7c1ac8cdd1661338e1648b670d7645fc66ccaed1662333e11283591e59124666c84910daa1ae435d8cce89233364353869d0aa615942484cdd878a1b5c16f83e9074e09943454491876228bc5b08aa316ba05e40e483d10b8a07c42d085030e7e1c843e188210efe2eac28986df14d212447ce8b5699b3159466acb670d7631724f9ca2b02fa27ca669c14f00452cb60fe8fc103392a1e5098b2d02f22a1a667c565062628bc5b08b31197205ec7334ccb8aca32e2381c70315253316185830d00860872660ca2f15962d845988cb902f60f345cc8cbd835e1e36397878c997328bc1ad8b308b0726544c8860c85c70b8c3518582996b0b840114cb18d4a1b52656cb0f181b30345b24ca3a04a0f6c8d74c9f8b6a079a64dc70b0f19325e01f9118990b0f3c642423180c208c2649c1e51f2e00f48294c8f95ba0afc6fc8add1636470c645c225057e3aaa643cdf51c06094c11d8d2b188237da642c3cd15ad320607f8dce98ff03540f94c7d82fa07b263dc3a71f92099430640038006052a63bc0e91bf231ce06c80d714ed31c60fe8fa900be039a635cfa707e10bfe1e282ff225931762eb83eb16ce07f47d486b900be42ca62cc019033930366068b4498ab1a543064c4180b608aa606c2c906d60ddc1d88351145e2cc41e683f10f0a3e943ad876f15da30341128aa316ce03443558683064a0e141554c35883a12e2617c0d70b9207ca615c2c71595) (ReplayFast.packedGroup 6 0x2c3a175c3d90b9605dc0d5c1ab03e109e61318b45233e2cc416d80ef05a243fc175426381c62c3c565821114d202741da8aad04c609e439b87350dba1d543b48275176e0e141b182fb240228ba7ebc2db1fad0be61d582f88187030c0f04835906a485a14dc29b064540ee329903aa43f05147dd521d8e821dcc847521b84be0ecc38050ff878643fa847c2db06ae423a90cc47d2129135e34384d6a42f0edc36f4aa586ae0be2175c0e315962bb46398b0f15460ecc12f8aa511be072468642a98ea21c041758276841f1cfc3a187010ebe0b6410782a8a42b1bdc5985157a2ae2b2a909c35318d548462448abc8f130d4c3c4441d8b62130420e84bea41f18b433b4fd7876a3f5c0ea520d8032004c07346ef8d761bba20ec41d0a01482e1ab83268adf0abc3b1875d0ade1c023dec3d50f792c6e1da814116362f3a827c3d90dca1abc0bd904ea41315545b04fb7876a3edc51746e58b861b9217bc2db06a60bda903c3e31fd12b5e1c282d915ad135e24384e309ad47068e08b649faf05247eb51c18d0e2bb27dbc1411f6d1df68e0877ca407035c0f75201829247fe2ae8b5ca3fb192430651f587160d228f6c7690ef93e861f086bb1f411e2e3c5873495af0d1c11182aa830b47bc0c28ad7148143f6147862d21f94726313821ea1fb00e410f438380de050487e42b18d06403a156c2b107060ab288bc62705251e263c4878e981305248e447898f120fc20eac3b50b4605240ea4c0587ae302213cc09d04f230127dfc047222d2c6e39a876905e90bde1f88fbf05ed2bde8f68af706be2c6a8f6c35506b22bf27ebcfd705f120ae2d483bd105626da891c03f224544be8978ed2a3c71aac19351d181f2354a1fcc3f9166146f6003816aa37340b482f51af8022001c06551a78b960f7c0f848df87be237a859c3c72165326e64d83f0a337417c01c8308a167056c0c591ba997303bc0bb806f1cca42cc6a94a1b99722c6c1ae8a1aa31b0d7473343f9945e269c1fc5181973a1b745cb51578cde2d5a4d3c06f145d0fe655183d702ee34442e480d70e8246144d3872d09c602641fc915716ad2a7e0bd8177153d455e2da813903cd269e08289a703d9452e2e986eea1434604191505f86123d7c10e4f4d8c5a19e2372c6af0dc935460c8818d004534461eb8c2e981b00f401f830e81c734447a686e1181a038a6a7cd5d1aa208ec6a75045800e039a7a6cd110801024e049914a9a230dd40714add81a6428255cc7410f171cb40d7418b9ebe455c18440e395ba34440718ab91e9a03bc1698c7701a22d9c32683eb0dae062c1e381cb157a18042f8866b074e0b7c3c54c7781de31da7d6c3e9234d3d7e184863106193d366888b449d93019c0ce4e1b87ba036434385c709c6121c3b14c2ba0be1b7a56ecd1108012ae66158ab915b9344604580ef01c60b42686c745070d33062e38fac83571d0439681aa97a32f441c991c4966f05dc112835d20892bbe01b816a95730b0415d8ab88a6303346ed427b9a1a09ea107c223068d062e534820f15da03bc1f680e31856062c1698ec923361b74688420f968a2bb41df818b01c614c416f830b061a083c09c918d077a3edc39b875515960274566c25f04e914c657683bf0316466c12f809d0772038c8c681c7180a1cc439b875504ea083c598830b07aa3d321fcc35d00de06aa19ac5c11fca1f3426b85710a61062e53483f901c603bc0c58acd05a62bb48c68ebb15de37e4565809d1b9e0cd401e80351c5e354c0d48a2e95df034c06a90f515452b361fc80e3159a2bbc59b8b65013a0ee470d86a71981386e1ee825f05761cc439b875b0e3e1d541548105047209d259bc3f901b22bbe56e86f315dd2b3655c86f31599062e07182e701de062c56e8ab90b52301415d87310eb646bc70d8b3701b23d7a8d7cab915ba0aec12f83dd01b247428cbc3e31f5129162d884b887f329141f180e3077e03bc16883f8948b0efc86a9197077e038c52283faa337038c565519781c62b2c5528aa314d230143988fa50e722d928c6c2bb1595359e6868274862f1cfc3a187010ebe0c5a522c3e1148933661288f3090571cec4154ad7a25a0d22552c3db07ba2a9253bcd771ace09446be4a4595ae29dc66c8a4484f31cdc3aa8278a20f441c6aa8ead048e3b4a556c2bf058a2ab28bcc50316f317145bc410781b2041a66cc3d719b11cae39581b2a28b168c8a24f1785922d126b4cd691e2e45e46c64d699ad2091c1298f0aa30b0f5c01747f78ffa1fda8bbc5a3075e45160a181d4a25f08ec7564d699ad208ec6ba50c9801e00840b5508587c60fea7e5c39307f535e615f8aec909b0ef44264c8f84aa096411f8f38951b08f46bc4491951a1d02071c49101c6323c1f28b44991f12446478b449a9b0ef47db4c8f86ea022c07183e11662038c1f182b516ca2bb4112908499171abc0bd8d4c8f37110c6d4447389fe39b2071c49101c611cc1ba879b08e6322c1b590c8951b1cb40d8479b95ba0afc54680d5078a03bc6238c8f188a37e416f8369074e286c3cd8fca991712448978add08e6038c1b58c8b163544ee15f82251ae920ae41586dea25f0dd4239510f83fa017c7d450f1810241e401b81dea15f3aac6fc82a71d8d41e601a8080995f321c5c182571725321e5bf8caf04b632fa239c49101c60f141fb8b4485ff)))) (q (q (q (ReplayFast.packedGroup 6 0x1e12923c1430f164512922c3eb2389490e1f286eaa48317441f181fca47f05dc81383571571448e1829122a47b0f143f5868aa4770e741cb83448a87150c113523980ae020a91bc287177d48d61438c96a13f1f4429a4801893600c4400909ea4673a6475682391aa948c61f581fc85f70bec587522f846e35ea916d085011648ae1e082d0a4530fec37b83e50d81489e588869f16bd0e0e1c18b0e9e233c446b88d99046e35fa788d227049e090c78852279e3e08e479d51bd802646f2697c5a9077a34ba912c3bf1ad20fea911cfe10bb53c5e1ae8f16a15342a42ed52219a9a487684381f0a42b2f3c8438b769a530b7c1b48d28a403192421a51f98b3a26b23dcc0dd0f7107d61ef81f4a2a308b411585ef22a143be1b590ee97a30dcc5e8468183961a0263ec3d718f93d4e1e1908482a305447a94b6b87822daa8e8c3b523f104fe201813e8ef70f543bd4f7387923dca82dc05f20b544be18585230611075e1dc81d6a0ef0e241a4443b8aca155421d4fc386ee3f0a7a3c011000e033a07dc14f01f52a365468f35047e3642546c25515193cbe6c38f2f04863d1a522c5211489414628f830ca08b0f445bb4e1981aa38627dbc06708753db60088007018d35be32b860c81ef35bc07b8d2b02063802798cd910886364a78ecf65088a3daa6bec5ef087535a61c983890615341e24d8dd6995f04c40b54c89840e35f2643c3c50522341c14a4c239ad2308c65f8b7f048e3222283ccaf190d055e28381569e2f01d40d84f0f80e206c2657ccaf04aa096466b4d1f99de3e5a170c2e11a3d35f6105829081f7142407d4d779ffe108c37f862f061d323e312842899030f1c0b1804103bd04060808c8085c3323c170824104ae35da170cc8f1afa08f46cb41818172008a0abc2e102ad03ee170818081ef35bc07b80fb1ab53c368978e989c1b30841f5854503f931ee1e28c7a99a700f46694df99d3209cc76a4ded8c56108a6f2c39307120c426e2c03719a6021a024c15f009103fe6fd8ed101ea3742078c0ff1b8a375c0788d5a9b8b03d407c8d249b1b01746bcc039010935d639e81f081ff38046e280ff1a5535be6fc91d11d81308e1808c2294ef35bc6bc8d750476094c53b4d799ade096c1228a769aeb35ac1238f0c9adf35bc6ba8237049e29da6bacf390472365a6b7cf1d1e1e090c6b741018202375c07e8d5a820304040818d2499033b046408d529a3f347c7968f3104b635d268fcd1f1b1a09146c24d1f848e090c7a549b5846e3a5a161c2c3136932d61e381cb15533f2465a83a6937f0a8c14f8eb6936b26d455482c5137d0b0e16482c2912f02f444b49b387aa3792161c2bd058626ca679c5bb0a5931660088c58936b0afc15b89b499d716cc5e44cb983aa421c602426387b607241314c9f87121baa155c2b7055531de0e68a9f04012e061658fea950f0a540218f6c8557097c1554a1b977e46a41fcd06309790e0e1b18a2e86770db404542a5867643fa131cfa50ede1de40f682a5064504160718a1b020a3c5c5a28aa307062c3a082c10507ca098c1e183fd056a2e0454382630786286c1bc83f8950f0dbc5c047538ea60bd2314c6210c521b524f9c9f3150d30361eb921c9703041413183c321a92a7e19f83a693e72a7c4f94a1b820a1b5c13185d7132a0fac0fe90f516ce072c50d8b81078e46ec1bb8fc9011e19843628c0c9703098c08286d716ce03441f585d7170243fc0fe833f193e0ea486281750d563c5c63b4c9f83960e9c3358abc943704141f590c50dae098c2eb8b8121fe3c5c0fe910f039603bc39c813314360f1c6794a1b94360dec75d4b8181de2e0416a4c9b818205640ef473987d643148ef819c867f0cfc39c4c7796622d145878789879a1e225c0c10516ce034432683eb0bae098c0e580ef0786421487a910f06760b445c0905086772d9c1e1908507d6175c0fe833b221e43d406881cb0dae1ce41d3809320ee077c8ef900495ef089451dc2ad10620ca2131c2631e2e28ec57b8c7698e71b247614af7820a098c5b390c501c62bdc78b8a3b0d963aea62ec009208906ee0dd81fc98ab002400380e4976f00e40404b379f7a31542c94a3b81de0b54131c10501de0f948ef8a3b04c60dbc1bc90cb03361b2c63980e91bda37dc704832116612ab617283a69477041407790c504c60de462e4263820a098c1e090d4934f035c706473982661a5e34b82e48e330d240ba81f489af171c06c84d68dcb071c0e48a3a818716d40ac80c2820b04145b2438387560f441af8c9a82e70f2464f410581c62c3c0b98104864b0f6437242eb87ba1ce213cc3c10ded04165a28d79020a09e41e08324820b0edc175827907820ad457683dd07062a8c63985cb0e721cfc3a188210e3e1c6401781050132269c5178bc11f3a07945ae8b570b2a1a7c24c86de934f09e457683dd0e721d0c15a8c730e821dcc3af83c1166e485238cc9a700e615945a7438586aa34621c1c27915da0ad41e090851f3a1bdc1bc8b571662269c11283830e32305a1c1c3dd19d50bae6bc827907820bac192c7b71662022c1fe837907c628bc65c8aa285d729a413c83c115da0f7437b8b3106aa08941c2837907e628bc4d38fb702820e0c39882eb02f61d6c3b78aa316c21754192438587f6347c1f18c7284f305cc13c42fb84222b2a13cc0e304f2) (ReplayFast.packedGroup 6 0x1832033c6db0ced012e0258449088a3382025cb8f08822e1a000c06700023efc21f853b2102026a000c04b00020d3e62b8b75088a314218fc58f0afe3d3491a84c08453163c2bf84bb040612e204dc391073e1a9c480406798be012c033844b16e9019e0008c568097000421f83a3072200e4025809b239208647df821f0c5a019c67a9257086602240c5c11b023e0a52033c09b1f7e00e48e4804b00b6000421f818b063e019c08d808918a2110c65f81c304510c7e000809b1f7e00e48e4818b0096016c08f831f0886317a18fc43f19ca324483f82451999084e0018ffe8317495c0c5409b8002012c04d80570dae03ac1098cf117da132c67d42138dae03ac1098bf10547131c5fd42138dae03ac26784c91a15026e000843f07460e4410980890236047c62b82a3088631445df809b05290a8e000804b00ae016c02c8213087e022408f8c57002e1b6c36c85870b16081c18f8c31184a189c30686470c8a151c36982a2863f315c36d86d9040e0c7c64e8bdd0c4e183432284cf19490c7e62b83990db61b642c3839f0b16081c18f8bf517c2189c30686470c8a0d3c2a38bff24b62fea18fcc570db61b641038c5f0c4e183432284cf18cd084e1cc804b00ae161c02c820100b6005c00086db0db20e7c103807904262fb464a8c2d096e33d4313831f0c1a32dc323829f069e340419089bd01ae29c225bc04b000210ce02d8c95048a070c66842138096016c1098443096e0d441228391073e32440e08432896f0e441cf81c303823334219d0750619084e109831f809601e41c883991e7a0b52109c04b00ae161c02c805b0002162c1098c5f0c8e19142a383770546331c2678be085470e641cf834f054630dc2678bd285470a8c5ee823d17c90a8e2198c8d19563294295831f05462b52219c4cf047a336a114cc9d047a335a109c399009601e400b86db0db2081c3068627042e32fc7cf82c2809700e4000804b0bea087c21f808707220e7c2f686cd18be49642058c50831733942208d04809710fc01c808707220e7c109843f007202140258019010e0e441cf8207213a070c114919103160862114c039087e021c2c783a3010a012c11481c3213a1b6c1c8857f073e025c25d811300ce466c7af8677052908a647f8115012d012e01c843f073e162c103804b0045019e1d183910432087c3168294809741c484e81368003012c628843f0002019c01c805d010e0e441cf82139f7e41d42f64001809647f421f822919ca3ffc29d802b0b22000c68780010c2e147c68a402ba3fa081c3198d6f004f327411f8cbe8007163c2bf8591246e12fa000c22923fa012c6728633087e1f7c5e180270f7e193c689802b1a1e19945df82071ade32741028587081a15fc36d858f074a40ec68b853b0a1a3ffc24786351f7e0b9c13482130a3e304c68a86910d42202440880010df61c9c03880028003202440586fb0e2e00040534229809610fc229865b04b6091c1148fef192108a6206842d0db6163c1d285870afe081c0238bbf0c663efc3df8fff0a7609a46b7903b05ce193c247850d24ba32346558ca512da423465487ff0d2212da033c04b23fa10fc5c98b871f7e14ec03386130d4e2e72033c04b170e081c3198d6f16f610fc29d850d1ffe123c7df82e7177e09a48fe8b93045217a42f5851f173a1a8440587fd0ce2019a114c20700962e1c3198d6f16f61efc3278b9b0b0e10342bf86db0b1e0e9481d8b9f23fa2e4c102843f0a7614343df86351f7e0b9c28f8b9d0d221a8440486fb0cca019e5cb82410b222dfa025c40d0db6163c36c83a50b0e0e642bf86d7073e081c201926d0c2a114429e8d6f2076183431a864f0fde012c033806300ba10cc5b8834f16da2dec5cf8b9b06420a9c1028ad515b608a434286ad21491fbe9368451040e14f46b7843f089a32ec5bd82050db21b6c206860d0c9e2e6c2c3857f0b1e0e9481d8b9f171e18d430a8403086e3fec5b885270642447c1228b830da22e7434886b3102a1fbc3328f4d172d447e5bd824116fd32ee103840d1ade0e8c2c7839f0b1600e46c6821d20e2427409b80232322025c08981150e9b32ec1208c988bdb42740e1830c8a7b49b4228843f0a7318c431685ef0c2a100c1cc839f0a72447c025806700d201745b88b7b172e2e745b6863d0d122e6c33282a70bda2e7c36583450a7917b61028691064217b43a6822881f710341d1858f0722081c6c68749010e047c04b8295004603ec10c526da3fa317a6e2c3a30b1e0e7c2c581150236025c0118dc520e204da8fec2070c4e47f229ec6d90dae14f2935c02d21c935be36d86d9081a35ba828c53b0a424142934c6cb1955499e2218a92a283011c1d1839122822aac14a52658d96345a8fec6db0db210348fe5053807e0a1c0879052a4c70a845714c79804e184463c52618936106292fcf4d18c5497664c8c91192a00ac6504f4d8db63d32344c6db0dae1a227a6c2891e9914f6329853d0d811f467dc859f0fa1496e190852b05422b52109c633042549662218c56a4af495c223844d19bd495e678844319c145ae29f916aa4ab2d3c2708b488f7f1b6c36c8207081618cc30644f1892a18643df84f09af3016c6bc52538bbe14da928cc5918e1493e1e181dea49b0bc4381524b8606418a924cd4f04a6091c74a426387a20eac16d83f104c6)) (q (ReplayFast.packedGroup 6 0xa9e03384dd0452414c2658b6c8317019c07d8b87092a137411483ff15c903ee03384dd045200040c582a701f644dc216c24119210a9e153842c862b1e4c18a40fb892a03ea216c18b0072019c26e82290dae08742168287196612545ac868715c910b601c821d04d218440338001085a2ee424c8bdb0fee4232216c039043a09a431b861100ce000424a8339a11a1fec18ac7f521f5062e0338ce5092a062a153c05d0bde431a0c5c06709ba08a400080fb88d62d22033c0550002316c033866d01f60a9c0c58cf519ca2e4c30c842d0e9210c418a418b8c4e47f45c5847f22ce428c0c5820119f50a9e07d8c5b00ce01541538cf50672015425b865f00aa334410386d90db6189c306800f0042007422d8055048608bc64a44b7a0263344325824319290a9e93680fb81f6316c15384b6836b01640da44b780aa315c18a84338d122e6a18ac467217a319a153cc5b00ce0154153831506731b4436e8cfe862b015412d8cd0854f03ec62d806700020a9c36886891a42184418a824719490c567f183150672348c31c86910cba1fcc40984630d66149c40d42a781f61a2412d8cda81f7316c32c80fb054e12dc2838c5b01f612dc18182a70c6e10cc12d8c4a8867019c308800121f22e1c033861100021e4c32d8b690866302a25bc303054e18dc0338611000212dc3fa8793188e1b4429c85eb170e2e7432d8a9316d2179c5b745eb8da21e4c03386110002091c6488ca90cb62a4c5d88c070bcf0a1c92544b780ce184425b42a780aa10b465b811f08fa080601c80010b0e0e646bc84a9010a32545f68059054e270410080d714e910b62a38c4681f7316c033866d060610b401c805d08ce363408a818b01f635f410e442d885a09645c345398cae01a4801442d98b60c0c31b80670c220004400842d04b22da48918b9d0f3200045498b6f0c1e10ce2318538885b0ad432c850687ff0a8489b8b7a8607015462b406780aa00042198cdf19ee18b47a68cb700ce33d42f38b8b0072087c173825719a20ffc1818cff085a303a2f3c06719ea3d3407ec259196d019e7a68cb704062ef431686db0db2081c03385e7171603f411f8c950c96436430684f510bd179e65b800108fe2f9c8518c9524c633ea219c207081a47f42198d0f0c5a3d346b78cbf193a08fc5c9803900ba119c6c68dc5043d10ce92f84328a8f119c08f8d8c8867081c2198d6f0c5a3fbc23385ea8867311c1208c42885b185454987030f26179c87c428d8f32196a02ac67120b201520ddc057007215fc08680c91f6a2eda02ac4c700aa1a1411480010db61b6410385ed1a3612540dd8d130c4e25cc2198b4883771a142638055045217b468d8495085a000432c8b490992120c5fd803900ae0a342f7821d0376044c4e98bb709d2158482b41bb80ae0e8c1c885870732331c14a8257021a412466d81bb176d0a3632c8055085a00041148b490906161c2c5828d198e095c1208cdb194a404485a8547186e348c2958b54851b1f4414c828c8d0b015411486db0e4e339431386ad00aa338434286a10cda1c9c672862700aa338411486db0db2081c322860d0ffe2ee424c89728fff1c9c6728627040e1b6436d86450c1a003c10f821d22b6324422d805504520e8c2bf8c0b196608fc5c3810d176e3ed464346a180aa1a8467047ef8db618b4144867e8fa300e40e187c88e4f015467085870732131c2648ced17d2456c6488245048e09046668b87196600e43e48113037603a2356c67719d11a862648be88d0b131c676467180aa316a32dc03124c117b636d920e8bd72e5c12c8cc280ab17ac02a8c4b04b6091412b8b750bda310a323c5030b82121c3e845ed88fa35e408f8c4680ab01543658c6e896f000432e443190022f0a146ccdb048a329202ac5eb051a190400086db20b233b430a80551a36080c3168677096e2f2a02ac6150c8200041cc865d0fea1fcc3c9903900aa30dc2f68b9b086200b463c82590a4e10645e58cc7091e00fc08e828709fe0b5c27e80cb20c603342b0919906ce3162309cb971e9a2dfa2f6c03908fa41c218fc1c309710a36146831f0bde1aac000857f0dae162c2f686d50c1e14943718b5116be15942af8a3316ca1bd45a383751622489c0a28c188c1f010c89e45ed8da200041c883990dae1b8c5a8855f16ca1bd41fd8b468bd70a3462f441b87de2d1a18fc41b040e1b6436d860d0dae0c7a25cc11f0111106e14686310c5a17d4307864100020e442bf82070972343c6748d1d0cba1fd43f987932072499c02a84cf182a30cc5fb8043037204b402f8023011e2f1c018841b0a1a079481644b9800212e436b85530bd31b8c5a844b98c62183c146800109721b7468a44b98cca190420286d70cba1fcc81c8055099e12e437d869118722ff402f85e90d5a2d4423e8b9d2156091c65445e9969a10c423e8b9c897326643438906896f123c018879908310a3623d828c863f1b8c4cf428d851a12dc18f80010d8e2b8c36b8b5113a20afc3718cc8896f189c8518c66863f0c7c27e428d896e045c25c828c8a7b1a1c5a844b9988e435c11f8c42896f189c85184b8851b189c25b847f21460a3408a84b998ce133c5eb428d896e11fc14644b7896e3d3423d8b7f0c4e000485190d91736498c5bd44b7896e11fc8b3828d03170e8c1c8818a896f1b348c044338cbe) (ReplayFast.packedGroup 6 0x2f42608bc90cf11ace06b8e048d5b05dc71242f5a3da0bd2350c5c90392140c56090448d1316d405e81e68c330efc30c468587d6061a338c5b5239d197e16f83e916f9196e798844b08a23d8232bcecf1aaa112c7694655888a357231fcd551d9a111476746399e323c4c11f8d7286e70efc1b991c501160e4c165905e8c6b0fac638461985be0d9c186461385be0d9c1f083448c230f8c8d645ed86ea46c22f5c9650286220a2f4d1112465179e33788328b2313a442f458f87d243ba29cc0d71c0d141e7c98f910992388a25bc9730cde23e2230c3e322a5116e1f78ebe88673b341f78ebc885b24f420a894087ff15e47cb434d8d922d9a19cc6f1133d0cce3fc80f2865f16bc457431f8b5a47da18ac1cb0abe2272182c017001e021a181c40d08160c0c76d84471dbd0c0e220844d1dd10bc6228879a854f1cd43e2851485470efc1fe422989323b82109c4e112e508062748842837f2a3479741bb964211343cc40fd86660cba07dc05b037d026e2888a9305e21e5a033c04f0e1d01561e18bae8057186432d402789923822001cfff017e2efa000c0551f7e0e441cf8001000611bc82840018002000e0018c5a8003015401386db08161b6431990411f7e0c140238aab0002346c36e8d20800301542378fff091e011c555802b0f7e009c32a8635177e09a400080671e06184419c40678002015423786d70bd100ae02a87bf004e192c62f4027800601545df8027228200ac3698d048057000c02a8bbf004e45043a6402780aa3efc18282b50da6317c013846f00560c7c30986dd173900ae02a86d318be16440dd80551f7e0c1401586dd195100ae369824718bd009e02a80031932084c23b8247171d000e02a8fbf177e011c1c8839f09ba000c013847720ea14847ff8213061a070c043808900ae02fc09240278006448402a4003804e0154001809b00ce03ec8fe802b0b22343a07dc0550f7e33dc67a85910c9632dc11f8c9480cf026c02a8003004e019c67b859101f9019e26e805500ce081c02a86331ade1964100809b80aa000c0138633040e2e5c5c5859123fa0ffa001c4dd00aa000c07d86db00aa102c36c8633013641043df864b0452096415340fb8db6015420586d90c660a8c04dc0550f7e026c07d8cbf0c8a08a207dc0550f7e026c18186d701d608fc07d4303972619141814201862a3efa07dc4c71949026e32c80551f7e0c5488f402780aa18cc103802701f6026c10083ff069a2e2a1ffcb7f172635bc1ff434d81f6009c04d820117262dfc1a683ff84822dea1a6c02704020154319840b0db61b64151d0410605080682c8055177e19b41d1839101f60a5410082a300aa3efc023840b073e162c103834c840301545df866d07460e4407d829507fe080467d43ff80aa2efc2308d8d017e3ffa100c0fb0cda01545df83a307220a5402a820108c23efc023840b073e162c10384cb17da0d3602b810d011e412404090010cc2334c09b420180aa2efc7ff80bf1b1a080204dc055177e19b41d1839101f60a5401387bf1f7e47f4322834d08f22eec29d80bf0112058404d42a389920a8a1a6cb8b0607131c5cd40fb80aa1374001c0030856156c109406788ba084a013c4dd00aa019c18180550f7e03ec328806708ea3efc18a80550f7e03ec328806708ea009a18ac06d07460e941cc850704b2308a07dc05500ce137407d8303800623b207dc05500ce117423a80fb04b233d4153c4c71a2503ee02a806708ba0a9a033c06d0cda137402a8fbf0c662efc00083a30b1e0e941c883990afe0e7c1038fff0a76084c25f8a450a3e02fc186806723fa35bc07d8c2280cf01542c7866d09ba3ffc5df857f097e02fc109800100ce03ec153ccb70453131c66340fb82062742033c0550f7e1944322806718bd0156181913700a9019e1238c4280ab03ec18191fd00aa019c00082070452339464e802d0c32125410284190f22090c66b86d11a2a0c54689863f054d0c5620686db0db21b5c3278fcd0c190a9e672861908061a2468986650df61a44932422980aa08a41238c908453019c07d8055000249ac3c987f5048e096c64690fb0c7249a20ddc247194103ee1a6830301f644dc65040fb869a0c0c8fe8d0f048e015603384dd045201541d18391040e03ec31391fd19be2e2c01c916723920ffc1a68cf7052a125418a8cfb03760a9a18ac6db0db20c521ffc0fb00aa47f45c5916704d2337c313806709ba08a400082070fde302c67b8bbd0c32125432d87950ffa1b6c36c908d19f60c5632289730c1903ee02a80fb18ad0a9e2658bec81f7019c26e822901f60a9c18a85ed172d0d3603384dd045217b218ac06709ba08a4103831519d218b43f78d6f085a32ca18ac03900ce1374114800107320e7c235834d07fe0c548388fe3092e307458f8c43064231ba18acc6304062ea2153c0fb081a019c26e822900021b6c36c82071a1e33945c982030c5a1fbc5e18d6f0c1a32fc24b8c9d0c9e344c150846b15c103ee07d82a718be314401c8399073e0c547f183ff80ba11ac1a6808720e2070c1a44315862a1a241ff44318386021a1ffcca50482331a18ac067092a1844621863d00ce000418a879920690c56019803100ba11ac84e8d8d02322e92153c0fb0865062e034872481f7019c00080fb17262e1c31b818b16fe0a9c5b483151641))) (q (q (ReplayFast.packedGroup 6 0x282a197c00107e60cbc64143f384de09b45e3434f80b610c2197c27117590c7e574868716c50c5629e8ae2860b046c17f430380b64272117c1311f820e247cb418187ca452a057c00f015e0602100c00f016a41ca025ce671aaa068c7184021801641b200ec4e51691003e00788ec802f1f143d5400f8ac608bc00785ed1329003e0108017001e00742bf85870abe020c3f8401d8042005c007801d0402012c2d585ad0bbe16bc18280e50abe153c48080830bd6137c40042018042005c00e85dd0ba20394182404b80423ef42f081cb0b02155c1a7855f11a2254c18a846510f900864768201240a155c18180d1063e0084468804b0b5a177c19783f30de6102a1f9c43f07e638da205c893028626121f9c6f31119012e10083030ba212da010c3030ba2073410085570042003c2d788071f7a0e647d98111021a012a18fc3030ba207341008557087e08bc30185f50042003c2058877063e16bc7e788071f7a23ac05e893d085a19fc3378ce8863f155c11789410ba207342a7843f081a234444c8143063e10b42d68fbd0fa2303a18fc43f045e103420587d11c9d0c0e2ab854f045e008400b8199060621dc4a18941117e05e418f88d10ffe226218fc22f060621dc100854f128622fc0bc8021002e06642ab843f0c0617d4007840b0b5e3f3c40388eb017a24f4216867f0cde3a2a181c2010a9e155c181860b096e177430185f5081e102c2fe83f3063d12de30185f5002e0d3c2f0811b023e13dc028889d1f7a19ec25b8c628c1716b42fec6f311410c0e902860b0c0617f42fa840f0dae173c37686e7072e2cdc36385df0605080611792050042005c10089950abe153c2ab893910fa255c4a985031202230c0cc83d102f22de473986ab0dc6257c481c5cf0dcd2406117855f1272481406886f312bd0fce25d80bf0cf1012e206840b00950c16182920507e523fe6ad8ed1035238da47ec4c71ded23e62bf85870bc11fee06987fa845f08bc476c201132923762bc8c7090bf16f42ed481d8b3a176a19cc3e1067120561b390088ff726fc85746e981760a3a19cc3672271080610083388c0f0f7c5bb4581802e003c23e8082849320742c08249049a08d479c458190be08dc66c44cb87ca1ba21f9c4cb1dea133c7004305a40a132c26384c91c0d08be46e85df0b5a16042bf85fd0bea008400b800f0c0e08bc1ba86d306de0b9410f8ff31d861fec1f983f5102908be2b1855f060a17f42fa8021002e003c00e88ed07c60fec1e0821d045e198c53b48ed8abe17f42fa86630ac6153c0108017033223b490290210bfa181c36a86c124520f841c590ab068923b646e808b0b5e23442ef85ad0b5617d400786070d521b341df83fb0726417c16587fa91cb111c2298d9c899748142068ee71bfe132c776404b809633c45c5844f19bd237646e85dd0ac6157c18287f192b60d3e206840b069e1fc47de48dd8abe17f42fa895b0cc60c0a46bc0bf09752346010800f0ac6155c0b548af8aae05ba452c3e703f922864bb898f130a224c35088dc913b005c0288fbd07220e8c000828e911b25dc26f895e8bd7432420688a112d2253c2f5842f1c69220e1f78ed490bf3cb411d8f4a90af044c74e442d885a24e2425c2251cc5210e63590449073125c24a8dda90670b2c413c3c1104d204676e8d071de51fee00b800f0ac6157c041885f12b61fec27589728fe3103420587f08b230f0c1fb42018b220fac8ef8591218a16441f585d70402008400b8cdc8f3316743cc4303860610342058edd1dce110c77847ff828638922c8c5910bdb1bd44a5459187ca17b42c8820107ca477c01080170ffe1b5c30185fd0d161ba444686ed0b123fcc00e80ed0bea003c30382e5043e20544088c73011520461e083f5001e17d410f86c7220e3c3408f8e9d06ba204240ac603003a0ff41d382cb04cd20261338aac8b23176440485010b221bd446b85bf040222344a5885f07ca035c8ef898b03de3e942ad87e312fe165c2ed480991ae007400b80e51012035c2c88e009023244410888e49013164437a88d70402008400b883910960f948ef819910ae05e473647ff8c0617f4345900e8427488c0ea4201840215942aa85d9081a084c27d8ee70ffe262a3e8c81112851b261f291c68403080436488090aca1f44272895a9013180c2fe868b01a11f462ae88090aaa16f42ed87e31f4a1f44468902512051f462ae88090b7a176c3f18fa50c0617f446b8c050d16403c3e84811885e24e2404c59d0b2e22923fdc40d08161fea100c201101620241f585d70aca176428081fd037a20423fdc7fb1efe110c409c44b1b3d204642f895b09d210bc3fd480b8d8e2d9a404c55513152006206840b1dce3b742228d5a8403007400b80e50aca17642808555081a262c4008201205e230a400c5650bb214042b2885f081a035c2748e1f0fff10bc4ad47fb881a102c7ba82f11f0d1fe688285da898b13143bf472ba28a050c39547f78e7248c23f9c42f09a11fc66538b728fdf0fac8ef47d1a04a23f23dfc59d0fe11e6e0a2923e8f33176c7f091d08f2f1cf42ed479187b648523a6c17b248d1d261ae821105b62c6a0ebc09903ad14960b485248e4f07547ee85168cb7196c78e8d968e1f1a7c71f470385721bee12f80dd19451b6e34f8ea68db3089475a46c98c0617d4207840b0b6a) (ReplayFast.packedGroup 6 0x81c0cb85af1246155c354816f1f2e0f2413986710cfe03fc17986ad0cde21ac0a288f08d5b21fc0a2896085e73a8c1798f0081ff38ec71f869f01fe19bc4784273801a007c2b1855702de17dc30486a91246065c0408837109e21e40a281e910c9065e2b185f7001a007c30481690aae1aa41398923032e05140a088a2832f005400f8e3f0d3e21d445087f7032e24a435688c890f316bc006801f0ac6155c0b78f970792153c47a892310b616bc7cb83910c12007c28581cb0c0a006c33888790ba2388243cc8c9118a2334337861a8a23081c6ab8d3720ca358c288891a8e1f003400f816f0bee18243548879122a25440a2870e91c73b8c76d84cf1bf922e62af842884e7158c139888490a718142ff885290c3157c27e40818bfe17dc040855f0cc51fde00a801f0ba21fda040c0ef0ac6003400a80810412081c42348538d161b9a353c6a7128d211e9248d4f1d6608e4750483b90a620ec2d4921507be0f5c43088a1108d21d6379898090e31abc4bf48658d3e219443886f311b121c61048e430342005400f88a1032e22e4715817b0642233435c8e6090cb1a7c2d086050bfe0f441f986a7130e1ae434589388d4f1bcc4cd427390da219443a869f12ee1bcc43888a1111d06d6302801b0bba464a07ac5c502f2241a072c0e501ea395c2278e4e81eb11142248e5081cb34ec69c84411a79032e006801f041a081c18583090d4e05aa042c0ef010a09cc065836f11ce0b2407a40cb801a006c48c80c70196312c072898505ad032e006801b018e032c2da8209002a081c88881b520f2239c261835f11c526160e58984836b072c104800d041a081c1f083c321d60d147e481b5187a093c5ba427384e602140778209001a0834103801b058a246406380cb039616d44c582d707c20f0c87583451f9206d48888c4a9317263c07249198412081c6e58dcd046e3742139c0ef06de0b1407ac2cd01e909b61388ea304da3b12138c27304e23a5a07fc9190d3e2582042c08501fd1b6e10886da930b0f841e18fc881ff03bc47a82c501fe03d407240ff91ea03bc07f89850412003400a820d040e262a07fc8f501fe2616077898506da0b5a4c2c0a101de003400a8081132a0f841fa898500de2dd45b98fc8930b02644c28fdb10fd265607782d6931748cc520808081eb082475582071d2e0824761823920d2354a072c209040e3a6475682351d7502160778209001a0054106820706a244440408a4101de003400a82070412444404280990036262c077800d002a081c1049111010a006c11b82511d6611fc75880f501ca37da4c7c209040e26d4755498b9d2a0914750847f1d3e039486640ff813203bc104800d002a081c00d8f0d2466021423f80e501fd2616432809d10d525fe16d920a92ef0d4c7eb497389ca27424b6c96d1a9239fc0d48e2892db25b469e81a71c9525b60d281a31b2925963c58d4c92bf16843bf49578ba222324a1cb1d0dea250c59849538b82139c26cc42f09b1250e58e854f165e2a240a38a570ac6155c50a904516561cfc39091768c6b32f439841ab8bae18d20a3c1ab1662051c239c6f5163906ae2b18a15035627342af8b2300e2051c58e85571656153c59786f31666173c4a18a8907d607f44a789528357158c50a8fcf156e051c58e89310de62ccc2a785570b9e2cbc595888d12862c9c544866f2462186c4ab8af8828f259454483c3028e27344af83fb06a211cc2d78f97027225b459983df0b96471c2a78a15165e05e403781aa92db0f0c4b6447392e62c9c4af89cd12ca2a2459886f109da2ccc36491df142a2cbc0cd817908e525ce7ce83c312be0b441fe496d87f625a6365893c92bf27344b28a8907ca2ccc56c80d501d603a43438e06828f0f0c3b28b27028e0f94599895f0de22cc47e7916d027a155c2af8ab70cfa00f45958b23084a19bc26f84151f01051e1e18ad90eca2c9c4b28a8907fa0b2c55b867d0cde25a4598814722da2ccc075810f0d0e0374711496992ca2a243788b330d92477c50a8b2f033605e473849659262252c59883c30de22ccc30882a492970f0c2d7916d12963e5a4afcf970b5e1bc4598495b8de22cca4abc3c70b5e45b45f788d121e9254e21f842f22d635624a7d0dd00163eba4a5d24111a22f12154c2a9242d0fce7dd83f316ed250e2a7855f165e2c8c2e2904502f2140c3a08707128310bc297493d8b9e490a49cc5d30dcd24462e88fb3001e07f2483c3d112032ae40f847b98f724092393c5a302921c9a476c17922f10fce3e2874085df0bbc1f948eb8c761854221865c91a3023c01e800e91873ea445fc38903c9228635d8ba0913b018c7fd40f99dee382407c8d64800b353400289b691331b5c1f58fc09127140c2dd852e911b16b427b85e090fb16fc6ba85da90ef194407e822c801f003c7d54055801e0152400c00f1a3d1ffe0078c7a8fe3003c64247d1801e2aa2376c00f196919ee0078cd28cc3003c677460d801e3542305c00f0cc1180e0078bae8327003c0c94165801e05922fec00f232117d6007905a8bdb003c82345eb801e1832011c00f004516062e986b90dcd12a608a84a88a7b0dac80444b78a4206e480344658aae05b2216d187097e1092207c03b0849103688183490455102e55a866f160d0cbe000832f18ea2ed41398cc287e7069450289ef02fa)) (q (ReplayFast.packedGroup 6 0x3ae40198ea90da608dc76c40338da601dc6b291291cea03e4720812b00523b9401980a51db2069404d893881f301dc6b291291cea12048b380a5009a3ae489f81c11db20d2c044831d14220d9411e8b1305963b2a052c43f00ee35940528ea9007203e4777805d0c9210ec04340f980ee35940528ea90072189c21f80291dca110477b90a3095208d2052c6d31db2013411b8eb880ef258402682431d710136026911b1aca192c3698ed9049e3aa423d9012809f11ec867404d9dee446c07c804f1db235940b080fb1c8200a4772911b1aca3bdc22780f9009e3b641278ea9047e00cc86b92351c12377c026808d092e01dc38887930e2a106405285e5027d03e686b80f8809f446c6b290831cea013c0148ee5089e08fc07d8e41006601dc38887931526052a11fd11b1aca03ec72081a903463b648418e74846b08d4704416184aa3b2a0a5c6cf1e1103ee36980fb0606359476c864b049e404c75440fb81f611a477740fba1ae11ec28f40279dee009c77740298052058407d814b08ee35920a5c029029605868408efc8297091c75c814b1dde08fc77b816100c2009a11fc46f01f505860b087251e0d05860a58eef01f611bc47e414b88ba03ee014814b1db2058475482530476359407d8eb882c318cc307414b8052011412d8251048a35947548eb9121a18cc29d8161043d00a60148efd047e3b2c0a58ed90c2e096c12882451aca3aa475c803b20ea2434319853b043a087c1428d291881185e0a58ed900523bf423b89348317062c77e434fa26e3ae20c5c63b03163bba0a5c23f1d9631b4637814b1d720d3c75480470c6644c489b888f043a3bbc03082811c1212e643b8234869f052c75c834f1aca00a41298efc869f00ec23b834e829700a477e8fc5008e08fc76580291dfa091c6b284772182070c04384b91c1201740a5418b8c7a18dc75c818b1e0d147e0138ef688bf3fbc75c423f80523bf428f8ea9008e117c11f8e0900ae11dc12bc2571301117e22f8d648a3f00a44a8423f88be359428f805b226e08fc855451f80523bf41208eb888bf00a412c8efc847f3bbc3288234805300a423a8e090c4a428c22f8f07099e3bba11ac4cf1e0d052e77784c91ded00a6720851f00be015c0308e751aca3ae40d1812b005208d4754823f1d96001c8e482e7223209a44fb8f0308ea41ec29d8fff120e3c24286848f1e0e185c0a5908d0ffa1c8a28fc9651d52011c23a853b0a3e3c244bb8ecb201a3ae411e823f1aca26062188ed892ef27dc36e8f0292cb08d486b8eb8846b08d4765896500ae044c8854965847235924b0c6d31db125461268efc92731b34784493584b63592494d031124b3c1c235847d11fa3bba48dc5a5090e15da48cc0071ff522fe04884a7202d12b60fd81f90af222fa213c427085212b425285190b25245600580070339243601c912a920f191480942f787560bda47dcb8d1ee51efe27487be8197032c07f48998bae226200ec4e1003918461df861085e3113417848f18b7e2faa40ac3e110290c0e24083028cbf0dac32f41f58b9607d2473c14714ad119e23390bc91b30f547d8431787aa0c5a466d10f16590e061c08ad6896717047ea432d87aa0cb21bec37d096504fe019813e85ef0f3417b4801878e20023c4c3ab0f1123261de8c08918b17047a848af87762fca451c3dd1981223e00091329113175c706488587ae423a43fc36f1f4121e61f291de904b20943b482f88ff7082c10686d707ca0e9a374c3c90dd10a863fd90af1c0e0a846fb48758422248a436c3d12426301217cc35305b60be2435cfc51d71041e27481068f7f0aec06c87be90cb22ac8f888f4909f142c71048458a3210423abc6f901aa1d5a41fc14112c920de34f85108197173c2b18837193e032a41bc00d003e081c2b1855702d620da065c0cb001a007c10682070aae1b445ca483b86221b4418448378d961b1418742718ba207f2136c26d1bb609c46e5826f1b9d1fde2df90268e4f0ae41f8470f82ea14ba33fc6cb16cd01fe287807e8c730adc11282111e150fde34380dd1f4501fe1fb807f07c20f941e58639039216fc33f892511f624d448683b704be0b6c380873f12f6409c44746f98b7e386233fc6f107ed18e61fb807f07ca0f8c37888d887ef03fc179407f80fe065e10482070da63b0a03fc8f5032e0fdc1e183bf0cfe081c10482490cda17fc2fb800d003e006c331847908fe1be425e80c700fe05a444489230c7222aa37cc66f12dd065e33f819701151b6e1ae81770d5b089473c41978dba082410386d1032d18e60a08e2f04de38b20cbc639032e3ccc11c8d8e8cff18142fb86ad0cfe18142fb8209046a19e475a46ad840e18142fb86791d4519fe33c8ec48a23140c39342f38c0a17fc2fb86090b0509ce2ff85f70cc5065e12582351b0503fe07f8563001a007c0cb85af115e43aa0cbc55f032e158c2fb8609040e155c354827310da21ac36d888484e7007c00681690bee1824354870f0bee003400a843f00ea021c2148510832f03fc2b1800d003e0f040cb85af115e3e5a0cbc0ff0782065c00f8563001a05a407f86f70bee005430485570a9e157c354870f033a10a404192410a2209cc038888884e7158c4228837107620fa0cbc0ff078218142fb820b040e0b2c64486f9051d03fe4a385630c0a17dc006801f0c12) (ReplayFast.packedGroup 6 0x1e7228fc409080e170c3c044d382f20c6a25cc409080a101c2e084d123d614b221dc409080a10ea257c5dd0b5e43ac8b981cb0dae408445f851a8953155c4be425987be172c0e38409080e15dc12c873b02ee2f3c496891d06cf0f841b391b088ef170c18d445f8b3e127c00b851488631224065410b8216252218dc409080a0c6a20cd0f522ba22220f9c0df01fe19c2085c563021607cc218431d8b8a09360be8c05203214ba0f9c88b03e6153c4c4824d11a907ce135841909ee25c2085c56310ba10644b8855f12b2222c0f988d50a9e155c4c4831d1f3a23dc16385d100e2139c2e0810b08be02641c4916c83e7157c4ac83d109ce07ca1c6c7a50719117e2048405080e0e343d08fe50f9a134c56e852e83e7035c0f9441988321bcc4ce443b845e453a20cc4190ac610c62ab831c883316bc2e786d70a9e123c4c48fad0ac6222c12688d501a20fac1ffd07d119a316480b438d880610140388454863b0c74456437fa24a145218ec88b063a25f2085c403080a042c22a87a30e3909362e2824d203241121b0c3af06c21ccc5e7434f82f61e2218ec40308120a9e2d18143054e45da18dc22f0f9e14ba180c2a717550bce390884c851b1f0c28a427391b606ec458426b8ba216bc2f041f3880a101c2e48ff903e5095e2e281c90812101c4af825684b3072420484070aee1d1c0f842578f9e09320ecc1d90fb10936204840502f214ba11fc06f06c606ca11ec0d901ae29e211acbcf21e625fa117c40708121dfa114c0631031026e0da838d012d0206040809a843b17440b281fc841b12bc6f6420b839608bc2c942098142097c15d870b115d081e1e481e48403080410389e70292287a103c141028a2972100ca4b1412050c58041c1821a41e2006c00d11a106f60068910837700344a541b5801a0802057c00d015d003e006800e80ab003402a4197801a20020c9c00d0cf5062e006866082cb00343064161801a182a0a5c00d0c0504fe0068704825700340c940ff801a059207dc00d0bf903e600685f4819700342f54023801a008a063c3e9045901fe0ef81e1071201f62bc81fc802b1a1c37d400d801a01f403f83c1191219b401287fb002901f603e800d032d01f60068209040e092403e855f04e502963378f02810b4784030c0611e8208e46df406184a608ec6bf401f878e225a006c00d002b17fc2fb8209002a083410386a7010a157c07f80610cc60efc184909d14ed006e1d5886c801b003430285ff002a081c00d801f05961a2c80f80d111ea16242e980ed0ff60efc1fa80a5023e21d474e40a58412081c2f4401f803e182403e85cf10a61ae42ab850b014a1b5c00685df0196072c0da40a58b9e17842d780ca813720e46e9408581360bca03ec6050bfe17dc304807d0b0502064088839045101f637a8946801b216c15a800d06fe0ec41de83bb128e22ac47a807d1f3a266c4848e1b12dd003642d800d01022642006c6f5128e003403e809a801b1bd44a3885b056a082c10388ab010a003448480c701320a5c33680250149031e4db87370e3e041a006c8ab10b6003400d80c711ea02745d380a58ff6026e378899a810b22ac0e386f5128e216c30285f704120034103801b07ea0efc1e089230cf2031c04288f510ca24c404e873105b6376c6e58dd11b9a09ac18d877880fb072c1e187fa80ef1b1418540698822164a030c37501fd00e68bf91cb0dcd00ce10a87f080530d0419e83a6804f00a477280331dfa009c21f8443089a11447778ef71aca00e47658fef0a8e21aa01cc0331dfa00a4772802708a235942218eef00ba10fc07d402b87fe07f2013c0271e0600e40158d648073018475c80331dfa31b4637825904b6094c7658ed901f23aa2015c0271e0600ac01c892480c300cc77e8247047609046b28ea900fa3b2a01cc0331dfa00e476580611d72091c11d8d6500fa3aa2030c0391d9600cc77e8c6d18de01a407c90311d52094c6b2403980663bf412c82411aca40c475c402780663bf40138ecb04b209046b28eb9005640c4783803908d63bba01cc02b098e11f477b4027805600cc77e80611d72091c11d82451aca3aa476c8039038611ac23e87c9004d018601580291dca00cc77e861500d2018404d8ea904a6359402d81c30fb611f46ef81bb1ded0186015806900523b940198efd0c2a31b403087251e0e18dc447803f051a377a034c0331dfa3b64494893480c300cc77e8c6d18de0044003806100b601a47048d651dde096c76c913100ee0a0425c4077a26208742f785f1045a099c07e402b80523b940198efd0c2a31b463780771aca00b412c825b048e094c7658ed91d723aa404d80a51dee03e4781865d0fea1e4c079802b091e377c01f8287023a46bc44740f98c5a0a244fb821b0012001c18090ab0bf2099c07e822a814b03e477780331dfa026c0148ee5005a18540dd88eb1bbe1fd4052879321ca3c0a07cc0331dfa091c1a740a580663bf412982031d51026e019818a80ef03e477780331dfa01dc754824d04a20294765407781f23bbc03b8eb900b600cc77e80390136095c765409b9af200e43ee809a81f7093412b80391d5103e622f807780663bf403b8ea90072091476c80f91dde017421840f980663bf41208ecb048a029676c907f2182026e08f851e80ef00cc11d8efc809b06f44a74033809a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d40598b890eca02f47da86710186053412b84db0b07234c2e08979123e07240ec44db89b6159e37a88bc84af07941c4850d03f2230c0c1825702c11436070850c8a5b47bc02a850d81be008a26dc5bb06ff072437a84da8167005c2ae837f0a1a02cc42084c30dea0e6c152884881670dfc28685b50a5a232c06186f5127e3f64059816120fa1172296c37f0b7616d426180c30dea147e2cd8403080a147c0ec869f189a314c634862f22a9147e2018409122643ac09c851509d242a2286c50d06fd09362048405049914360e485bb0b6a166c18d817d09861bd426d83c322d243ac495813904fd136e49f81d912250dfe0858859021604120ecc4030812101c2d0869f03b10df627485da84ff100c20484070b2e0dfa00bc0171115026e02a83e70b6607e47d4818d0b0a06d404d831080ab038413f4017915a0ca41be801702f2015437a8175117a41f4378894c89ab12a4465405582ea05e402a44d3821e1eda02ac403080a23541f181f920fa07f42bc90eb08ba015403185211db51176378898287371bc4431437d86520df4456839b11aa11dc378899c86fb0ca41cd845c864f0df4193445d8dea16ec2018405117a166c378831b129a314c626845d0831115633784a2887707cc87a439b8b7607242cd831a862303fc84842578b0a026a0f9c0e103e5005e085825708aa136c45488d309aa005c21d8858802f042c28f896b0b42005c2bc857f0622247c30d866f0de623cc5b5894486231434215840308120f1c640904d09a61f0428a81390622077c1c9839b0156443c37644d38a4e134a00bc5a10216100c2048407179223cc337861b123e0f1c5f781e50272026428a80170945147e085843b10b21d9437989448877168428685270216100c204843b01c6147c48f87c1028a145226ac4d50a4e14340858403080a3b6c6ab846b0acd135622a85a10a1a149c21d85c30806102428f831b0f82135226dc6f108a913560d1851489a7147c21dc10b08061014629843b189912a61f1807d21d511de30882a488ab095c4ce838d11a910ee22e8566871b03443418b670d56102420284070b8214b43e987091ffa136a194c10b132509660ba907c838b0894194410b8216153c0e2843b04b226344538273927a0f9422a42598876071412c810b0952157c2028407071a257445882730b5e45cc87583c3013204e422f8975112e218c06b85330f3a24dc0bc91691121117e2018409080e117a1c6c259071a042a22ac6cb233110ee21d81c50a9e263423b84a90b46100c204828d08a911de08584a90a9e050c0a48887239a247222ac4550876153c08581c5131a408434182590f6a101420384d50b92034c87a88ce88ab10ec2a7810b038a26348108683038e09642548409080a101c4af87b509a110ee0e2843b0b8a115423b84d302f22242269c10b038a10ec22a85c508ee05f449b83e102ea12a42d181c706da45a41c585f7069111de25485a3038e0c6a22ac5c50952168c0e385fd021510ee0e28259021610ec12c810b095210142038bc50a8e490221dc8db071b40842c1893c838b042c25484030812171c2e1838d038e168c28f87c1038a11dc21d85150a2605d4357813902921a7492088bb0c3222da0e2c5c70b8612a41c685a3038e08bc39f851f0e62042c2af83df16ee071443d8c0503aa249c8ce8916838b0e341ef85c70b8612a42d181c7045e1cfc5bb851f0f821e840e982590216100c204840508aa11dc21d851500da05d40be86ab027217ac1bc81c4871b171c2e185e50bfe0e342fa81e90ac6134a2fac55f1136042c20388950c0a2f144ab87d301a620f438488c4871b17fc2d685e50b8e170c12c810b0952157c2018409037643ac3b281390c06230442085f50a2a21a41c687c68c07042c2ff85ad21d604e42f285c70952100c20481c90a3e1f0428a45ff8bca171c2e1810b095217fc44f85af037617d44638257110117fe2f285c70b86042c25484030812180c0e485ff0f4e1eac3e687c50c0a16bc8ca90ea8c0b042c2048405112a1c3c92045ff84b2042c20184070bfd180e2f285c704b2042c20184070a3e1e9c2ffc49f013245cc45645e58b4212a22e3c54f1311096625485a109ba153c2af825912aa171c4ae85ff0a9e157c4aa85c30b5e226c2b185e48b8f153c2af825912aa1374085893d21321aac2d7889b038e170421d425989ba171c84c899d09ba171c2f085d10bfe09622fac10b0952100c204840521d60f0c09c91690be917fe2f085d10b72042c2548403081210142b185e509a643ac1e181390dee17d628a87c10f9a147c29681c90d5e22ea269c89510ce072426945e5821612a40e385e508760c6c1f0836f0dee1aac0ba91f48bcb100c2048407038e1f6421d87c50d5e14540a1887284b3042c2a788cf09ce137c42a89670eca229c12c85f48b8f171c2f245eb821612a4433887302920ce443745e58b5e16b42f2810b0bd6170426f89750bfb24f42fbc6ab087517ae2a784df12cd171e2d785ad0bca171c08584a90a9e100c20484070fb21f1428a85eb02ea49042fb88a7112a158c0bc88668bef12a42048403080e1f643e285130d3a145409c810b028605242fb843b0d5e158c437861910e517de2a785f58ac6221a2f5c4a90a9e11dc45385630286221a2f2c1c709be227a2c1c6830d5612e22a3c17501a6) (ReplayFast.packedGroup 6 0x1cfc3908d4d034a06a46f98d330042157c7d7449f91be40945754313833612bc6f9409d93b6039c2d685cf204224f47d6855f0626193455e8227211219ac334809d09aa26da04ec0e913b6026404e809709822b247d683e50dae0f0414b803901123efc023806b170a1f42073c5ad13b617445e292410c22127c02f85570bc2039c075831f02da13cc0048e3d010608040388d608193276c53381070192136c5508b6309722ba226dcb550b9e3eb44ed884d09ab1cc47d28aa10b9238648138ad48193276c533810707c62f1492086110aae032404f8b54819305b4064867d019a376c6e48141081503261e086f707fa24543e480c900de3492040c081102112e6175873f05e62d52257c177165d128e0a081431611127e2e78fad127a2f14920805f18b2426489a86cb0115117e0a1922088133e644db429b88122d0c083829b13b62a8407480eb063e14e222ed14d0dfe3e6a21ec3c704fd102608381bb1685101e2d48bce820f2d8437a8107168510161ea897e855f40ac15744038dea2d0a1c6c2db1365041e5b0810706e611dc1c68a2c87371fac63b920d05c90e362eb92430d5643145748b2f0c220dfc586873105b60d5c3b789b286ff2c348e88a66820f276c08286f516862d844ed8373154228b41bf8ae90b7e276c0838f9d16aa13b4017410793b61be43a1871f15920aec4788b55020e3f6a1bfca2d15d2166c37c8a670e7e1c848f88bcf15922c341e0837d87ca46b21b9c6f116c5041e04c8106865305dc43e402f81aa0f6c03782bf005d0c6e8e1822b00ca43a214dc26122e616bc0e586d70b9e408449e9099117e12bc8da859284ff16bc8b68f97007a023e1f3821d011e3eca12cc73f0e821c043b9829a84af3034813424d8016142a117c3771fcd042e329810a83bb18bc21141b78d7a0ce200bc3290de2005c4ce410b9fda10f40318802802f005c0858329129221e44c485bb045e1aac0db88d504b207720dbc3290b76102420281b6845f0ca4085894910f226242dd801716ce093446a4017802e0ca42ce81c70812101c4998fad218a16e42bb874711aa409448541e38a1a3ea20eec0170b52071c2048405080e427a0ecc16503f106de0be8c05203214d20a8c1e323ba0e2c1c480b501560542061c671017a16d4061814d04ad063e2ea85050b66072c0fd8fa9118604ac1cc909a802f005c378832882bb0f246c0407f8b42145200bc017133a01fc085c6f5065102ce284818f02a63c5203fc98910f2252200bc8ad002e02cc03f810a82b71f941be410b82160ca40ad86f51091056e0ec86f5127613b40ad81c9117a1bc413f894d0d56034434184b882b716ec11790b68217056c0ec810b0806101c927809902ba21644b581b709c6127a0dbc10b178225e420184090f561f14289869d0d3e2f4448f415d82b6493c5e081d902ba0c6c0ec81b709d216ec204840703ba0dcc46341dda1d615e4202840709520f8c2a38fa8836f16ec927809908061024202840709da127c3d387ab0f9a1e043e288930392144c0ba869d0d3e12a45e888b682bb16ec04c840308121014203885112c613b424f87a70f9a1e0429781c902ea13520adc1d908061024203813902b205740ad837f073606dc04c81dd071a16ec22f896309da127c3d387810392232c23b845c88bf0e342dd83ed0a3d0e36085897912d6138c22f437f82b60574085837f128a1bcc4cb838d0b050dfe0ae815b027207642dd837f0bd6100c20484050a2a1f043e68cf30d5609fe37a86f1117a2d9c4a641b782b6057409c810b073606dc4b589630b7609fc37881c912ea0a94463439b8216216418dc6c9073506de08581051fb215e40ec8409080e16ec27681b706360dce0e487f886371bc42fa41b787c606e40fe407f8166005c03f8bc11fe2078c8ee838b071202d40558151036e0766085859b0b4a25aa0dbc0990216100c2048407036e25ac46988f30392171433787810f4e128a0dbc0990812101c2dd85e503921bd43c087a7063505460a8850d02c207e203fc0170166076403f85950ad215b42cd8fb509b501fe03f814d02b204e42018409080e0dcc28a87c10f8e1f2c3e687ad0e1a06dc04c80bb0a5a231c22a88b28a5b02ec0558099021614340b090e90bca0c6c2b3896a836f056c0a681590272042c2fb88d3123e14b4256869f125e06dc17c8f53128917de0a68159080a224c0ba84ad0dea1bc445e85f58d92236a256c50d09590dce08589791196143487a845c80ff042c03f897911960dcc92785eb8dea24fa1b9c0b501560dcc2f2407f821601fc4b588d30bd602d4055856706e625122f5c10b080610248dd81df123e0f2434f88f30b8f144c81f8bcc8acf042c2018407013202ec479866f120a128c3c191da80ff171c2dd8409080a17948dd85eb0f9e14bc0ba807f0acd17ae20184090f86144c34f86f51225179605a80ab0ace058483e86f10dea25322e3c4030812101420390eb249e15e404c80b5015602ec1b988b3118e19bc25187a70f9a33cc37886ab2486236a1b9c1610951076605980170b8a072408584030812101c0ec8fb502b646ec5c68595013202d43c087a706e60c6c37a88f308aa25aa18dc403080e23a422a893a83b317140e484db0b360dfc18d83c302fa171c0ec86f7121d171e1e191691255136e085897903b2247a059c0170216)) (q (ReplayFast.packedGroup 6 0x245407c81de86470f54191440582f6101235eca6717662b22191c35d064512a60bd86a6836306cc0d8813902ea12a2179c2f30fc91ac61f180bb17920b2c92785790b22443c80281fc8a53134429487808d531bc45ac46a780de0d740d846a58fde100234ec9fb176627aa33cc6f1159d190e3378a6e8c7704e48c745138b7e1e6a155c7e30fca3e9439090270c8508ae1ea82250555014e00e887900a608263788af080a7166c00e88790de22d6411580530de2007428985050c762a9c2ea8209159d18ee4788ace841318ec104466182ee2be2115c6f1003a1984378801d10f219e455383e30baa47cc5b5910f0cfa08ac5678b330cde1b6233cc01d10f2139c37886790cfa1a7415a8acf04be19bc1dd827b14d60f0c37b8b3302ee089473891ab1d6909ee5d980a304f51a76567866f056e3b1224ec3bb0cde2ecc05187310e6e20ac3bc8755093919e61ed887909ce0b2c1e087b70b7e072459990270e7e1d14390850f05960f043db8b3316220edc16d8bcf070e29ac12e86788d2f0e5433c469589c2488a33dc4e90c590ce619c816c8cf30f0c05d86e9150e493a339c35d038919961e082cb0f6d198643c8b588cbb1a1c553465586920e2c1fd464391ce2ecc55b451389da144a31dc0d3232d18765378bb3147917b6523868714d514d67fe8460812f17b404b40738a6a03bc039446189c2118207bc3c901ed183627489728beb0ed430645eb89d217d210ec3e704390f661ec85ea8803118c200461b80a602721bec3bf06f9070602b81c08c130fac46c426386a6098a2f5c17b10e115a61e783d307a229ea2a9c3cf07a229e200ec5690aa600722f2c4e109ca2cd22c1c141244115ce2708b3c8ad31bd456f86f508c60b1c2e986b9151e182459e42c78fde118a0c7c14315f504ae2d985d5031e02d446140b38baa02cc16380b50156143409581fa8a731a7c1ab82db028a15ca163c5d50166058c256812b0a1a0b1a0b1c3c702c6077a29acadf05762aea163cfa9072a14d4461407397b20b1c557405380e6014c43c85048a1314e436a45018d2e1422230c5bd1a610816310911681cf422407340f7a096135a073c5eb0d1501ce2a985550a9a014c43c83c10a4e176407b86d30d9a1b1c045808901d61404274864100e6192c37b822c80e718ec0398e9f1af636f46dd8db9051214ec10286430d221794371861d1b6e199407340f78aa6155402988790782176407b80890a0213a423091370c82151c37b91cb045641ec36a446189d21764280808909ce01bc2b440f78aa6155402988790bb20dbc04484610a0213a42c191c301ed160e0448583011201bc30d44618aaa154c02980890da20dbc43c85d90caa470c28084608cab139c423806f0512357c36e8d628ca728545148fd7141919063788b508c7b1bc45af446189d2118231dc63b1b2a08e479b463b849e48ba11bcf0d046e09145ea42379d4208dc759463781b2228a31ac1a71a6d18be2f79100825f073c097462d8b7e1e5c37c45838b0601cc316913b0de2285a316c6f11405160e3788a2488c311842c1461b9b1635ec1208db4812f008c26b80968c33441c8a890668c2f18d40ea42138b3a084a30acfd1242d183616d81411549014e02986048c13121c06e882c8c0b1bd44e7405380a6118e37a860880a71ae42ec87ef0c1a009c29386f50c0a13a4074848f08c6014c280460d8dea176427f84e908c61822305c5531671118e3f784628c131bc45a3447d95be1be4547447b94b62d045d58a1c88c703a43044333962e2c5420a8b1280a710fc23e846308de11ec6958dff1bfa380c0298641005a0cca304ce010c0b035c06c8a728c0741bc81645ff96be1a1c57345f78bee17f62fe84430ca917f677484511ab117de76d8edf0896355a2fac4e113a517ae13282948bcb3cfc6cf82431ec5160e11e8e008aef3bc476882451d6115d63348095091915b633a8673019515a66ca8d7b048a36d22b3c6a50ffd151e7bf82f110263dd229cc5ef0d5114d62be809689af02c426b452d81063ebc02b81fa864708941914181a2fe472c0c0451f8de22a9a289c4e113a914262f683a68a0b1bc44f044e78de228ca26dc013000e05ba26bc0c10045135634a81350a15027604e89db057e2ba2015c17f029a00aa193c5f321b50276193856301390c9e26a83ed064d13562018b60895f107c25e43138792326a172c31305c90d0e2ba9160864f0c9c5a18343013a12bc1b98b60895f0de44ed83e50d9204145338fe9095d12e611282ad065a1a0c35584ca895f2a842df8ae91592386420ed08723e10d0e5b0809d06e60f8c2eb924301a20d0c55e8c711a0617c43348009083a159421491e6893f0a0414283a6864f02744ed8b6116862ba45aa84ed064e2a843ab809f14ce1bc43648b62864f276c5b08ae9013a127c1938ac8893f13b41048ffd06e50c9e1bc9206862717ec30082af8d16308214dc29b03da1aac3a18fa512061d7c3c28683055d0a6e1e8835b02ee07b43a187411f4a1d7c3b98785064d042617587430e12135a04eca2d013a041c574801713b60b041e783b10abe22845a68b2f01b201c4273835b021109361268428802f1bcc5b14005802e0012073c0170d610276516829b013a2d0a064d0bf033102760648a67020e276c073809d01d203ac18f8aa101ae0c4c1b78e1d093e) (ReplayFast.packedGroup 6 0x64c09b40ff8b8603fa1fcc3710309088611083f88b73443442b45a58b860f64357817b0e150f761ee91d28a630d7492341d987ce0762256c2212352130217cd1a320b90a8e3c28fa519cd083e1f3818483070a8c812414982922d5a04bc0bb0a1a12b40c1809682930524370840082932d1405081490b4a2d9457685b916621b741078aa321ea41f45b380d101a605d4355868306b2089415e8a3a841f16e45988aed0762072410783c9171a02ec0ef8b0f02720be43b387870a6116e65768cf90b722a8a2d2cb6515da0af42d28aa321ea41f467c8b6701a2034c0ba8b310d561a0c1ac8af68b4b2bb42d281c90b722cc410783b119d60f245c680bb16ba2c3c0ef869f0272209436f45b983921aec0cf8bc9041f1bb4534415f87d21bba0a4c14916c9053e4418ec482932b2c0508aed079e0ae412f814915461a1487a8b6101a6170424380d10d061d8c26f856524a9052657681e901422b2c1d682b904be053c4a1848701ba15942aa8b4f02922d820a7c37107d207241e786bb201e3eb434185b901ba458410782d90e31008e0a7815f00451c76844900e8ddb172424385a7204a1cfc3bf871d16621bb4904471d87d2477c5b0850323fd1bb61d786ed18091c3e06c80d713d91af62e8907d07d622843f792508d6717048ec43ff91420ffa34ec5c1090e137c3f9449d84be1272329c2c9183d14ce1ac835f140914c61e786bc88570f1c5f78153036a07920a4c4df0a65028e0518d67176504262158296819b279450c8149140d02865178a270d3a042433e89fb0cde194c4d580a10a6227d406685af0786324c359465393f619bc09e8ef30abe137c51140cd819a376c32980a1013e278a329c9a101462692084ca270ca626ac38781bb04e627d4519810914011c3e32989ab078227ac04f870f13ea0f8c5e280d307fa0ad420484eb0abe288a387c653135627ac42687311f4a4094500465385963f3c1e0808b07fa0d441f089eb0a1e155c50686530d3e28a2298c1bb0a611a763538a2f143a1c3c4fa88a107fe289c4f581c716ce1ad435b87ef145a03441f581cd0b9e1b5c34581fd221e155c2f88739145204cc2e0850312361cec34e81d50ffe2832387c8a1142a0ec45008705a04a1bb61e68fa50f0a1af61ac82bd07e10ffe06887ef0b5e0ffa356c6b912051a9e51986738de6287230ec535066a02942f5861d164e19cc1be8b068ce717ac23b8a990fee1d043b9817705b619ca34ac59b0bb519ce1918ae48c3b02942f5919f0a690ffe2eb83eb0dae0ffa262c503098a224a29ac0a50a6a17ae37a8b3c845720c41154107820e176a29ac5350c2214d419a907d02ea166c05290c50bd62bd452984ed86c613b229ac33507ca02940298b550a6a0dd432f90cb03360dfc59386ad15c917ae5308b070bcf0d5c276453580a602945aa859b14c22c1c54c879115c913b638e8bce89c31b5c1f585d70d9e41f488790f518b22454376809301a10dfe0bd81791509058e83e805521ea06340da81630a190cd605286a886230f7c38242f3814a2a62155c7290d4d029637a80a485473e9c0e2c3ad079e1c9a0d8c35b0e99041e19a87e2814b0294083805315be176420090c5163a100c0bd8b670d5616ec2cc82a30fc61dbc33941af8e6205ec3e68fb8820f0294029810708ee3d4c1a890ff07c616641b984e106de16ec2ed814703621f9c0bd872d035e04e4875924f0af2043c7d441b19ea60d442cc84e10a0a176c03787e70e5a06c2083c2ab014a014c08381c509c216ec2cc85db0fc63f9429a80d0838b299c2f38ac8820f02945b585eb0bb2014c0528b6b020e16ec1558b670d5616642ed87e30fca1f9c3b787210e5a4314179817b09520d740e289c485e7273442688e685570294270805306e616ec38882ab0c221af2155c71100a60dcc2dd80a50b322dac28284ed05e6176a151c5730bb5029638780a505562a3c029840302f216641518b1d07ae15cc43e42ab80a60aac55083110cfa0c44537866f00a6467c0cd814702f639c2188c5bb07860f942cc8b81136213b42ed806f0fd21f9c38f872d09522a243db82b5182e29e2155c4e1062216fc1e185990bb61bdc155431187ca166402985d91702041c2f5817907ca2e042df85db10fa1f8c1ed8fa503de08f44e242a38d76403c1888026814b1c3c0528a8f00a61c3c052840302f216642b9887d07b62b7a052c37f0cfa014c15185bb0b32029434a861c814b0a8c27080a48cbf403c2c790d10cbd0c463418310814b16642dd85db05561aec807868306fa16ec35e8a430622029235ec5990bb61f94390879917662ad21bfc053054609e41be837f147a29fc36c8a8886ff16640bc84e110fa0f6c1eb8ad885470f9455082a30d7a13842df859924450a8e550809d059609e41518723210e0dfa391c5bf204e2cba38ec1410f151c5659787f715411c3e029870f06e51c463788a6a8e1f147c0bc859909c221f41ed83df15e11c3616d83228a530f9435d86f706de47d2188c1c90b76166424384e10bb61f8c7f2852882cb05ec0bc8a8082970adc56640ff82f61abc7dc409b80aa026c06f814b062203fc1c580b5036a05948bd470b9fbe3ee2382c6af11d90fce1ed83f28d5b0d7435646e98d3e487a36cc17b06ae20fa29ac6830a691b3e1e480bb0d9d128e2518a4d028a298a367d07d21ea))) (q (q (ReplayFast.packedGroup 6 0xa2c3f4871f01a2309c132866705aa0a54172868c835f088c0b1924502c6088c37a85d707d6342452d89cf0f7e2aea0b1c2230dea0bd41be8a1d06fa175c1f586d70bb20b1c0b18535168606bc2d8824501a22d9c90888cc835f1764122901b035d0b1e1be82c686633c5c59c41af8b762c7423d81af16810bd666a822285cb0afc4e742e189ca159459c42d181fe2762159cf9d05630b4487f42238c22118a0aec2230565053619a84e6812f05745e48313029a15f404b41378aba04dc0e686d70bae43d483e817f01a216dc84b857522250abe2aa8052830b0f9c16f836903090aa61bb880b059e0b820b1c16309c10a7e27a80e10a1a02bc25741ab8992224a09bcfb5237602d40558136812b41f40bf90f50d0a175c36b81cd0b6a15740d580950b26142c2fd86010d6a0aba14ec7bf15690a5e14587b312a50a2e274885e83db07240bb825903da0a7c14e91a484ef284c51886af1455099e3148fd284a30f444214245a18a1002049c1cd0dae0fac0688b6721ea024c83e423b8b520d82103c3db0fad07d616d83d505e9052e61582768293418c2564061961e05240fa814b00c21d9416582b5238203ac1f18acb05f62bb453483b304be071c3bd8b3106de1bdc1c583f9070628bc79081411c2639320facb0f00c2052c0a482cb07c6081c1fd83a90eca034434182b515962bb4534825f038e1dec8628b3082970524030876505960ad40a580d304762c3c37291c115962a8c5768b650766097c1ed88a307ba1dec8b086ab0ec22cc416c874507c20dbc63f81f484772c3c0a5810f022e01840a4876505960ad41f280d30dca2b2c17d8aa315da29a41d9825f0b520f6c11d866d17be407c37586830ef61aec598414b829201843b282cb056a052c58786e5238203ac56582fb15462bb45b283b304be0374451877b1c2a1aac598917122ea0dbc36a414b961e01840a487650dca0b2c15a814b09ea047426e8acb15462bb45a783b304be0f6c06e85c9048a1a0c3bd905d16621d8481487af09b22d82122cb4f05f6132c8df901f0a862d842bc8585085e12b47074195a11217bc7e9414b80c205243b286e505960ad456582fb15462bb453483b304be0f6c06e85a9047619b436e82211c2e09143bd905d16621d748148751032a02640a542459d3e0b2c34184c7099646fc70786c30b7244dc7088d2d048e382a11dc25f076606443a7875d05b641741588b30829305245a2423382fa428463e421985b60894602817d214106562dc812283230edc41082a883030dc41a4838b112d0526587840100c20d7c0c0819120fa1b7c11b8b67218a05d435586b70d6a2b2c598856d05b61e3c0a4877116ba1d9c7ce88c914d106461af83ab056a2a8c1e88cad15d9060613482ce825707cc0954149897a402c2108430818f031c6b98f29048e3c4a030c06108020b2c33e915701d647040a482fb1e5505268ba910d22de3e546e182471e89018611d806102d241f40a482cb0cfa455c87a818122ea435c78841818432060467e85ef04350526030880b00c20b3c11d907d048a06440a482330e4a30820a4c06120fa05a411d8149059e09140c881950e4608dc1f581cd0dae29dc7df849f067e308487b865b09062d3a122c16920fa0fac0e686d7199629dc24f8133067e0b9211dc67f00c108de08b90f4840f41f41f581cd0dae0fd487a8b6701a2024e0498a9e82d3044c87a40c7818e08ec1298d82818f3d0c11c8dc080c3031c1658061221a044c08f82fb02d1018606382cb040e45d4030867d22ae3c44325822d19fa14a210cc71d0432091412d8d7e84333d041218dbe8303060410c824f04a236fa10ccd9904a63dc2103c061018e0b2c8ab867d05f6060410d85ef0be21a2c26586bb0c31060678f8f2704b635c2030c6d300c105a643c8e9c80c3031c16582fb07ea455c33e8061221a044c08f8e9d205206041bc8879033627cc74e8e7b04763a4a030cc6107ca1b5c0308169010a086c10c85ef0be2002434582670662132a0b4c6d7215a03f4265866b1019018663086d7219601848f0821b043217cc2f8800900162022063c0c7040e48d40a487230342046436b82cf01760a2c05b8283046e4034325801300ca08b40b4804b01fa16247d64237834217a41bd90290931081e06386d70292068408c82cf05160a0c14388470e26419c07e837a818f154c1038237059e0a5c806864b19fa001c11680c723921aec1a4838b17f10a5e16785530292081c0d082370b4e0fa435d90d3068e0d2c1c58297239240a401045a782920ad45a28aed15462c3c598826382ee098a24cca6916ae2bb45518b0f16c2169c3c842078aa605241678723046e3b546e884991da2047c1038618893312645ab471d9ee236641238f3a8aa70b3c0a481a106f6081e35d82b5033e081c5348b57168a169c587855306c119de00480070f3d11b600488b4846f18bc11b814903421c741bd42378cfa0a240a4862f03421c8c11b90cf0c4219dc333900f0b0208b44f9819b1cf23a0473b82391a86044c2368def099e39f211bc67d0c5e08da391c36306ca2bf211bc289046e42ac02d9066846f0a2411b4719824644b453b470b825a410a377d1c31882048a376c0ff0faa0c9236fc10f21e9170e5a2857b857a2bb2084cded0211064e1659108826f05842bd857903fa07ec1c980e10a1a) (ReplayFast.packedGroup 6 0x41da0bfc5030d3a105414687b4820f052c12c8107030e0aa42ce85d90dea2b7c57f81f30f222c741228220820f1764083824504421bd456f90251f4a1f8c0a582590dea16742dd82e10bb5041e0838221128605f40a582590b3a0f5c43e8c050e821c1c0bf873e84330d5410c417f829609642ce81c70b76131417941078bb210045b380d121ea41f435b908902ea05fc2ec840101a21a0c5b386ab029609642ce80d30dea041c2b9829f05610bd637a86fb15bd0bce37a8360854b1bd455d42598dea296a10cc3db0431063e066818f040f05040a28a5883eb30140be81c90756006c1a982db04b107ce0bd85e6820f16ec083410b82162d9a0d7d21b0e7e081a0c0d0e11ff604860318120829706040a587650552176420081af087608840bc86f50ab6127a0d7c18102961d9415485d90802061c29381af0442166c37a8adf15fe2d040a2869f07e506be83e90c50ce2053648a9054829706040a6818105ea0f0c0c383e5054a3fac5c083fb056a0d440a581f3035e16cc1db81c921d604e41ee89fb14021bdc12f821103ea28520a5c59b030e07cc0a583dd144d052e1db80a513f62804514825f0cde084434f814a835f0bcc4fa41818302118c3b283c3238e2f048b4846106f21aa41c9859b0c7a42cc378814716222b3c16d835507660e0a0c0c6f5035e1d94061822109862e245a0859b15fe140c3388139112e0e243b2869f15be145c06e87c11f4a081c63e8175028e1aec0c041af8d9206bc3d88b8d0aca0ddc6bb86f50cfa17ac2ec8b411576179459c866f082a13ec7c041af8aba1bd42f58aff168206bc11081c90a0616642dd8487093202ec1e481df02721a7c89341afa0fa2d9c06890f502ea1aac34180d3035d12660e48599093112be34f85c6895b15e40f2449f951e16ec158859b167221f42ed842f07ae1f8c4a18fe50f9a403c29786830ae2134224cc4870d3e1acc55d881f1799026e44b83890ce202f404d447b8cba29e2109c5bd04262b9a237c68715bd08ce11282db06aa08ca230c2cb1fd60e5447d44318aca297a119c3d7046506562cb819482134534084442787a20fc21dcc56307fd028e1dc80a28843025c367441f8b921ee220ec2a9145d0ca63d8832887f3000424f43f58b421ba20c9c3c103250f760d0861c80a70b9c029433583420cd2052c48f01490f2e0d0853484b30f5412c439b876e14e21c3c46f084d0e0e34f866f042218521bdc2db11cd0d1e2df921d03a9062635d900f0a520d1c0c4872486d3157454e43618aba2d021afc55d13b10cfe16d8d0d180902560618094845f0f541174331883a30420f5c1eb099a14ba195c56b20390ca62da8681032d05560aa881c85eb1874154418785ce061a172c6cd061d0a2e0d28634830f061c273837d05150b1e2f985ef0d8109ee1dc827a853b1c3c4d1418780460a2c0c2805306fa187428f81870eca1c441ed859d16ee1cfc390829d0c822eac2ad863c830f0df428f85050b36061a145c053030a008c14582a904420f6c37a822116ee1d04396873f0e4205e4231861d058e11ec2ad865f06622c72163c7c3044207242dd87b1018a16d40b9859b027221f426e8b410a06257c28a848523150a2e029818500460aa4145822107b605e45bb873f0e421bd4110859b10fa11ec2ad82b189ca2ce2145c2a90516118a154c6f514390a2e11083c70f62197c37a81790c3a149c0cd828b05a60b0c732428b82f20f6c5bb87450392074c2dd8689027224044738b4115760eec476825f06320e1a126c17d1429014e1118053049a47141f28372849b008c0c2822300a62a8451686f116c60dd41f2865f2196066c36d8b2e80a71554111824d00a60a2a14ec5bf204a13943cb4053830a014c3b2887909ce16fc14e90250a963e9432087e309ca1a5214ec6f10e222d7c812908717550a2e111828b03090a5615b86fa851721e4282826589d2166c316424d8446008c43c851e845f097c15b91a08447008c20186f50442088c2aa8a1c8447118c8ef9029163a166c1e5832909ca182a110c6f5151d08562728a9483f305f443e419589de176a0c2cad1030a01ea0c3c163240506161be820882c71cf414540af87161032011c02315a2008c104837d015d05567f091f0815f008c03dc6f515bd008e37a85d9004606140aa868500f62bfc83e817f0bae43d436b81cd08ee408c80f855d0aea16dc889407b830a175c1f5816302aa443c83e817f015e43d406f816100f6008c0c383792486407c5b5897b032a08dc11086c70e3106be5f191eb08c105560c28023030e05540d741f3941a029458341af88ee14d45064155830a061c2eb81630eca41f40ba83eb221e008c0e68fad0e72407c6138b6b012604d41d491fb0b62293c5068af90a622c2a04dc09b03e605540fc90dd0245058e0d780231392008c0b186f505622bfa0d7c023030a061c1e085d71f5a408c92185d707d61b5c0e68c2704ca0e6a0adc59d0b7647c4390815a830f008c37a8afe830b008c09b4163853a293a09bc6f1162103ee15d8ab48093317491c40238446058c0d792450bb2061483e90f501be058403d821502fe0fac2eb910f01f6012401181870dae07341bb81371f8608bc6f48df5083e1a8c126832a830b41f487a80df02c201ec0c28ccb055106be0b18223248a06bc37a8223139e166c1e284e901b2)) (q (ReplayFast.packedGroup 6 0x1430282c3003602742c0868302ba01ea00dc3d705b6072403c8c0500361cfc90d8ade814b01e4807868304420a9400282c305e901e60528477218a052c00280af0c36061c1e080d10d062d9c2eb83e50dae0edc03c80d9148e06cc47340d9a3a2050439a872d047d01e635582e7140227ac50a82bf044a01e40e387750ef61d7c12e82ad01a631da057c14b014a034434190c508ee21e4002809d030e0edc05782db03220f540c481f309d20364521418993d607ac4fd4187800a26b44d581f31399052e052800506f248b2057cab711ce1efc56c40a5815e074c0a588e710f21b24002809d014a0b6c0c489f5030e29e20c4c4e902fa0f5c2cd887c82bb1be406a83db05f1052e8cf80af815e001430d814b04f206240c9414b815e02940a58a3d04ca291a0a5c0050c36052c41b836882971674002855d0aca18343168212815f052c0028879013a02942cd815d03e202bc51e41f183f2290c0f88a4683f30a7c3c8833113f50576002814b014a21e4173820f02ba14a4074823d028200848308dea8297001443c809d0b76029410a814b147a07e4537414b8b36157410c815b09d2052c47342158aba086410a8a3d106e2a7210ccac7106e290a10ad00f0d06166c0ad80d7052e10c20fcc4e902a907c637c873f07b60724198837b243507be02c8198814b001443c89db0b7626c40f781f10d9226ac052817906c6274c0b9813912020f6c4e241f1800a26c443c89db23f226b44e28791135620dc1af41ef800a27144d8887913b626ec12f83db076607c40f789cc83e3072419f41ef938a26ec4d8900f0d061bec15a8de683d70ed40e391f104be1ef439841e1845601e20d9c2db030f05ec155832281b3036412f82bb068615ba051c435044e17ec284407986aa0e32029d0631c26078200ec3e322c5001600e8079000a014c09b401d80f200740c387650e2206cc27391d10e623e943b781eb12b601e405191f30a3e409410441eb814601e400e87f70a3e0f8c2ea820921161c320d9c5550145061e15780a380f200141b9407980f2007443c8005030e2c340518ac903662ba2051c005003a21e4051876514ce01e45168187161a47443988fa516d6199438a41b3800a007443c80a30eca299c03c8a2d23a21cc43ad859b07ca0d8c15b874904222cbc58d836f201e1aec341838080f300741f28879000a0de48e283fb15d20e2c03c90cb165e0e1458640a3803a21e400280a303662d52051c01d07ca21e400286c912f6471415a82cb14ce2ba45aa8ac904be09ec205825f0422028a0d9c0a51459007600282230dea176400284030d4a088420090291286007415485130a9a2d0200ec01d0bb21004002840315be477c1c486a5044215745a088970c2e096200ec005003a100a0a5c3d703f1041e1de8179038e140c0a1914524421cc47d287cd0d6607ac0f740af93ea07cc5444093a3062f8a002c093000a061c09b814b01261c442ce800509ce0f2c1048187020e16ec8e8814103e61e643c8873509ba147c3968b6b07c6286c1b184ed036605d403690e901c2256c1b786f7015e17a20ebca7f052a2ad2049c093020e00140a590c504f20dbc8078fad0d7615e42c28215030a061c2dd8a4f141a29fc133859d079605e41ed81f110fa1cfc26e8ab50e42075c25f42158296041c0028093041e167486282790d76403c1b782671f5a16140ae83cb042a05e42764215a3a21cd43e285bb0f32137410a83f5186a2a720aed00f0d0643144fa8a0102ba27ea107d00f0d0609e48628a47148628f40aec25f0df60f6c81280dd056a1d0c43f875f02b9024e002818701262be40498527000a008c0cd8187020e28340bd818507ca432c4254093800a052c04981928313062410741f38b3a07ca0c4c18705e6086436c89f48127024c08383e5000a052c8658189041f061c2dd8a8905e628540d5c3db02f2160a0c4c5270336089410c8e6302f627d2049c10707ca1b5c00281870296149c5b585d716ce0344665809320fa309c35583a902ea19a4466818903272b640c8ca010db2291a0c4c5950312285427688e683130f540c881c7046a06220c8ca43044a30fc06d418993f6036e15b82b080f30db41f28188800b052c002810701b645a41b6838b041e0d9c09b851f0e2208241f08193032205d41a2834922de103403c86c720cd06461ed83470293157431e40db800a041c06d8185004625ec165814b0e22147c2ae863d12b60f6c2ce817d180a45e443e87430e821abc3af8707159e06ac11740db81b6082428f821912b5036e1bc831b04120e144ad4005820e0f941bc83fb07160624083821b07ca47140a590cb05e600142ae828c800b071c1f2837907f60ea44bd82cb056a47140d082e107b6052457c8921156a05f4602822504be1cfc3a08ead0e421c04383831705ba0c645f180db000905262ce83790292086455b414987b6071c12f8353093a409437d8b270e7e1a0c390921b0322407c4db8d4d05d219b42bc8585029237e21a9c3db05b6301490d873e85e7291c52788e7043228f210dc3e5238a33e45b58ccb21ea309c4bd8379022617c410d85e885c30f948e28a7f12f60de415a82cb07f629bc1c582b103122a22158c21104be0f5416d83550e9e1b743be429f8b3a280456c81f3030908564fa82150f310a3653c8ad9030a32e457342458716) (ReplayFast.packedGroup 6 0x55623c803b0851019e03386d31dae093c86c8ea48207113c13d404f809e1d2a033d11b1ac1013e325804f1dea10fc234847509023bb47718d61005a0554763810300cd05562408d6108ea3b8c21f86d30d9a1b1c76b8f05004e093c3488ea5249a187c71e40678c42092c12a8ea51dae132430790831c0e38f473982310346019c013412589923bb2049c139031100560aa85571616024c588801514fe055409281bb0429049658581f9141a293c0b6814301262c441048b0d02aa005453f85d115a2049457c83e703fa03ac343855f22d62c142178e5a824b2b440498b1104122c340fc8a0d0d0e1bb2049c1f9141a082458685a102aa005453f85d10dae0fac068868320fa443c0928739139204b44ab855f01262c1c582817f149d0496077801514fe055406890c507d61b5c0fc8a0d0412174483e910f0e7204b40498a4f0286157c0268b0500e234da049c5d10b5e09ac10588bf1f3500be2e2817908bd005600a8aff07a203fc5278093141a08240178b0c812703fc0aa8551030d00be0aa8b770e7e1c848bb82ec802b07a40aa802f156a024c04582b515a2075c00a868320422c42049c12501262c42092c96902a9024e0aa854f0d960dbc58680270d5e2be2017c02f13920b2c04580ff149e055401789c9059604f40ca80d3024a02644db87311f4a049c4198b1107820ff40e183e1012506560aa802f139220cc58888df0e7e1c84165813d01fe293c4db809902520f041fe839521fa0652002c00504ed0a5e00291c0852b00142bd428d800a170a030c00500c1028600280a084f700142784279800a0bea133c00522ad038e00280e284cb00144fc4259800a272a11fc005138508f600289fe845f00144eb422b800a2d82111c005138d08860028a30843700145174219800a26e2107c005135107ce0028b5681ab0014598409f800a277a037c005169d00be0028b0f041e2c448108683127a173c07f8a4f04322ad441382b515a2035403785ad0bc2158c26e85c9005e2832037c005161e03bc583809f08121c6c0f9806f0ac2283210cc00501fe293c2d491e90e6e1eb43988fe51f4a2c3c2e780d71a22128457c8b070d7e16b458685e112a613cc582420f800a2c3c1078a0d0ab22c2c56880ff149e0864586820f141a0bac06a873f0e861d04390875f0ee62e4455a83c122d22be411282bf02fa1abc1964219800a2c3c10785511419083e0028b0f07be03fc5278c2f0e7e1c846a6814305d903fe0028b0f0a9e083c58880ff042b1bcc57f40ff800a07e4506820f16220f7c5868b770e821c1c58783c30dee2be407f82ec84270d6c0bb83d10582035414d420f800a2c3c1398aff0b9e07e4506820f139222342ab854f160e2c2c3508b0c841f0014587827315fe07e450688a115f20d6c0bb83b107a22b4416080d519c6109a104c0050a9e2c3a0fcc0050ac62c3a0f9c9c9160a13ac58341f1967207ae3798b5082ff050c0bf41e78d5e0d7474141d387620af41b2842683670ebc3999176832b0e2488a41938b82140c4a0419181de04120c4c5af17dd061e002856314d22d842ae8005161e20dc5ae4185857245620b9c00514d105be7968fe31e91058e2d688d682bb12c48a6415b800a2b2a051c4350c92028a0aac005161d052e15d825f0c6d05263798aa6826f0014551412b800a158c4ee41058ac603ee002810501b300144ee40af800a2bb2052c0050209026e0028b5c812b00145b24057800a2d12011c12b0135006e098816e800b001402b801b00460882002c09509d2015c0028604812b001402b86050036166c316818480af015c04a80a50c22147a052c095000a14142cd801b0cf6061204ac37d00af015c00d802314fd024e8d386611419015e00d8137012a024c0c282bf01aa001443c809d0df21d0c3af87410ee6015c13c801b15f1025600d8185000a006c09b8879013a02540528a0d012616fc37c80d501f63e940ae87e30d06132c27486ab0656176a052c093000a006c09b8879013a1b240ad8a4e812b006c55a4093803600144e4405782fa12e200dc01b00ae118a03dc511145901e60a28a6480af024c00d800500f6139c19a80570566147a02bc07b0036139c1b18093000a0cd42df80570cf2186c0b98179027224041ed820880af006c002850509d2024c1e1801b00f6139c0028505058a16fc037805706de256c06b918480af0b9c00d84e7066a16d4134807904220d8c002850500de35ac8788057134d024e00d871100f6139c8e887350e5a050400d8005047e141203dc01b000a14141bc807b17823d4c31e851f041216fc37c8fa50fc606542b2864080f7006c38880050a0a0de4104807b210a0f043df867880f7006c28f85bf000a14141048e190e7e1c840ea814880f3418c70981e680573db417f401b800a01e42ec80950d4a02745b386ab218a006c20e860500f600ac160834f08e500ae03c807b0bb201e400d841d000a0254352809d16ce1aac8628605163a0b6c0bd835707aa024c4bf8b410eee1cbc787855b1671006e17386d7003602542eb8b6707d6431405281cd0792443c189802b0a01029603c80050036186c12c86f5106e0d8204ac079000a166c37a860502c611f200dc0790bb2006c3528005013a16ec15286050b3613a40aa85db04b21f9404a87a9094217aa00dc079044202944a18079054a)))) (q (q (q (ReplayFast.packedGroup 6 0x15c057894301ba0d646fd41078a9e2d0a03dc12b167a04b45ac807b077e05645aa810715321bdc59383f715c9041e03d812b0c222cf203dc1f3020e028403d812b167a05d49208a9902f21d6203dc12d16b201ec54c85cb07be00540958b3d020e02840f9858314c20f0c8d387410ee61d640968b5902562cf408380a107b21bdc593407b802a04b45ac812b167a041c05081f30ba20014530814100f6024c09e85e101d62b942d5868716a605b434f8e5f0da20d8c726407b83e604ac59e800514c2041c05084070e6a1f142ab8b530d3e0fd403d8b5523e62c9a096c12d002a04ac59e81f302ce49040ba827314c216a408380a102fe179c593417fa18a059e0f9812b167a09cc530893d0d56041c0508a99025a005420387310ede22144508b26825b04ac1be8b3c8257059c572812b14c2041c050812d012607cc1ff88a11532084c593412b82b204ac0b3c6f316b1052e2d48234825707cc4508b27025a024c08380a1075e2d54254878d025504b60f9827d02961bcc5ac8107014207cc8bb87311f4a1f340ac8b55208a2a642af907d025a2d220acc54f03e5052e53086f316b2041c0f9854f1142155c097855f16aa2c9c5a98a99169204ce281842f063904ae1e68652820f158c0f940d9886a089c327890281a7475400f80a0818b47ec246407980f20052049c0d9012626c406289cf0de627843f789db07d6228436b85d10aae43d483e89d901a605d408385ad0abe158c84c89d1119a137421784850f39041e06c8093136203144e786f313c21fbc4ed855713b2140c4e983b9135a157c4e88563082a0a9c4d540c5820e005409589ab012626c406c924102ea155c4ec80c5139a47cc4ed83f50f821f342af814a818b041c00a80d9012626c42ab89d90d3e00144d6812b135617d43b587bb07ea0312083c0930c2226c2049c093025626aa049c09301b2041c4ed8133139e1bcc4f088a1139a07d44e24133820e276c2e2809301b205644f0893d0d56095c0994159820e276c04983df02b226b42d4921482b3041c4ed809301b20f0c37b89cd0b4a05620b0c1ed04c5024e00a80d90ac6024a0a5c19313a1024e083809281eb3e943c281d2812726ac4ed814b139e0f4406c86f313c222842ab89cd13b20d6c01789ad012603d20a5c14b01b2158c06c81e906ce153c0cd414b86fa27841ef85cb06ea036409589ab0296469c083874113b61c1c0b089ad233209841f0816705a227320b0c0d92442050c0acc55713b1052e0bb8179139a06dc4ed413391422732083c54f01b101ee083856303aa1cd43b485f500f5041e2a780a481ff0304867407fa3aa173c1f583ff221e0ca2026cac902b6158c2af855713f62afc563804d14de041c521815b00fe04e40a2818901fd01fe2e281790a06041c5218133157641143a087070a5e1cb439f87c3035a111403f413382b60f0c13986f7159e0c4455b41078b8a168c083412f92ae0ffa026c15b0ba2157c55f856313f62b240978a43000a2aec3798acf07fe0fac450907d101619fc20c910f156e45941ad8671009a195a097c15b0aae2b1c281855f157e158c4fd85a30286353439a872d0f8a145420a8ac3025e26ec03881ad02ea05ec9208ab7157622843798ace825f255c0ad412d82ea064a07bc5e9201a419a062c54f13b503062f7869a816b012c6a081a91c4902ce3218a98816305e40bd8a88813f30045b981a3183501f61d9825f056e08443a98274801f0d5c16d869f1069001600281bb001e02cc03090fe801f02c40c5400587c606ec0078105016a01f404f8c5918e2175c060823d041e0884002814b04c9030605a800f013a06ec06080b104b208fc3578687064a1bb4417822f0ee61ec42028222818306ec1f1800f020a02d404f8c5918e2175c04a409f813e02c60dd80a4813f0f8c87480d320fa01f405a800f013a06ec1e18259043208fc04f825f0d5e46dc451407d816a003c08283e3078601f448a80c1095a07f203ec00f020a3e7405080b5037601f418d816118b202c412c823f06ba3462058c1bb078602c4096817f018a12b2058c133249d01f60078f9d02b20f0c1f180b500fa02c400781051f3a02840dd8195001a017c875813309ae03dc2ca8259047e04bc11783d504ba0e6c1ba8222832b0f0c1f180b500fa065414190fe832b0f0c1f180b500fa003c8cb857921d604b42c390f506a202740828f9d014206ec0e583a705b2031414b8095209e09620c5c1bb01b101f60f2807d0af2443a0b0c00f02b306ec1f181fd078643a42bc8c931fb2483406280d8816b0dbc7a9400f8786003c0ca818b03ca15e48cb81170f6d003e007815921d1003e00780ab016a1ac43b281bb02c205648cb90f50af243ac0968ec903ae047487f41d781d60a5c133867d0a0d0566007810f21fd003e1f183c303be07942bc919703fa037c00781591229062e1f181bb078601540ca81df03ca15e43f6919703fa037c07c818b006e01840944195878602d405584d303b101f60ef81e5200a01f20bfc3e3232e003c0fe413381de02c41f188dd21d504be1f183c3039604bc8cb81fd0266003c1d3857f21d504be1f183c30af2161c09790ea818b135c1f680c502fe03bc27f805707c6443c2eb80eb052e3bd20bfc4e303e5040e75b82471ac1019e81280ae809f08e475b8067009e11d477f81031dc5) (ReplayFast.packedGroup 6 0x13e053806f014a024c030804f218a022c200404f814e02940498061002a01bc09b807908020f8419d859100ce086c027817280f304dc05380a50126018400a806f07d240a411585c500f20cec2c880af043606ac0b94079a05204dc05380a50126015c35d900f033e1a0c0568bc900f102b602b83d1045600540b981870b52485410d40a785be0d9c02b8401218a403c7d683e90b1e04dc34186510b1248f403cc15b0e0602ba037c36f080201bc1b7805680df01bc1b8821a80df431409b83b106a240a4115829504a1013e0a08d2e808f39ac0d18e34807304cc1bf8b248067063c1038a48806300540a08078805f3d8c7b484451b2900b60308ec480530b2c0148401005a0734014806121ea0fac06f80e1006643d4070907d02d203dc470834d108d00b6014806f0596015c09b80af043603d4033402980521a0c01680d1005206ec7e782cb056a04241b2802f0aae17b40d985fe805f0f3c1e98af0805b00a40dd82cb005a042423d856906ca157c2a78315063e01d40bc849116ed00b6014868303763f3c03782cb0b9e057c35685571206157c01c80d9005a177c01786c70d9602b2016d099023e1b1c3659106805300a40238031005a029c0278efb0d8e240a027c4dd1732013c41190b91df2125403d40a79dc63b7c046cb99009f157c851402d805200c436b8269011a029c0928c6509ba03bc6b08103005a013c12d8ea51dae0a1c140828501fa1bba053c4dd014e2e6441190b900f620e424a82871abe094c75140a79732011c08c8193104601ea046c0290062011c771855f0dae011c05380f3011a355a079cb9909ba04640898169032637f40b3911d08e2132476d40a788a6111c6ab90bd1db500c601486d7008e00c47718edd1732047c27c90a31aae3b7c046cc4f04a6096c1238e9b1d9a07cc7574031808e05fc08b855f173200c48518ef0806300c422884431ab642f47734031973209a4077811d1bae075c0188eb1032603cc3ca8717014e02347008113048e356a0c9c48f2172020208ec119050e356c1298e9e822f13dc03d817f09ee13e401482370dae2e6484b811f214601bc7e781bb023a045c0c981ed03be094c12d824703e2372c5d38dcd1ba207ce140828510ed07c627c8493152a107c57141df9732428c08b811d023e349469581670936077c6af41ed88a217f45b9906b0c9e494c33480ca8327428c6ae8dd91c0607b40c985fc83db428c0b3849b1df2077e1448ac5108d064e83590bb22d615248de819482ff00a42e78ef5023e047408b84f709f208dc6b08ddd1c0e05fc2288efb0d8e1b9a0bfc16709363bfc1448ea50472094c75b874b1df5059e57080dd1521013e02782531df5058e27b8162824b047c0928ef4805303ac0238ee318ca059c0148ed703263bd408f817e83273b5c6328269024a05fe6b082431d6e46ac032833d068240341fc9066824b03bc092402982ce011c0758ee31f9e01bc13480ef00523bd40bf81258232044c092417f81d60b2c0378fcf008e059c0148ee31dea3584227855f03e100a61a880eb023e045c27c8029086e05fc0c985570a9e38f42f18200832711942f1836b0a92180a014cc6718ca3ecc0ff839500521b4c0818efa82cf011c0758ee3037609a473981df1dae059c0c9811721c5077e07781a71ac2047c08c81131dea04966ee8e070062125c04680a70e2e1e545908efb212604920c9c0eb1ce6011c77181bb1f9e01bc0b3811f09f2358436981931df611442ab854f02da0dac541416781d6011c77182cb1dea1b4c2af8efb089a07c2095c46b21c104262378b46808f157c2ab8046815b15dc0b38ed31d9e111c5414047815a011c08c803b025a1092023c0ad008e155c0958425229a19da056c4f909ee3ffc08f85570846109480a81de808f01bc2e88047023a045c27b84f91f6607ec0ff8fff072a06dc1f38109214e152448a4047815a17442ab8957008e157c0f686d3084610940efc5ef000e42ac42340ad92ae011c2ab81f30c56077c05680df036e3eca0f9c55f0845077e02385ef0c4a077c02a821d215600ec53b41df8c56011c2e8806f03be02dc0db81fd0a9e24520efc55712ae157c21241578a421c2a023c5d1039a00041438281050a18cc0238fbf03da048c06f80e10a1a1f440fb8157117106ee03780a109ee16b405f81bb02b212ea0ddc06f03be06ea0f6c1130fc207ea0efc957014107662998a0f140d075e8ad9031024506ee03781bb014213dc05f81d58aae157c81e8677085106ee03780a109ee16b405f867502b212fa0dbc3891961042e085854705e223920d6cab1013d065673781a31c71064e73981a31c79062e69c8d3d089a34fa0bfc5f70da618fa017c36506ba2a045288ad3162e153c1ed802f1631059e7338829220d04ce1bf8177152d00ce01983f880df158c037412b89ee02fc4ab812308da04b2085c5470216113c2208daa821736842248f7680df15542b280610aba04ac165810b0802197c40580d500de04dc04d81330455042e0b383770802197c02b80af00de08ac06a842f06b20894085865b1b2614ec1298f1a821708ac8b5810b1fde39e40be813682cf0ddc200865f00ae02bc037822b01aa10bc1ac82251ed63fbc79c41598afa43b2096c5ad111a2f7c2c29188805300a48d5412b8ac6044c16580610802197c87a8377026e)) (q (ReplayFast.packedGroup 6 0x3fe06080ff230e05ca0bec5ad09ee1db425f862b03a905ce21a807e82df05bc36a40fb803a00a4557854f0ac6155c5748a0115ce05cc00a837d01f505ce1dd821106c6051434f82fd07e903ee5788a0115d20efc1b383750c22066c56c83fb01f60e4c362816f858e33120b4c3750d9a48920b3c0ad1be1058600b8b4282bf155c2af9186819300847b680c882b72efc86182030ed9055e0388d4082ab01d43954151a26e366c620807e82930524547405788ae015a0a6c45900ad052e2288056828313ac02b413789be015a099c44f00ad04be2268056824b112c02b411f8892015a08ec44700ad045e22280568217110c02b41038882015a07ec45300ad03ee0bd81e6819b167c257409585be0252019c0330199036604d80d881ef158c09740239712008a07ac1b902ad03ce2a084d481db18940aa401988da00640b540e7859e00a416a40e58abe0072071c5570bbe17748a440dd800a153c8cf819a80e301c402b40d781ca038c06e9173014202f400289f501ae153c04e86af02fa31f43a187410e121c1c2af84b300ad03968b980a1017a024a071c273146503768cf8a1481b716b400e40d585920afc56f405980b243747fb8198810f002c0098086805f00bc02b40bb88f605e418f40198032004c076407982da00c403c40b5951e05e45a1407980ae01e440c80e4815f18ac81e40ad885e015a019c1a1006502960a08143156500be01791e51b2211247b0409586d644ba03ac07500ad000e0018c9700ff120c085805680c3105402bc057014e01fc0308a5f012a2eac5a54095812e288a03fc0ad0e623e9404b807f1412025c30880a513e101fe0568b05003a1cc47d2809500fe184454a4095815a026c5818611012e2c0c1df83750dee2a0c04a407f980a181c03f40ad803a026c04b806114be02b45108557106e287a056c01d01361cd43e28557169a0fd45a5407f80fe2c8a052c097204a27f202bc0571671018602b8b39003a158c511800504e6153c8cf80eb062a066c5418e7280af015c52f83af003a07ac4508b23014a155c2a78563169602740d88a2280af2b8c0f5801d0ac6029403081eb003a158c05283ff00ae0282052c01d0aae00748eb80a503d600744508b23015a3f3c2b1812f157e288c54a83ad06b60942056c1eb169600744508b2314be0ebc0d880ac814b007457182b907622afc2ab8fcf169602b452f801d014a2d444508b230362475a030c061144502b62b18a22814f155c00e40a58dc207aa04dc54f0039025e2b1801c812b0d9c591819b231901fe4508b50802310d42fd85f9002101e60c580791ca2114c729407988a2113c72e40119ff60044009884e8097012c14580b480df38d46f584cf1c79019e1ae8af280c301842a7809d11422c8c5b38f9d00fe1aac00a8fc7069d01861d8854f013a2a544508b2306b60fb4402825080af22845918a950426024a027c551003900b683e805f21e90076016815b009e0354033821b00ae04dc0bb83d70392007416d81af015d00b602780d500ce086c02b813702ee0f5c016801d05ce029404980610b92160c0b986971fd5015e00e802d000a05cc1da81c7009e0354052809316d6056c06d80ae805b02bc02b806f026e00b4200406f803a0eac02780d5079a019c10d835705b60582016c02d009e035402b83cd003a019c10d806f0582024c3528b6704561084355817b029605ca037c02d00ae1a9407d804f01aa0f3400e80670436108411d8172805b013c06a8057079a007417380670436056c15c8263026e00b420080a501261a9411d817320fa19c421d814c805b015c0ad82b9003a0b9c052809304ce19f4016401d802a01bc033821b009e03541ae801d06ea399c057804f01aa46ac68c401d80ce086c02780d502ea05dc0bd8137003a08aa037c01500de015c03c822b0802013c06a8067043605ec04a82d9012e056c02780d500ce086c1ad83cd015e07140c18785026e1dbc8f18b66812f0254071809300520e4c20080af00ae013c06a828d2196333a04ac05700f208ac20086d7009e0354033821b06b602bc04a87851f4a1d6c3b79045026e07341f580d116ce0b8c326856702b60ae43044095809e0354033821b00ae0ec41ad83cd012901e602b83b1009e0354033821b06b60f3403c8095851a0fc203cc04f01aa019c10d87851f4a1a94673813680df1004037867f026d01be033804f01aa015c10d82a300ce086c0e980ae80cf03ec03c806f00c2019c2c0806f012a061a037c37700dd0256037809506ee005204ac04f01aa0b6c1db809501362f040a88ceb1712477402b813702b6099c04c83cd039206140574095812a11840534095815e01e40568097026e100406e8581012a08aa056c057009e035434f82e702b60ae413c82f6814f1a7c2d083b7009e035416d82e700de0d443b2827904ce185203cc0eb00f2193435580af0d0601bc02780d506ee1ae400a8061030e07840ad83c90176039a03cc0af16ce04dc03c85d30456037404ac06f009e03541bb8233002901e65b38137015e013c06a86eb07ca015c1d8870480df01bc052809300f200a4167406f80f20294049806106fa01ba03cc97b00ae01e4057804f01aa0d64667822522fe371c0b784cf1e9d01e64bd828c80df03ec04a85550456013c06a840100ce02bc030861107ee04da033c97b0801) (ReplayFast.packedGroup 6 0x62a026c09b01a2025c00e90f501be00b483e86d70ba2073448a80f9033a013409a8a5b0b5e19c4062820a809b007483e8175038e17445a1855716ce22345a086ab0c8e01ea002cef91bb2126c76f4001803a00041d18587000a01342b1855702da019403b80930006046c147888d0cfa028413680a5180501de00e80650ac60394077808880cb007402680050ac6155c0b680e500ee056c038806480ef007402680050ac6155c0728093003a05b42c3888d014201d4032c03116dd013600e800500020e8c2c38399073e158c2a785570abe46b441d91bd00ca000c44691431ff601dc182828f0cfa0cbc026407798a22dd408b8c5680cb00742b18557237a157c36b921901261a9c0388b74800b00741cc800523aa035c8d6801d23aa15fc7cb81530a9e03a42af81e5007a1b5c0b080ab0292048c0bc8c1d003a153c0008399073e01942f1819b00ee14f2074c01d0b0e0e6413f81fd221e0672055c6d70126052403880ab1f5e2dd206bc01d0dae035c3534005803a155c00e855f000902ae0bc8c1c800b00742bf8f970156041426d854f1ff615fc0f2815d1f2e00f4055810520aa136c90c80e9000a024a074c08d07320e7c36386d30692019c0f840ab803a15fc0f28f97007a0e6436b8003112e02ac08d84f91fd6450c074854f0292158c2ab81610142136c82a81791ff62dc461681171851006e2c9851b003507ce47c801c80e7024c039804d002a084474b41f199a22e0c08b8ccc83db45f400e41d990c20072033c06703b10486327805d9fea000c02e812083bf000c03c4191991e04a6001803b0251051e0818d46800b077c077801d0322035c072809b013a00140bc808901ba3502002c01d0322039404d80d701de027413981df000a02248cf80dd0162051c553835d19161b2c6a141df803a03bc0ef810501ad07ae28182a682a305440494129808204a20f4d1bd2129079e2678ee302163bea0f0ce6b1cde042c73441838006022a061c3ef018610cc08b8d528187116c7a440379036060a011c00309ee02f444b8023018619c409483890d0200dc0de41df8abe01c2033c36500cd03a62d78399072206f47cb4017802e03a20ebcf491b0a04947a541c98b5a122a029c1c908fe191400e86631bc21b1c02941d5914200720e9c4f7003907262338081038b3b8477c810b1dd506ee001812882a3050403d41459a4e045c6f140f781ee3d5a074c0e91f0103de6c581171eb103a67c481171b6d014e5cc8902803f355c08f8eda802f005c081811f1b45005e7bc81331b59003e00f8b43001e005a00fc5af17922b2400190eb0eca04f42878de70abe2ba40299143002a2cbc0a88638801f03dc13985af1792000c5a18ac9001e005400f807b0cfa19bc76282b915d1003e1398b430b5e2f2456483ad0aae4264450856316b603a427b8b2f028a168403d866f001d06e66ab812f1ab906ce69f811d1a7506c671b8e3901fa34da0d7c1b1035e04cc0978d9683633d8c6ca814b1edd06be6c880fd1ec906ae0998ede833f3a440998e88824716bc21540c18abe0302065c01d019617bc2af89190851032e2af8434818312f43b680c1064e122421a81230195066636982e4832f045c7464193831e0072089c673022505a627b8671017a05a2063c0c71f1636ec08b8f82818f031c7bd811f1b49031e09980c682ab0d940aa418f8ac6056a001c00301cd062e58e810916822d0c3768b46830f04946ad40b98172356a052c0a5148506168a6840f0251060e3098545102905be0b781831dbe040c7744183825e047476d417f9d9e3b340858ed282e740cc36a4101811204020b7cee71dba042c77841698b5a17840ac8bdf0eda01140af416792ae00720adc1130ce6056c4fa809b145a007406b89eb01ca02b42ab8a290a0620dc18e801506ce28520adc09b145a007406b89eb0aae184451488370029048e310807e822728cc089801d01d3173c050888d0136027445080e9049a27d2074c55f01b20a74074809b013a22840cd81668227044c519411981360132089c01d0142255c35e410f815a3afa07fc0711ab503ee3698d5480cf0764507806681c3369c0818db281233e147c681171b790216048808481733bc40a58edc811b023405c40c79b62040c6dd40b99aae35740858d58816735042958d58811b023476f81171dd10236092814b1db50216253848c810313e400e407d800e10a203cd0e1113a049a014ced71ac2069c7394003803a00a42af813d0a9e05642ab800312ae056c0be8119017203fc861868f085217bc312807906de419a03cc22d010a1b7406340038052007409e854f009a155c2b1855f01f6028400183c322da09848cf81470156117406e8099021e046409c815100f2005416d835700f901e68cf85af04e609841e18375032e46640358393240205bc1838a768007007409e85630052153c02685570abe000c089808715de01e41df83751f96466a03cd10d002a084474e4003803a04f42b180a10aae153c2af8029010245347a38ffb000601fc0b480788103007409e85630052155c2a7855f024602045df8423084a40542f7800708da42ac920891506de29da040c01d0abe04f42a780290cfa048c040889d0ac602842ab80fb00fe023430880e100f1023633e80b30119020603d855703d211b42128080811b0234810865d1dfd))) (q (q (ReplayFast.packedGroup 6 0x6ec02084290be610448a680b70006049c0f9805f015212ac05284b5002d02de29f8fb70bde01ba05ad16b02dd02ae097819f029603f47434091828e3512042c0b901fa06aa040c11f024a3a4203ecd951b2604746cb407b804201dc0324079800a000c02ec05d01ed007e00f81030266356203ac30d061e0f148b3406f800a04a4214406b81b6019202ec05d020604cc6c4405d9b0e047c7aa404f800201540629143008a148425884a5070e07e42f9805d0262013c285400980aa03142128423001217cc2f88845091a07e202ec0450262201c65740439ff610d42f7807c807f01d4018803d836634f200cc09101c204cc08f8f7c802b00640028003013601e4053816f0da60054021800500063b747608ed107de071a00ac0050006026c03c801902de1b1c01386d302b2036c0b481bd02c604ec0ba80151dea3b0476886e30835006600280a7000600640c24015800a000c04d8079012e056c053803d00862d0400a8b43016a296c00c81e5015a050c010902d1c6900f60028003013601e409b807b007a00640b786d30865006600280db02ea000c04d8079014e04a40af8429003204b201ec0050006104c081816f08b61b4c76740359f9a17bc21c8005014e000c01a81850006022c369800502dd00d6001808b0386056c21c8005014e05640b387650a1e05f40e0816d006201ba00cc017006a043400c800502b2000c01e80db037a02fc0d086331d3a078c0b0811904de043a01ec005002e00d40868019014e45340b74019800a029c0ac8fcd0006189436981bd20e2025c04d808b014201ec06b912b0079005e00280190c4a188c00b86dd018d006600280a700ba000c093807f030a059c05e803f012e056c00c850f006206c2029c125023a34f201fc00500fe00fc0d08053015a0582029c00500a63b9a02ec53b0c4e01fa029c00500fe000c053914d017e046402980fd1f1e3d6c1378f2280a736246d6826f1ad901464f481f514a900fe05580db2299008e20881f8803701ac71c400583a60204002802317320212002c0b70046006c0408003000a19148098293007d001601180030102006c0e9807b00a202dc02e80c300a6001407d810b1d7a09048188eae8187030c369808c8187030c0a784330936051205bc1d3004618bc844405d80360204090405181d2005454784dd03a601ec24380230d06107c56f40238136020401181d30036000c05380508047000c0408023016e01740468115019e0a6415040cf816e017401181d300f60204046811511c601840538ae680a3108c21285f30be2002c285805080bb006c040805c816f02040e980b70c5e008c03d80cf00360204001809b0301033e00d8005010202340e28115019e03ee6ea849b1db5033e08581e71bf901ae71a810b1c65008e035864b0006008c08a80e903a601ec04080a70136025c0ad808700b2035c01e402380d6192c32480e903a6020400180b7014e1b4c01181c7037d014606280550012001c246805103f102de2f78085814e108a035c0810cc6000c00d82050c4e02040e98ba30036000c01fc26d023100f61508adf14f22ba43508ae6804b026c05a4023814e1b4c80a80c31d9e10cc08b80fa8037031402a8081003602142fc8023013610d2011c01b010a17e42f8811b03ee0204331808c8037026c01f80230102006c05384110be617ec331401b812e020408d803f2402008c2c6858b0222056c05386d30d9a012c012803d026205ac00d81db0d3206d418590d900d500fe011858d0b1607dc08d8081011a14dc21a8ffb0bf6004c053850a804b029c04d858d0b16038c208804a804707e4012866d000607e40128023016e00fc6228c3b04de0462011c0a70046000c0fc838f074207440e581d3019e0a440e7809702d606b410f86d3071e0e744774023800607e41c783a103a2072c0e980cf0522073c1d281f70c4e085c318802302e2025c0d6c08103f207dc08d81d3035a0232011c0230a4907de0e9808100061f7c8a68fff008212d42f880ab010a031428c81f703f3164c000c391000107de0e5838f074202a41488f4683cb39b40f28e6a83eb05ec0bb8a3883e3018454241e5820639a20f1cef91de6047477541ad835a02820c6c3e7031a078a097cd491a8a04bc6a54063839a035c031889d216214da0e4c00321be08a409341c79682018403d401d83920072007c00f00390306060801c82d305a400e415f82be00720bec17d0039037606e801c80b3016400e40e381c600720ded0c30039036606c801c8343173400e412d825a00720acc15900390676138801c8313062400e416382c600720c7c45d0039062e139801c811f023c00e4175a13200720a9c26b003904f610e801c826b457c00e4123927a0072084c1bd0039041e130801c820b490400e40f9a2da0072077cfb3003903a609e801c81bf3f3c00e40d7a1c60072069cf9b003903460ff801c819b408400e40c58bba0072055c5ab003902962e7801c80ef174400e40658bc2007202ac5df003901362d7801c808704dc03d4015803a0054450804c802b029c00e81070a4e039400a40238ab2007200ac01d002a063c00e8a5b16862d0400181a10286062c02a83e701d604247fd82711f6602b40c68f5d1cb6143457780431b5e092c7924015803a2d0c5a085031f9e008c55d807b00c2033400a80d3087a) (ReplayFast.packedGroup 6 0x25c0508179001e0094006803300ee2292019c097014203940538a9d00c228dc1d88154801f009405280970142039404d80a702a6003c0bc8a9d0066018401d4033807e02940a980a7012e028404d800f02f22a74363800d0012039402580390b4200ca025c0090d8e026c00780690272054c0538179153a140c32c80e50b3e14543e387a5009601b409b814c80d3015c2958f61034a393a02bcf67034a3952019c5030cb20d2c12280330a2a1f1c3d2804b060607b2025c02f0032069c2958056806704e40f64025807e1b1c3668659014a003404b80a10052039404d80a7004a054c007817902ca2a7454582450a0601842cf80330f8e0fd428a863b14f900ce3d287ad006626bc0a08071029900ce06f80f914da02642438454801f003c04e4025814a002401480e50136029c0128b3b167e018409b8edc804b025c07280a1001a029401f8025006600a4053804a80671b34004802901ca025c0538139034a00cc017807507260672025c0a102f601dc4528333162e2c5452885030b3e0c02012c097014200a4012403f814a0024072816e807700e40ea86f3153500de0d281e0801b0294006402b80020154062809b014e02a40fc400d812e039400680530111007e7258e4702063922006c09701420024072802b000606ec093800d003e23fa015c097014203940a880ff0125007603d8d468027020474780fd1d19002601b802901ca026c04b80a7003a013c004802b0076004c076804b022500ee050840f0095004e00e800100aa031401b809b014e12942c980130016142c8d986930da9004e00e8001006e031402a84a50b26029c04b809b01ca0024015804f000a10a42f9850b0026020c016c04b02b500ae0008055018a008421484250be612940344009803a000402a80c5006e039404d80a700560f9c0fe80ef005a002425280b6805b001407280a718ba323a015c01d018a0014072809b012e029c015807d191d00ae04b80e5003a0014062803b006e013c053815d01a60834015853b0052026c01f8c5d003a0154072809b012e029c214868f084a1b5425282c7113241f40168738807f3ea406b80d1072606dc48a91b905860b3403381d6807700ec296401d812e026c01f801d00ee0244035807d922a31740fd406b814e025c04d80e5006e00fc047801d00ee01ac04881f3005614ec01484290d1e461c212830f013e01f488781b705a60404049407d8106019c03e409f8be601dc25584110a1648340fd408f80ee07cc29d80450a461bfc21491870be6023c8a384aa811f036c2458109071235a407c816c803b00fc04880e5014e0072035c0e5014e01ac80a401d803a0f9c62e80ee803b461c212813d011e0072048c03f00ee04a404883e7031a07f2048c00301ca029c29d819100de17bc116824880b7010402280d2807f014c01f8041007631540788092807f025c01480530136027401580e5014e323c21280db02ea00fc02d808b822605e40a4403f81ca029c647803e80b739ac737811d1cd9014e01480e5002900de01b80970dfa0394053853b013607340cd838f073a0c2460d8c0118760bbc6244037839e073407280a70a76026c04b8037004207bc6478416806f025c37e8397073a00a407280a724760d243638037027e027c08940378a76016c20b402b8136029c065402981ca026c05380530086022c0c18073005600a407280370155022e029809b01ca480201bc1830056041404b809b02b6027405880e50136014c05380370145014e0c180730056041401480970136056c07280a700a601fc3638019013a022c04880b1233e0ce2048c0911d0e065c6a440918122047c0998e84811700bc4b6808b015a06a4048408b834e022a029c18300e600ac0828029012e026c0ad80e5014e14ec02986c721020664083896d013a00c405680b107c21952056ce27023e34d2029c0e5014e14ec0c18073005600a404b809b02b6014c022852308521b54056919f03160b1a056c16d20860efc81b408b8a56069469d4073812e0394044402b812e0394015808b00060222015c09701ba00a4072809b014e0564045802b000605b402f80db00ca01dc0cd86f7078203240608073097d00a6002808b245600a404d809707f61bdc1f1819a814b00140ec402b8136025c3088367033500a600280e509fa015404b815b014e0294014818b06fa033435b90d502da42245cc92110782012c81e802b098100a604d80e5020a001404b802902b502960828005012e026c0ad80e5024600a604480eb005202ec0ab8092812b02b40388d5880a7014c01e407d80fa02547b480fd1ed50256092811f1edd014e029896d034606a408f8e7c80f7352c08e8d4880a700f403e896d034a352c08e8d46807f026c01f403d807a014c72c811f1cb900fe04b80a7016a029404a853b007e02f40ee868f01b601ea02fc0a102a223fa01fc05f014e02d48b580a5012a1f8401f407382be203c03d403f807e056a02fc0a7016a029404a805f0a76063c0838f9d03120b5c03940958a7603d425b83c7012902f61b5830e816f164c054c81701e61b52029c03d00a603f472b40a5813602a40ac80a4815302d405380db084a025c48a40a5814a02d40538097122a10b2052c0b5014e01048a684290be610440f9809b015212ac03b80a481530734052c0970335017e05a87e1014e)) (q (ReplayFast.packedGroup 5 0x400186d301ca026c053812b0086056405c81bd03be0542000c0e500061b4c04b800922d6029c04d812b1ff6001c21a85ef0852003402a8001000a0364031800b005d00367378e6902963502005c0e50012026c001812b1ff6001c21a85ef10361b4c1ba821f108d002600280030da6039404b800900e6023437e804e8013001407280970112002400186cb004e001436980e50136025c04e80b302b6011c09281948013001400186d301ca026c04b80a700e602340048055018a24540cd8429084a07342f984a50045002600280a701ca000c3698073011a14ec19b88468007039404d809700120034002801f002202340018faf0016012402c4003814e025c0728003001a001400f8009002202340f4800e8023026c0728003012e029c095916b1ff646f4016400f803e0024072809702fe006c01b815a8007007c00680030396003c8738025094e00aa007c003001a072c00f80050012039404d8097014e003c25380f9078e028c008808c804b007c004802901ca026c04b80a70312028c0bf801b006e044a007c00d018a000c06d81f9003e000404d80a7001d007e006801f013603949008005013a025c00c815a803f0034002807280330254049400d80a6039404d800d2402039400480730052039c04980d500b9004626d9094801b0394004800d012e02d40ad80250155003600480e5013604ac0b740038012039404d80970142000c00f800d0022015400c812b004b06bc0d381b91ab5004600180e50136089c012801f001a039404d80031036025c05080a70066073403b801080670d2c0588b2f02ee2a82017c08b02c1009600081f2803f03948b580028033039404d80031032437c04b80a7009a01548de81c900bd003604d800d01ca4804001400d80060024072809b014e003405580c500aa000460d8010801f038c09891b302e50036001809b0255000e07280a5001a00240f2803f0d8e0294006809701420024072809b014e00940078033003200e404e8003005e01b400f834b00a200ec8de909c80770ebc02b803b034a0fbc722403b9e6a1cac1908b28803f0394004809b013a00bc04b80a7121a0c0c0cc84a306ca007a017c02f07de01e201cc0a702f205ec54e81eb146a07543798a3e803300cc007803f0d8e003404b80a10012029c01c8069003214740b640398052039404d8038806700a4072809b006600e600a809c8067025c05080e5014e05e40bd8033003207c454e4019807e03940048097014202943638025007200bc00c81a707de14ac03c81511b5100e601f8097001e1b1c366800d005203940538087033a2bbc01383930a5601d40338ece8067) (q (ReplayFast.packedGroup 3 0xc36980e50136029c00280070012461c09580b9010a06e2004c0e501362462003c0050326000400186d301ca029c003807f230e203c02d806500ee000407280030da601fc022803d014e14ec36886cb0136025c010800900160dd41b780b10945002e018802f1bca04d2004c0130039001e002800100061b4c07280a7015e05ba002c00700061b4c07280050002029c00480db00e6000400186d301ca029c0b7817500de00d400a4009881e05ba003c001000a000c369807f01ca029c003914d0376054477381871de1001e000800302b2039400286d300fe064c04d80a701b612fc0ba80410852005c00c809c800b) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29780 : (runProg 6 (evenMask 217) (s29780,get4 s29780 0) p29780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h39 h56 h62 h64 h80 h87 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29780 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3816,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z776,(R (R (R Z4975 u56 56) u87 87) u120 120),Z776,Z776⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6174 u16 16) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4087,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1122,Z5247,Z1122,Z1122⟩,⟨(R u108 Z1864 108),Z6382,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7349,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z369,(R Z4386 u87 87),Z369,Z369⟩,⟨Z1344,Z5610,Z1344,Z1344⟩,⟨(R (R Z2081 u103 103) u120 120),Z6596,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3323,(R (R Z7480 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z542,Z4670,Z542,Z542⟩,⟨(R u29 Z1473 29),Z5986,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6814,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3595,Z7743,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z5015,Z934,Z934⟩,⟨Z1755,Z6242,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z4156,Z263,Z263⟩,⟨Z1155,(R (R Z5299 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1948,Z6432,Z1948,Z1948⟩,⟨(R Z2970 u60 60),(R (R Z7405 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4453 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1380,Z5666,Z1380,Z1380⟩,⟨(R u108 Z2177 108),Z6692,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3397,Z7518,Z3397,Z3397⟩⟩,⟨⟨Z565,Z4733,Z565,Z565⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6842,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),Z5093,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1819,(R (R Z6298 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨Z1209,Z5474,Z1209,Z1209⟩,⟨Z1975,Z6474,Z1975,Z1975⟩,⟨Z3051,(R (R Z7426 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z471,Z4528,Z471,Z471⟩,⟨Z1403,(R (R Z5734 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2231,(R (R Z6764 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3463,Z7618,Z3463,Z3463⟩⟩,⟨⟨(R u108 Z606 108),(R Z4816 u87 87),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1528 93),Z6078,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6871,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1050 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1848,(R (R Z6330 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u124 Z2668 124),Z7290,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z331,(R Z4316 u87 87),Z331,Z331⟩,⟨(R u93 Z1286 93),(R Z5542 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2032 39),Z6540,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3211,(R (R Z7448 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z501,Z4594,Z501,Z501⟩,⟨Z1425,(R (R Z5853 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u108 Z2286 108),(R (R Z6789 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3542,Z7688,Z3542,Z3542⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4900 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),Z6124,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6954,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4981,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4106 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1134,(R (R Z5254 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z6404,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7356,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4406 u56 56) u87 87) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1354,Z5632,Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6614,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3335,(R (R Z7486 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z546,(R (R Z4679 u56 56) u120 120),Z546,Z546⟩,⟨(R u93 Z1484 93),Z5994,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6820,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3616,Z7771,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,(R (R Z5038 u56 56) u120 120),Z962,Z962⟩,⟨Z1762,Z6256,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z7180,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z273,Z4171,Z273,Z273⟩,⟨Z1169,(R Z5420 u87 87),Z1169,Z1169⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,⟨(R Z2997 u126 126),(R (R Z7409 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z4486,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1384,Z5687,Z1384,Z1384⟩,⟨Z2203,Z6726,Z2203,Z2203⟩,⟨Z3432,Z7554,Z3432,Z3432⟩⟩,⟨⟨Z579,Z4746,Z579,Z579⟩,⟨Z1500,(R (R Z6044 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6848,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3672⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,⟨(R u20 Z1000 20),Z5116,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1825,(R (R Z6306 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z7239,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z295,Z4226,Z295,Z295⟩,⟨(R u20 Z1218 20),(R (R Z5495 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1984 39),Z6488,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3087 124),(R (R Z7431 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z478,(R (R Z4539 u56 56) u120 120),Z478,Z478⟩,⟨Z1409,(R (R Z5757 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u108 Z2269 108),Z6771,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3495,Z7634,Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4834 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z6086,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6902 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5183 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u108 Z1852 108),(R (R Z6337 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2719 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4327,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1310,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1310,Z1310⟩,⟨(R u39 Z2039 39),Z6552,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3259 u128 128),(R (R Z7455 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z506,Z4600,Z506,Z506⟩,⟨Z1442,Z5956,Z1442,Z1442⟩,⟨(R u45 Z2297 45),Z6794,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3566,Z7697,Z3566,Z3566⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u93 Z1592 93),Z6132,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2500 49),Z7027,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z894 20),Z4992,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6210,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z7089,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4119,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,Z5268,Z1143,Z1143⟩,⟨Z1930,Z6412,Z1930,Z1930⟩,⟨(R u49 Z2895 49),Z7371,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z383,Z4424,Z383,Z383⟩,⟨Z1358,(R (R Z5649 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2156,Z6658,Z2156,Z2156⟩,⟨Z3352,Z7496,Z3352,Z3352⟩⟩,⟨⟨Z555,(R (R Z4694 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1488 93),Z6006,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6829,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3632,Z7787,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z5050,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z4187,Z281,Z281⟩,⟨Z1173,Z5434,Z1173,Z1173⟩,⟨Z1963,Z6454,Z1963,Z1963⟩,⟨(R Z3020 u60 60),(R (R Z7415 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4498 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5698 u56 56) u120 120),Z1390,Z1390⟩,⟨(R Z2212 u44 44),Z6737,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3451,Z7572,Z3451,Z3451⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4780 u56 56) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6052,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2360 109),Z6853,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1004 20),Z5127,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1834,(R (R Z6312 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7249,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z299,Z4232,Z299,Z299⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z5517 u56 56) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R u39 Z1998 39),Z6500,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7436 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z489,Z4562,Z489,Z489⟩,⟨Z1413,(R (R Z5785 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u108 Z2275 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3528,Z7640,Z3528,Z3528⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4864 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z6106,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3719⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,⟨Z1111,(R Z5223 u87 87),Z1111,Z1111⟩,⟨Z1856,Z6350,Z1856,Z1856⟩,⟨(R Z2757 u56 56),(R (R Z7302 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,Z4342,Z354,Z354⟩,⟨Z1323,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1323,Z1323⟩,⟨(R Z2056 u56 56),Z6572,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7462 u16 16) u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z510,(R (R Z4607 u56 56) u120 120),Z510,Z510⟩,⟨(R u124 Z1449 124),Z5968,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2306 45),Z6801,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3574,Z7718,Z3574,Z3574⟩⟩,⟨⟨(R Z747 u16 16),Z4927,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),Z6140,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z7059,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z930 u84 84),Z5005,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,Z6224,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z7096,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z4148,Z247,Z247⟩,⟨Z1147,(R (R Z5281 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1940,Z6420,Z1940,Z1940⟩,⟨(R u113 Z2939 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z391,Z4434,Z391,Z391⟩,⟨Z1364,Z5657,Z1364,Z1364⟩,⟨(R u108 Z2164 108),Z6674,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3392,Z7509,Z3392,Z3392⟩⟩,⟨⟨Z560,(R (R Z4717 u56 56) u120 120),Z560,Z560⟩,⟨(R u93 Z1492 93),Z6014,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6834,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z5067,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1814 u103 103),Z6284,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z4206,Z286,Z286⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,⟨Z1971,Z6462,Z1971,Z1971⟩,⟨(R u124 Z3031 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨Z1395,(R (R Z5713 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u108 Z2219 108),Z6754,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩,⟨⟨(R u108 Z595 108),Z4808,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1508 29),Z6064,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6859,Z2382,Z2382⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1008 20),Z5141,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1844 u44 44),(R (R Z6318 u16 16) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2628,Z7259,Z2628,Z2628⟩⟩,⟨⟨(R u39 Z310 39),Z4250,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1254,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1254,Z1254⟩,⟨(R u39 Z2002 39),Z6518,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7442 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z496,(R (R Z4575 u56 56) u120 120),Z496,Z496⟩,⟨(R u20 Z1418 20),(R (R Z5813 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2281 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3534,Z7652,Z3534,Z3534⟩⟩,⟨⟨Z696,(R (R Z4885 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1566 29),Z6114,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z6940 u16 16) u80 80),Z2435,Z2435⟩,Z3735⟩⟩,⟨⟨⟨Z172,Z4082,Z172,Z172⟩,⟨Z1118,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1118,Z1118⟩,⟨Z1860,Z6362,Z1860,Z1860⟩,⟨(R (R Z2782 u120 120) u126 126),Z7321,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z360,(R (R Z4356 u56 56) u120 120),Z360,Z360⟩,⟨Z1330,(R (R Z5594 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2074,Z6586,Z2074,Z2074⟩,⟨Z3317,(R (R Z7474 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z519,Z4655,Z519,Z519⟩,⟨(R u124 Z1458 124),Z5978,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z6808,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3589,Z7736,Z3589,Z3589⟩⟩,⟨⟨(R Z771 u80 80),Z4961,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u128 128),Z6154,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4978 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6176 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z4088,Z189,Z189⟩,⟨Z1124,Z5248,Z1124,Z1124⟩,⟨Z1867,Z6384,Z1867,Z1867⟩,⟨Z2787,Z7351,Z2787,Z2787⟩⟩,⟨⟨Z372,(R Z4400 u87 87),Z372,Z372⟩,⟨Z1347,Z5611,Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6606,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3326,(R (R Z7481 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z543,Z4671,Z543,Z543⟩,⟨(R u29 Z1474 29),Z5988,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z6815,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3613,Z7745,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R Z5017 u56 56) u120 120),Z936,Z936⟩,⟨Z1759,Z6246,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z7163,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z4162,Z267,Z267⟩,⟨Z1158,(R (R Z5303 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1949,Z6434,Z1949,Z1949⟩,⟨(R u124 Z2976 124),(R (R Z7406 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4454 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1381,(R (R Z5668 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2182,Z6696,Z2182,Z2182⟩,⟨Z3415,Z7533,Z3415,Z3415⟩⟩,⟨⟨Z567,Z4734,Z567,Z567⟩,⟨(R u93 Z1497 93),Z6034,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6843,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),(R (R Z5098 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1821,(R (R Z6300 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z7224,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z4216,Z291,Z291⟩,⟨(R u20 Z1212 20),(R (R Z5477 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1976,Z6476,Z1976,Z1976⟩,⟨(R u124 Z3080 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z472,Z4532,Z472,Z472⟩,⟨Z1406,(R (R Z5739 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2232,Z6768,Z2232,Z2232⟩,⟨Z3464,Z7620,Z3464,Z3464⟩⟩,⟨⟨(R u108 Z611 108),(R Z4821 u87 87),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1529 93),Z6080,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z6874,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z5172,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1849 108),(R (R Z6332 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7294 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4318,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1287 93),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2034 39),Z6546,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u64 Z3216 64),(R (R Z7449 u16 16) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z502,Z4595,Z502,Z502⟩,⟨(R u20 Z1427 20),(R (R Z5859 u56 56) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3543,Z7689,Z3543,Z3543⟩⟩,⟨⟨(R Z720 u80 80),Z4906,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z6126,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6983,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3845,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4985,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6190,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),Z7082,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4107 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1135,Z5259,Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z6406,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7357,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4407 u56 56) u87 87) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1355,(R (R Z5634 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2133,Z6616,Z2133,Z2133⟩,⟨Z3337,Z7489,Z3337,Z3337⟩⟩,⟨⟨Z548,(R (R Z4680 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1485 93),Z5996,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6821,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3617,Z7773,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z5042,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1763,Z6258,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z7185,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z275,(R (R Z4174 u56 56) u120 120),Z275,Z275⟩,⟨Z1170,(R Z5422 u87 87),Z1170,Z1170⟩,⟨Z1957,Z6444,Z1957,Z1957⟩,⟨Z2999,(R (R Z7411 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4487,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R (R Z5689 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2209,(R (R Z6733 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3433,Z7557,Z3433,Z3433⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4747 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),Z6046,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6850,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3674⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,⟨(R u20 Z1001 20),Z5117,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1828,(R (R Z6308 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7240,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z4227,Z296,Z296⟩,⟨Z1241,(R (R Z5499 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u39 Z1987 39),Z6494,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7432 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z483,(R (R Z4540 u56 56) u120 120),Z483,Z483⟩,⟨Z1410,(R (R Z5770 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u108 Z2270 108),Z6773,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3496,Z7637,Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4844,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z6088,Z1553,Z1553⟩,⟨(R u45 Z2398 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3715⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,⟨Z1102,(R (R Z5189 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u108 Z1853 108),(R (R Z6338 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2720 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4328,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1316,(R Z5576 u87 87),Z1316,Z1316⟩,⟨Z2043,Z6554,Z2043,Z2043⟩,⟨(R Z3260 u128 128),(R (R Z7456 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z507,Z4603,Z507,Z507⟩,⟨(R u124 Z1443 124),Z5958,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2298 45),Z6795,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3569,Z7699,Z3569,Z3569⟩⟩,⟨⟨Z741,(R (R Z4917 u56 56) u120 120),Z741,Z741⟩,⟨(R u93 Z1595 93),Z6134,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2502 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4997,Z908,Z908⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z7090,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,Z5271,Z1144,Z1144⟩,⟨Z1931,Z6414,Z1931,Z1931⟩,⟨(R u113 Z2927 113),Z7383,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z385,Z4427,Z385,Z385⟩,⟨Z1359,Z5653,Z1359,Z1359⟩,⟨(R Z2157 u44 44),Z6660,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3359,Z7498,Z3359,Z3359⟩⟩,⟨⟨Z556,(R (R Z4695 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1489 93),Z6008,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6830,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3633,Z7808,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u87 87),(R (R Z5053 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1811,Z6276,Z1811,Z1811⟩,⟨(R u113 Z2558 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z4195,Z282,Z282⟩,⟨Z1174,Z5436,Z1174,Z1174⟩,⟨Z1967,Z6456,Z1967,Z1967⟩,⟨(R Z3023 u60 60),(R (R Z7417 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4499 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R (R Z5704 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2214 u44 44),Z6744,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3452,Z7575,Z3452,Z3452⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4799 u87 87),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1505 29),Z6054,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6854,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1005 20),Z5129,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1837,(R (R Z6313 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z7251,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4235,Z300,Z300⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5521 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u39 Z1999 39),Z6502,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7438 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z491,Z4564,Z491,Z491⟩,⟨Z1414,(R (R Z5798 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6781 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3530,Z7641,Z3530,Z3530⟩⟩,⟨⟨Z671,(R (R Z4872 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1557 29),Z6108,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3721⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4075,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1114,(R Z5224 u87 87),Z1114,Z1114⟩,⟨Z1857,Z6354,Z1857,Z1857⟩,⟨Z2770,(R (R Z7303 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z356,Z4351,Z356,Z356⟩,⟨Z1327,Z5587,Z1327,Z1327⟩,⟨Z2067,Z6578,Z2067,Z2067⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7463 u16 16) u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z511,(R (R Z4608 u56 56) u120 120),Z511,Z511⟩,⟨Z1451,(R (R Z5970 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u45 Z2308 45),Z6803,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3575,Z7719,Z3575,Z3575⟩⟩,⟨⟨(R Z748 u16 16),Z4932,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1637,Z6146,Z1637,Z1637⟩,⟨(R u113 Z2508 113),Z7064,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z931 u84 84),Z5007,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,(R (R Z6234 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z7107,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z255,Z4151,Z255,Z255⟩,⟨Z1149,Z5284,Z1149,Z1149⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,⟨Z2942,(R (R Z7401 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z392,Z4442,Z392,Z392⟩,⟨Z1365,Z5658,Z1365,Z1365⟩,⟨(R u108 Z2166 108),Z6676,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3393,Z7513,Z3393,Z3393⟩⟩,⟨⟨Z561,(R (R Z4718 u56 56) u120 120),Z561,Z561⟩,⟨(R u93 Z1493 93),Z6016,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6835,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),Z5068,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1815,(R (R Z6294 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z287,Z4207,Z287,Z287⟩,⟨Z1204,(R (R Z5460 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1972,Z6464,Z1972,Z1972⟩,⟨(R u124 Z3032 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z460,Z4519,Z460,Z460⟩,⟨Z1396,Z5719,Z1396,Z1396⟩,⟨(R u108 Z2220 108),Z6755,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨Z599,(R (R Z4809 u56 56) u120 120),Z599,Z599⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6066,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),Z6860,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4034 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1009 20),(R (R Z5144 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1845,(R (R Z6320 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u20 Z2644 20),Z7261,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z317,Z4251,Z317,Z317⟩,⟨(R u29 Z1255 29),(R Z5531 u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2003 39),Z6520,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z497,(R (R Z4576 u56 56) u120 120),Z497,Z497⟩,⟨Z1419,(R (R Z5839 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3536,Z7654,Z3536,Z3536⟩⟩,⟨⟨Z714,(R (R Z4890 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1567 29),Z6118,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6941 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3737⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,⟨Z1119,(R Z5234 u87 87),Z1119,Z1119⟩,⟨(R u108 Z1861 108),Z6366,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2783 u120 120),Z7327,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z363,Z4366,Z363,Z363⟩,⟨Z1332,Z5601,Z1332,Z1332⟩,⟨(R (R Z2077 u103 103) u120 120),Z6588,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3318,(R (R Z7475 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z522,(R (R Z4657 u56 56) u120 120),Z522,Z522⟩,⟨(R Z1460 u84 84),Z5980,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2314 109),Z6810,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3591,Z7738,Z3591,Z3591⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4962 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6156,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4979,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6182,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4094,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1132,Z5249,Z1132,Z1132⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨(R u39 Z2801 39),Z7353,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4403 u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1348,(R (R Z5613 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6608,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3328,(R (R Z7483 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z544,Z4672,Z544,Z544⟩,⟨(R u29 Z1477 29),Z5990,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6818,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3614,Z7746,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u20 Z941 20),Z5020,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1760,Z6248,Z1760,Z1760⟩,⟨(R u113 Z2551 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z269,Z4164,Z269,Z269⟩,⟨Z1160,Z5306,Z1160,Z1160⟩,⟨Z1951,Z6436,Z1951,Z1951⟩,⟨(R u124 Z2987 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4466,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1382,Z5674,Z1382,Z1382⟩,⟨Z2187,(R (R Z6716 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3417,Z7535,Z3417,Z3417⟩⟩,⟨⟨Z568,Z4736,Z568,Z568⟩,⟨(R u93 Z1498 93),Z6036,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6845,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z998 20),(R Z5110 u87 87),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1822,(R (R Z6302 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z7228,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z4218,Z293,Z293⟩,⟨(R u20 Z1213 20),Z5480,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1978 39),Z6478,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7429 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z475,Z4535,Z475,Z475⟩,⟨Z1407,(R (R Z5743 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2235,Z6769,Z2235,Z2235⟩,⟨Z3465,Z7623,Z3465,Z3465⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4822 u56 56) u87 87) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6082,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R (R Z6334 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4324,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1304,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1304,Z1304⟩,⟨(R u39 Z2035 39),Z6548,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3237 u61 61),(R (R Z7451 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z503,Z4596,Z503,Z503⟩,⟨(R u20 Z1430 20),(R (R Z5865 u56 56) u120 120),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3563,Z7691,Z3563,Z3563⟩⟩,⟨⟨(R Z721 u80 80),Z4910,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1583 93),Z6128,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),Z6987,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4987 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z7084,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4108 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z6408,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z7362,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z380,(R Z4418 u87 87),Z380,Z380⟩,⟨Z1356,(R (R Z5639 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2136,Z6654,Z2136,Z2136⟩,⟨Z3339,Z7490,Z3339,Z3339⟩⟩,⟨⟨Z550,Z4691,Z550,Z550⟩,⟨(R u93 Z1486 93),Z5998,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6823,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3618,Z7774,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5043 u56 56) u120 120),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,(R (R Z4175 u56 56) u120 120),Z276,Z276⟩,⟨Z1171,(R Z5426 u87 87),Z1171,Z1171⟩,⟨Z1961,Z6450,Z1961,Z1961⟩,⟨Z3011,(R (R Z7412 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z434 65),Z4491,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,Z5693,Z1386,Z1386⟩,⟨(R Z2210 u44 44),Z6734,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3434,Z7567,Z3434,Z3434⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4764 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1502 29),Z6048,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6851,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1002 20),Z5121,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1830,(R (R Z6309 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z7244,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z297,Z4230,Z297,Z297⟩,⟨(R (R Z1248 u84 84) u87 87),Z5502,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u39 Z1990 39),Z6496,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7434 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z486,Z4551,Z486,Z486⟩,⟨Z1411,(R (R Z5775 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6777,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3506,Z7638,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4845 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z6090,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,⟨Z1107,Z5211,Z1107,Z1107⟩,⟨Z1854,(R (R Z6342 u16 16) u80 80),Z1854,Z1854⟩,⟨Z2734,(R (R Z7299 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4334,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1317,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1317,Z1317⟩,⟨Z2045,Z6556,Z2045,Z2045⟩,⟨(R Z3261 u128 128),(R (R Z7457 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z508,(R (R Z4605 u56 56) u120 120),Z508,Z508⟩,⟨Z1445,Z5960,Z1445,Z1445⟩,⟨(R u45 Z2301 45),Z6797,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3570,Z7701,Z3570,Z3570⟩⟩,⟨⟨(R Z745 u16 16),(R Z4923 u87 87),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z4998 u56 56) u120 120),Z926,Z926⟩,⟨Z1723,Z6216,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z7091,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1145,(R (R Z5273 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1936,Z6416,Z1936,Z1936⟩,⟨(R u113 Z2933 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z386,Z4430,Z386,Z386⟩,⟨Z1360,Z5654,Z1360,Z1360⟩,⟨(R Z2158 u44 44),Z6664,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3373,Z7501,Z3373,Z3373⟩⟩,⟨⟨Z557,(R (R Z4696 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1490 93),Z6010,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6831,Z2329,Z2329⟩,⟨Z3635,Z7833,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3888,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z5061,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1812 u103 103),Z6278,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,(R (R Z7193 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z284,Z4196,Z284,Z284⟩,⟨Z1201,(R (R Z5439 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1968,Z6458,Z1968,Z1968⟩,⟨(R u124 Z3026 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5708,Z1393,Z1393⟩,⟨Z2215,Z6748,Z2215,Z2215⟩,⟨Z3454,Z7578,Z3454,Z3454⟩⟩,⟨⟨Z593,Z4802,Z593,Z593⟩,⟨(R u29 Z1506 29),Z6056,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6857,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1006 20),Z5132,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1840 u44 44),(R (R Z6314 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2616 113),Z7255,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,(R (R Z4239 u56 56) u120 120),Z308,Z308⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5526 u87 87),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u39 Z2000 39),Z6510,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7439 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z492,Z4567,Z492,Z492⟩,⟨(R u20 Z1415 20),(R (R Z5803 u56 56) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3531,Z7643,Z3531,Z3531⟩⟩,⟨⟨(R Z694 u16 16),Z4875,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4078,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1116,(R Z5225 u87 87),Z1116,Z1116⟩,⟨(R u108 Z1858 108),Z6356,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2779,(R (R Z7305 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z357,(R (R Z4354 u56 56) u120 120),Z357,Z357⟩,⟨Z1328,Z5589,Z1328,Z1328⟩,⟨Z2069,Z6580,Z2069,Z2069⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7464 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z512,Z4619,Z512,Z512⟩,⟨(R u124 Z1452 124),(R (R Z5972 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2310 45),Z6806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3577,Z7733,Z3577,Z3577⟩⟩,⟨⟨Z750,(R (R Z4933 u56 56) u120 120),Z750,Z750⟩,⟨Z1643,Z6148,Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z932 u84 84),(R (R Z5008 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,(R (R Z6236 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z7124,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z4152,Z261,Z261⟩,⟨Z1151,(R (R Z5294 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1945,Z6428,Z1945,Z1945⟩,⟨Z2946,(R (R Z7402 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z395,Z4447,Z395,Z395⟩,⟨Z1368,(R (R Z5659 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u108 Z2175 108),Z6680,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3394,Z7516,Z3394,Z3394⟩⟩,⟨⟨Z562,(R (R Z4719 u56 56) u120 120),Z562,Z562⟩,⟨(R u93 Z1494 93),Z6020,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6839,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),(R (R Z5069 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1817 u103 103),(R (R Z6296 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z288,Z4211,Z288,Z288⟩,⟨(R u20 Z1206 20),Z5464,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1973,Z6470,Z1973,Z1973⟩,⟨(R u124 Z3035 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z465,Z4520,Z465,Z465⟩,⟨Z1400,(R (R Z5721 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u108 Z2223 108),Z6756,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3460,Z7584,Z3460,Z3460⟩⟩,⟨⟨(R u108 Z600 108),(R Z4814 u87 87),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6068,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6861,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4035 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z5150,Z1042,Z1042⟩,⟨(R u108 Z1846 108),(R (R Z6326 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7266,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z320 39),Z4252,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1266 29),(R Z5537 u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,Z6534,Z2030,Z2030⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7445 u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z498,Z4587,Z498,Z498⟩,⟨(R u20 Z1421 20),(R (R Z5843 u56 56) u120 120),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3538,Z7656,Z3538,Z3538⟩⟩,⟨⟨Z715,(R (R Z4894 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1568 29),Z6120,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2466 108),(R (R Z6942 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3738⟩⟩,⟨⟨⟨Z180,Z4084,Z180,Z180⟩,⟨Z1120,Z5236,Z1120,Z1120⟩,⟨(R u108 Z1862 108),Z6368,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7344,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z365,(R Z4376 u87 87),Z365,Z365⟩,⟨Z1333,Z5603,Z1333,Z1333⟩,⟨(R (R Z2079 u103 103) u120 120),Z6590,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3319,(R (R Z7477 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z531,(R (R Z4659 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1469 29),Z5982,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6812,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3593,Z7739,Z3593,Z3593⟩⟩,⟨⟨(R Z773 u80 80),(R Z4969 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6160,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6184,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4099,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1133,Z5253,Z1133,Z1133⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6402,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2807 39),Z7354,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4405 u56 56) u87 87) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,(R (R Z5621 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6610,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3333,(R (R Z7484 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z545,(R (R Z4678 u56 56) u120 120),Z545,Z545⟩,⟨(R (R u29 Z1483 29) u61 61),Z5992,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6819,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3615,Z7770,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z944 20),(R (R Z5025 u56 56) u120 120),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1761,Z6250,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z7179,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,Z4167,Z270,Z270⟩,⟨Z1167,(R (R Z5309 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1954,Z6438,Z1954,Z1954⟩,⟨(R u124 Z2988 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4475,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1383,(R (R Z5676 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,⟨Z3420,Z7552,Z3420,Z3420⟩⟩,⟨⟨Z573,(R Z4737 u87 87),Z573,Z573⟩,⟨(R u93 Z1499 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6846,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),(R (R (R Z5111 u56 56) u87 87) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1824,(R (R Z6304 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z7238,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z4219,Z294,Z294⟩,⟨Z1215,(R (R Z5490 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u39 Z1983 39),Z6480,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7430 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z476,(R (R Z4538 u56 56) u120 120),Z476,Z476⟩,⟨Z1408,(R (R Z5749 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2241,Z6770,Z2241,Z2241⟩,⟨Z3467,Z7633,Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4833,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6084,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6896,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1091 u87 87),(R (R Z5179 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1851,(R (R Z6336 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2708 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4326,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1307,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1307,Z1307⟩,⟨(R u39 Z2037 39),Z6550,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z3258 u128 128),(R (R Z7453 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z504,Z4599,Z504,Z504⟩,⟨Z1440,Z5954,Z1440,Z1440⟩,⟨(R u108 Z2290 108),Z6793,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3564,Z7695,Z3564,Z3564⟩⟩,⟨⟨Z722,Z4911,Z722,Z722⟩,⟨(R u93 Z1591 93),Z6130,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z7022,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4991,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6200,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z7086,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z4118,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R (R Z5264 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1924,Z6410,Z1924,Z1924⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z7364,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z382,Z4423,Z382,Z382⟩,⟨Z1357,(R (R Z5643 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2146,Z6656,Z2146,Z2146⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨Z551,Z4692,Z551,Z551⟩,⟨(R u93 Z1487 93),Z6000,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6826,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3620,Z7782,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5047 u56 56) u120 120),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u39 Z1770 39),Z6270,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,(R (R Z4176 u56 56) u120 120),Z277,Z277⟩,⟨Z1172,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1172,Z1172⟩,⟨Z1962,Z6452,Z1962,Z1962⟩,⟨Z3018,(R (R Z7413 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4495,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z5694 u56 56) u120 120),Z1388,Z1388⟩,⟨(R Z2211 u44 44),Z6735,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3437,Z7568,Z3437,Z3437⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4773,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),Z6050,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6852,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4022,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1003 20),(R (R Z5123 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1831,(R (R Z6310 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z7248,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z4231,Z298,Z298⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5505 u56 56) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u39 Z1996 39),Z6498,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3093 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z488,Z4556,Z488,Z488⟩,⟨Z1412,(R (R Z5779 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6779 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3527,Z7639,Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4855 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z6102,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3718⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4071,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1108,(R (R Z5218 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u108 Z1855 108),(R (R Z6344 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2754 62),(R (R Z7301 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z353,Z4336,Z353,Z353⟩,⟨Z1321,(R Z5580 u87 87),Z1321,Z1321⟩,⟨Z2048,Z6570,Z2048,Z2048⟩,⟨Z3263,(R (R Z7459 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z509,(R (R Z4606 u56 56) u120 120),Z509,Z509⟩,⟨(R u124 Z1446 124),Z5964,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2305 45),Z6800,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3572,Z7706,Z3572,Z3572⟩⟩,⟨⟨(R Z746 u16 16),Z4924,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1624 64),Z6138,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2506 113),Z7057,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,Z5001,Z927,Z927⟩,⟨Z1734,Z6218,Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z7092,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,(R Z4134 u87 87),Z244,Z244⟩,⟨Z1146,Z5279,Z1146,Z1146⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,⟨(R u113 Z2934 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z389,Z4431,Z389,Z389⟩,⟨Z1362,Z5656,Z1362,Z1362⟩,⟨(R Z2159 u44 44),Z6668,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3375,Z7506,Z3375,Z3375⟩⟩,⟨⟨Z559,Z4707,Z559,Z559⟩,⟨(R u93 Z1491 93),Z6012,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z991 20),Z5064,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1813 u103 103),Z6280,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z4203,Z285,Z285⟩,⟨(R u20 Z1202 20),(R (R Z5450 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1969,Z6460,Z1969,Z1969⟩,⟨(R u124 Z3030 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z455,Z4511,Z455,Z455⟩,⟨Z1394,Z5712,Z1394,Z1394⟩,⟨(R u108 Z2217 108),(R (R Z6749 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3455,Z7580,Z3455,Z3455⟩⟩,⟨⟨Z594,Z4804,Z594,Z594⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6062,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2381 u126 126),Z6858,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1007 20),(R (R Z5134 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1842 u44 44),(R (R Z6316 u16 16) u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2617 113),Z7257,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4240 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5527 u87 87),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z2001 39),Z6512,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7440 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z495,Z4568,Z495,Z495⟩,⟨Z1416,(R (R Z5807 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3533,Z7644,Z3533,Z3533⟩⟩,⟨⟨(R Z695 u16 16),Z4884,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3733⟩⟩,⟨⟨⟨Z163,Z4080,Z163,Z163⟩,⟨Z1117,(R Z5230 u87 87),Z1117,Z1117⟩,⟨(R u108 Z1859 108),Z6358,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7309,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z359,(R (R Z4355 u56 56) u120 120),Z359,Z359⟩,⟨Z1329,Z5593,Z1329,Z1329⟩,⟨Z2071,Z6584,Z2071,Z2071⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z7466 u16 16) u80 80),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨Z518,Z4620,Z518,Z518⟩,⟨(R u124 Z1455 124),Z5974,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6807,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3578,Z7735,Z3578,Z3578⟩⟩,⟨⟨Z767,Z4957,Z767,Z767⟩,⟨(R Z1653 u80 80),Z6152,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z933 u84 84),Z5014,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1751,Z6238,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z7137,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z4155,Z262,Z262⟩,⟨Z1154,Z5298,Z1154,Z1154⟩,⟨Z1946,Z6430,Z1946,Z1946⟩,⟨(R u62 Z2965 62),(R (R Z7403 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z398,Z4451,Z398,Z398⟩,⟨Z1370,Z5663,Z1370,Z1370⟩,⟨(R u108 Z2176 108),Z6690,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3395,Z7517,Z3395,Z3395⟩⟩,⟨⟨Z563,(R (R Z4720 u56 56) u120 120),Z563,Z563⟩,⟨(R u93 Z1495 93),Z6024,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6840,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z995 20),Z5072,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1818,(R (R Z6297 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z4212,Z289,Z289⟩,⟨(R u20 Z1207 20),(R (R Z5469 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1974,Z6472,Z1974,Z1974⟩,⟨Z3044,(R (R Z7425 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z466,Z4527,Z466,Z466⟩,⟨Z1402,Z5732,Z1402,Z1402⟩,⟨(R u108 Z2224 108),Z6758,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3462,Z7589,Z3462,Z3462⟩⟩,⟨⟨Z605,(R Z4815 u87 87),Z605,Z605⟩,⟨(R u93 Z1527 93),Z6070,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6869,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4036 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R (R Z6328 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u124 Z2662 124),Z7287,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z328,(R Z4314 u87 87),Z328,Z328⟩,⟨(R u93 Z1281 93),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2031 39),Z6536,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7447 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z499,Z4588,Z499,Z499⟩,⟨(R u20 Z1424 20),(R (R Z5849 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩,⟨⟨(R Z718 u80 80),Z4897,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1569 29),Z6122,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 Z2472 108),(R (R Z6944 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3741⟩⟩,⟨⟨⟨Z185,Z4086,Z185,Z185⟩,⟨Z1121,(R (R Z5243 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1863,Z6378,Z1863,Z1863⟩,⟨(R Z2785 u126 126),Z7345,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z366,(R Z4382 u87 87),Z366,Z366⟩,⟨Z1335,(R (R Z5604 u56 56) u120 120),Z1335,Z1335⟩,⟨(R (R Z2080 u103 103) u120 120),Z6592,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3320,(R (R Z7479 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z539,(R (R Z4660 u56 56) u120 120),Z539,Z539⟩,⟨(R u29 Z1470 29),Z5984,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6813,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3594,Z7742,Z3594,Z3594⟩⟩,⟨⟨(R Z774 u80 80),(R Z4974 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6164,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29780 ok29780)
